import Mathlib

open Matrix Filter
open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder Topology

abbrev CCRQubit := Fin 2
abbrev CCRTwoQubits := CCRQubit × CCRQubit
abbrev CCRThreeQubits := CCRTwoQubits × CCRQubit

noncomputable def ccrPartialTraceLeft {A B : Type*} [Fintype A]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b d => ∑ a, joint (a, b) (a, d)

noncomputable def ccrPartialTraceRight {A B : Type*} [Fintype B]
    (joint : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a c => ∑ b, joint (a, b) (c, b)

noncomputable def ccrMarginalAB (ρ : Matrix CCRThreeQubits CCRThreeQubits ℂ) :
    Matrix CCRTwoQubits CCRTwoQubits ℂ :=
  ccrPartialTraceRight ρ

private def ccrReorderAC (i : CCRTwoQubits × CCRQubit) : CCRThreeQubits :=
  ((i.1.1, i.2), i.1.2)

noncomputable def ccrMarginalAC (ρ : Matrix CCRThreeQubits CCRThreeQubits ℂ) :
    Matrix CCRTwoQubits CCRTwoQubits ℂ :=
  ccrPartialTraceRight (ρ.submatrix ccrReorderAC ccrReorderAC)

noncomputable def ccrMarginalBC (ρ : Matrix CCRThreeQubits CCRThreeQubits ℂ) :
    Matrix CCRTwoQubits CCRTwoQubits ℂ :=
  ccrPartialTraceLeft (ρ.submatrix (Equiv.prodAssoc CCRQubit CCRQubit CCRQubit).symm
    (Equiv.prodAssoc CCRQubit CCRQubit CCRQubit).symm)

noncomputable def ccrMarginalB (ρ : Matrix CCRThreeQubits CCRThreeQubits ℂ) :
    Matrix CCRQubit CCRQubit ℂ :=
  ccrPartialTraceLeft (ccrMarginalAB ρ)

noncomputable def ccrMarginalC (ρ : Matrix CCRThreeQubits CCRThreeQubits ℂ) :
    Matrix CCRQubit CCRQubit ℂ :=
  ccrPartialTraceLeft (ccrMarginalBC ρ)

noncomputable def ccrMixedBit : Matrix CCRQubit CCRQubit ℂ := (1 / 2 : ℝ) • 1
noncomputable def ccrMixedPair : Matrix CCRTwoQubits CCRTwoQubits ℂ := (1 / 4 : ℝ) • 1

noncomputable def ccrTraceDistance (ρ σ : Matrix CCRThreeQubits CCRThreeQubits ℂ) : ℝ :=
  let Δ := ρ - σ
  RCLike.re (CFC.sqrt (Δᴴ * Δ)).trace / 2

open scoped CStarAlgebra Matrix.Norms.L2Operator

-- The Hilbert–Schmidt action in equation (52).
noncomputable def ccrGeodesicAction {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (ρ σ X : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun z : ℝ => z ^ (1 - t)) ρ * X *
    (cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ *
      cfc (fun z : ℝ => z ^ t) ρ * cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ)

noncomputable def ccrGeodesicModular {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (ρ σ : Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  fun i j => ccrGeodesicAction t ρ σ (Matrix.single j.1 j.2 1) i.1 i.2

noncomputable def ccrWeightedVector {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Matrix n n ℂ) (i : n × n) : ℂ :=
  cfc Real.sqrt σ i.1 i.2

-- Equations (59) and (63) in the orthonormal matrix-unit basis.
noncomputable def ccrGeodesicRelativeEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (ρ σ : Matrix n n ℂ) : ℝ :=
  (star (ccrWeightedVector σ) ⬝ᵥ
    (cfc (fun z : ℝ => z * Real.log z) (ccrGeodesicModular t ρ σ) *ᵥ ccrWeightedVector σ)).re

noncomputable def ccrOneSidedCMI (t : ℝ) (τ : Matrix CCRQubit CCRQubit ℂ)
    (ρ : Matrix CCRThreeQubits CCRThreeQubits ℂ) : ℝ :=
  ccrGeodesicRelativeEntropy t ρ (ccrMarginalAB ρ ⊗ₖ τ) -
    ccrGeodesicRelativeEntropy t (ccrMarginalBC ρ) (ccrMarginalB ρ ⊗ₖ τ)

noncomputable def ccrTwoSidedCMI (t : ℝ) (ρ : Matrix CCRThreeQubits CCRThreeQubits ℂ) : ℝ :=
  ccrOneSidedCMI t (ccrMarginalC ρ) ρ

def wishpool_target_prop : Prop :=
  ∃ R S : ℕ → Matrix CCRThreeQubits CCRThreeQubits ℂ,
    (∀ n, (R n).PosDef ∧ (S n).PosDef) ∧
    (∀ n, (R n).trace = 1 ∧ (S n).trace = 1) ∧
    (∀ n, ccrMarginalAB (R n) = ccrMarginalAB (S n)) ∧
    (∀ n,
      ccrMarginalB (R n) = ccrMixedBit ∧ ccrMarginalB (S n) = ccrMixedBit ∧
      ccrMarginalAC (R n) = ccrMixedPair ∧ ccrMarginalAC (S n) = ccrMixedPair ∧
      ccrMarginalBC (R n) = ccrMixedPair ∧ ccrMarginalBC (S n) = ccrMixedPair) ∧
    Tendsto (fun n => ccrTraceDistance (R n) (S n)) atTop (𝓝[>] (0 : ℝ)) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      Tendsto (fun n => ccrOneSidedCMI t ccrMixedBit (R n) -
        ccrOneSidedCMI t ccrMixedBit (S n)) atTop (𝓝 (Real.log 2)) ∧
      Tendsto (fun n => ccrTwoSidedCMI t (R n) -
        ccrTwoSidedCMI t (S n)) atTop (𝓝 (Real.log 2))
