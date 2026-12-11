-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.GeodesicCMI.CapelCostaRicoForwardGeodesicCommonSequence

open D5.S3.Quantum.Foundation.FiniteStateChannel.DensityState (trace_eq_one)
open D5.S3.Quantum.Information.GeodesicCMI.CapelCostaRicoReverseGeodesicCMI (toMatrix)

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨pairs, gaps⟩ :=
    D5.S3.Quantum.Information.GeodesicCMI.CapelCostaRicoForwardGeodesicCMI.result
  unfold wishpool_target_prop
  refine ⟨(fun n => toMatrix (pairs.ρ n)), (fun n => toMatrix (pairs.σ n)),
    pairs.faithful, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    change Matrix.trace (pairs.ρ n).val = 1 ∧ Matrix.trace (pairs.σ n).val = 1
    exact ⟨trace_eq_one (pairs.ρ n), trace_eq_one (pairs.σ n)⟩
  · exact pairs.sameAB
  · exact pairs.fixedMarginals
  · exact pairs.distance
  · intro t ht₀ ht₁
    exact gaps t ht₀ ht₁
