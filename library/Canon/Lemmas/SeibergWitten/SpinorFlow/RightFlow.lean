/-
The flow of right multiplications on the spinors of the extended Hessian.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge

/-!
# Right multiplications on spinors

Right multiplication of the spinors by a function with values in the unit quaternions commutes with
the symbol of the extended Hessian.  The spectral flow to the transform is the degree of the
function.

## Main results

* `SeibergWitten.SpinorFlow.gaugeFlow_eq_gaugeDegree`
-/

open Manifold
open scoped Manifold ContDiff Quaternion
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)

/-- **The flow of a right multiplication** of the spinors is its degree. -/
theorem gaugeFlow_eq_gaugeDegree {h : M → ℍ[ℝ]} (hh : h ∈ InstantonFloer.Closed.gaugeGroup M)
    {G G' : M → SpinorPair →L[ℝ] SpinorPair} (hG : IsGaugeField (I := 𝓡 3) sliceSymbol G G')
    (hGh : ∀ x v, G x v = WithLp.toLp 2 (v.fst, v.snd * h x)) :
    (gaugeFlow e.isFrame isFrameChange_one hG : ℝ) = InstantonFloer.Closed.gaugeDegree e h := by
  obtain ⟨G₁, G₁', hG₁, h1, h2⟩ := exists_isGaugeField_sliceSymbol e hh
  rw [← h2, gaugeFlow_congr isCliffordSystem_sliceSymbol e.isFrame isFrameChange_one hG hG₁
    fun x v => (hGh x v).trans (h1 x v.fst v.snd).symm]

end SeibergWitten.SpinorFlow
