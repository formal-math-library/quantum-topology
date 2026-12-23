/-
The flow of left multiplications along homotopies.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeSymbol
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily

/-!
# Homotopies of gauge transformations and of frame changes

The flow of the left multiplication by a gauge transformation is constant along a jointly smooth
family of gauge transformations and along a jointly smooth family of frame changes.

## Main results

* `FarTopology.InstantonClosed.leftFlow_eq_of_homotopy`: homotopies of gauge transformations.
* `FarTopology.InstantonClosed.leftFlow_eq_of_frame_homotopy`: homotopies of frame changes.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed Manifold Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **A homotopy of gauge transformations keeps the flow.** -/
theorem leftFlow_eq_of_homotopy {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsFrameChange (I := 𝓡 3) A) {Gs : ℝ → M → ℍ[ℝ]}
    (hs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × M => Gs q.1 q.2)
    (h : ∀ s, Gs s ∈ gaugeGroup M) :
    leftFlow e hA (h 0) = leftFlow e hA (h 1) := by
  refine gaugeFlow_eq_of_homotopy isCliffordSystem_hessianSymbol e.isFrame hA
    (fun s => isGaugeField_leftMul (h s)) ?_ fun b => ?_
  · exact componentMap.continuous.comp
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.comp hs.continuous.star)
  · have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace →L[ℝ] PairSpace) ∞
        fun q : ℝ × M => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (Gs q.1 q.2)) :=
      (componentMap.contMDiff.comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp hs) :)
    exact (SeibergWitten.contMDiff_frameDeriv_family e.isFrame b
      (F := fun s y => componentMap (ContinuousLinearMap.mul ℝ ℍ[ℝ] (Gs s y))) hG).continuous

/-- **A homotopy of frame changes keeps the flow.** -/
theorem leftFlow_eq_of_frame_homotopy {As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ s, IsFrameChange (I := 𝓡 3) (As s))
    (hs : ∀ a b, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × M => As q.1 q.2 a b)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    leftFlow e (hA 0) hg = leftFlow e (hA 1) hg :=
  gaugeFlow_eq_of_frame_homotopy isCliffordSystem_hessianSymbol e.isFrame hA
    (fun a b => (hs a b).continuous)
    (fun a b => (SeibergWitten.contMDiff_frameDeriv_family e.isFrame b
      (F := fun s y => As s y a b) (hs a b)).continuous)
    (isGaugeField_leftMul hg)

end FarTopology.InstantonClosed
