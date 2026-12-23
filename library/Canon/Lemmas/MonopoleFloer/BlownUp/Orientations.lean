/-
Orientations of the critical points of monopole Floer theory, also of the reducible ones.
-/
import Canon.Lemmas.Supplements.Monopole.EndFramings
import Canon.MonopoleFloer.IntegralHomology

/-!
# Orientations of critical points

The operators which orient non-degenerate critical points have framings.  So data whose critical
points are non-degenerate can be oriented.

## Main result

* `MonopoleFloer.nonempty_orientationData`: the orientations.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **Data with non-degenerate critical points can be oriented.** -/
theorem nonempty_orientationData
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    Nonempty (OrientationData he u q) :=
  have ⟨r, _, h⟩ := Supplements.Monopole.exists_framings hu hu0 hq hc
  ⟨⟨hu, hu0, r, fun a => (h a).1, fun a => .ofFraming (h a).2⟩⟩

end MonopoleFloer
