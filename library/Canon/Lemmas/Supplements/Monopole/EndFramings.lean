/-
Framings of the operators of the critical points of monopole Floer theory, also of the reducible ones.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Framing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Orientations

/-!
# Framings at the ends of a trajectory

The operators on the cylinder which orient non-degenerate critical points have framings, whether the
point lies on the boundary of the blow-up or inside.

## Main result

* `Supplements.Monopole.exists_framings`: representatives of the critical classes with framings.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace Supplements.Monopole

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **The classes of non-degenerate critical points** have representatives whose operators have
framings. -/
theorem exists_framings
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    ∃ (r : CriticalClass he u q → BlownUp Y)
      (f : CriticalClass he u q → SingularInstanton.Border (ExtendedPath Y) (ExtendedPath Y)),
      ∀ a, a.IsRepresentedBy he u q (r a) ∧
        (f a).IsFraming (endOperator he u q (r a)) (weightedPaths Y) (weightedPaths Y)
          (evalForms Y) := by
  have hr (a : CriticalClass he u q) : ∃ c, a.IsRepresentedBy he u q c :=
    Quot.inductionOn a fun c => ⟨c.1, c.2, rfl⟩
  choose r hr using hr
  have hf (a : CriticalClass he u q) :
      ∃ b : SingularInstanton.Border (ExtendedPath Y) (ExtendedPath Y),
        b.IsFraming (endOperator he u q (r a)) (weightedPaths Y) (weightedPaths Y)
          (evalForms Y) := by
    by_cases h0 : (r a).radius = 0
    · exact exists_isFraming_endOperator_reducible hu hu0 hq (hc _ (hr a).choose) h0
    · obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
      exact SliceDatum.exists_isFraming_endOperator
        (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) (hc _ (hr a).choose) h0
  choose f hf using hf
  exact ⟨r, f, fun a => ⟨hr a, hf a⟩⟩

end Supplements.Monopole
