/-
Orientations of critical classes orient the trajectories between them.
-/
import Canon.Lemmas.Supplements.Monopole.GluingSign
import Canon.Lemmas.Supplements.Monopole.OrientedEnds
import Canon.MonopoleFloer.IntegralHomology

/-!
# Orientations of critical classes orient trajectories

A trajectory from the representative of one critical class to a gauge transform of that of another
is oriented at its ends by the orientations of the two classes.  So the signs of the trajectories
that are counted are found by gluing.

## Main results

* `Supplements.orientsTrajectory`: the ends of a trajectory are oriented.
* `Supplements.isSignOf_iff`: **the signs** of the classes of trajectories.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Filter AdditionalLemmas
open SingularInstanton (Border)

noncomputable section

namespace Supplements

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTame he u q) (d : OrientationData he u q) {a b : CriticalClass he u q}

include hq

/-- **The orientations of two classes** orient the ends of the trajectories between them. -/
theorem orientsTrajectory {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q x y γ) (h₀ : TendsToPoint e atBot γ (d.representative a))
    {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (h₁ : TendsToPoint e atTop γ ((d.representative b).gauge (e := e) he u g))
    {β : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hβ : β.IsFraming (pathOperator he u q γ fun _ => 0) (weightedPaths Y) (weightedPaths Y)
      (evalForms Y)) :
    OrientsTrajectory he u q γ β (d.framing a) ((d.framing b).transport (gaugePath (e := e) he u g)
      (gaugePath (e := e) he u fun y => (g y)⁻¹)) :=
  orientsTrajectory_of_isFraming d.contMDiff_field d.field_ne_zero hq (d.isRepresentedBy a).1
    (d.isRepresentedBy b).1 (d.isOrientation a).2 (d.isOrientation b).2 hγ hg h₀ h₁ hβ

/-- **The sign of a class of trajectories** is found by gluing along a member, for borders with the
fewest unknowns. -/
theorem isSignOf_iff {B : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop}
    {P : Set (ℝ → BlownUp Y)} (hP : ∀ γ ∈ P, (∃ x y : CriticalClass he u q,
      IsTrajectory he u q x y γ) ∧ ∀ β, B γ β → IsLeastBorder he u q γ β) {σ : ℤ} :
    d.IsSignOf B a b P σ ↔ ∃ γ ∈ P, ∃ g ∈ gaugeGroup Y,
      TendsToPoint e atBot γ (d.representative a) ∧
        TendsToPoint e atTop γ ((d.representative b).gauge (e := e) he u g) ∧ ∃ β, B γ β ∧
          IsGluingSign he u q γ β (d.framing a) ((d.framing b).transport (gaugePath (e := e) he u g)
            (gaugePath (e := e) he u fun y => (g y)⁻¹)) σ := by
  refine exists_congr fun γ => and_congr_right fun hγ => exists_congr fun g =>
    and_congr_right fun hg => and_congr_right fun h₀ => and_congr_right fun h₁ =>
      exists_congr fun β => and_congr_right fun hβ => ?_
  obtain ⟨⟨x, y, h⟩, h'⟩ := hP γ hγ
  exact (orientsTrajectory hq d h h₀ hg h₁ (h' β hβ).1).isTrajectorySign_iff (h' β hβ)

end Supplements
