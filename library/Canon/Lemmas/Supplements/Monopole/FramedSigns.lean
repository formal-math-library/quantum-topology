/-
The signs of trajectories for framings that give the orientations of the critical classes.
-/
import Canon.Lemmas.Supplements.DeterminantLine.Framing
import Canon.Lemmas.Supplements.Monopole.FramingSigns
import Canon.Lemmas.Supplements.Monopole.OrientedTrajectories
import Canon.Lemmas.MonopoleFloer.GaugeSigns
import Canon.Lemmas.MonopoleFloer.Signs.NormalPoints

/-!
# Signs for given framings

The orientations of two critical classes are given by framings of the operators of their
representatives.  Then the signs of the trajectories between the classes can be found by gluing for
these framings.

## Main result

* `Supplements.isSignOf_iff_of_ofFraming`: **the signs** of the classes of trajectories.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Filter FurtherProofs.MonopoleKnot AdditionalLemmas
open SingularInstanton (Border relSign)

noncomputable section

namespace Supplements

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : IsTame he u q) (d : OrientationData he u q) {a b : CriticalClass he u q}
  {f f' : Border (ExtendedPath Y) (ExtendedPath Y)}
  (hf : ∃ h, d.orientation a = .ofFraming (f := f) h)

include hq hf

/-- The framing of an orientation that a framing gives has the relative sign one to it. -/
private theorem relSign_framing_eq_one : relSign (endOperator he u q (d.representative a))
    (weightedPaths Y) (weightedPaths Y) (evalForms Y) (d.framing a) f = 1 := by
  obtain ⟨hf, h⟩ := hf
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  have ha := (d.isRepresentedBy a).1
  have hT := solvableOperator_of_isLocalFrameOn (he := he) hu hu0
    (SeibergWitten.contMDiff_direction he u hu hu0)
  rw [OrientationData.framing, h]
  refine OperatorOrientation.relSign_framing_ofFraming (U0 := slowPaths Y 0) (T0 := slowPaths Y 0)
    ?_ hf
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact SliceDatum.isLinearMap_endOperator
    (D := ⟨Y, e, he, u, hu, hu0, q, hq, univ, fun _ _ _ _ => trivial⟩) hT ⟨_, ha⟩

/-- **The sign of a class of trajectories** is found by gluing along a member, for all framings that
give the orientations of the two classes. -/
theorem isSignOf_iff_of_ofFraming (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (hf' : ∃ h, d.orientation b = .ofFraming (f := f') h)
    {B : (ℝ → BlownUp Y) → Border (ExtendedPath Y) (ExtendedPath Y) → Prop}
    {P : Set (ℝ → BlownUp Y)} (hP : ∀ γ ∈ P, (∃ x y : CriticalClass he u q,
      IsTrajectory he u q x y γ) ∧ ∀ β, B γ β → IsLeastBorder he u q γ β) {σ : ℤ} :
    d.IsSignOf B a b P σ ↔ ∃ γ ∈ P, ∃ g ∈ gaugeGroup Y,
      TendsToPoint e atBot γ (d.representative a) ∧
        TendsToPoint e atTop γ ((d.representative b).gauge (e := e) he u g) ∧ ∃ β, B γ β ∧
          IsGluingSign he u q γ β f (f'.transport (gaugePath (e := e) he u g)
            (gaugePath (e := e) he u fun y => (g y)⁻¹)) σ := by
  have hu := d.contMDiff_field
  have hu0 := d.field_ne_zero
  have ha := (d.isRepresentedBy a).1
  have hb := (d.isRepresentedBy b).1
  refine (isSignOf_iff hq d hP).trans (exists_congr fun γ => and_congr_right fun hγ =>
    exists_congr fun g => and_congr_right fun hg => and_congr_right fun h₀ =>
      and_congr_right fun h₁ => exists_congr fun β => and_congr_right fun hβ => ?_)
  obtain ⟨⟨x, y, hxy⟩, hB⟩ := hP γ hγ
  exact isGluingSign_iff_of_relSign_eq_one hu hu0 hq hxy (hN _ ha) (hN _ (hb.gauge hu hu0 hq hg))
    h₀ h₁ (hB β hβ).1 hf.1 (d.isOrientation a).2
    (isFraming_endOperator_gauge hu hu0 hq hg hb.1 hf'.1)
    (isFraming_endOperator_gauge hu hu0 hq hg hb.1 (d.isOrientation b).2)
    (relSign_framing_eq_one hq d hf) ((relSign_gauge hu hu0 hq hg (fun _ => hb.1.1) _ _ _).trans
      (relSign_framing_eq_one hq d hf'))

end Supplements
