import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ZeroProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ReachedVanishing

/-!
# Supports of crystals are seen on covers

A crystal vanishes off a set of points if its pullback along a morphism that covers all points
smooth locally vanishes off the points that go there.

## Main results

* `SatakeTheory.OneLabel.ZeroOver.of_coversLocus`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap isConservative_dmodPullback_of_reached
  restrictPointsLift restrictPointsι)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory.OneLabel

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S : Set P.obj} {S' : Set E.obj} {M : Crystals P}

/-- **Supports are seen on covers.** -/
theorem ZeroOver.of_coversLocus (h : CoversLocus Φ Set.univ) (hS : ∀ e ∈ S', Φ.obj e ∈ S)
    (hM : ZeroOver (avoiding E S') ((crystalPullback Φ).obj M)) : ZeroOver (avoiding P S) M := by
  have hR {a b : P.obj} (f : a ⟶ b) (ha : a ∈ avoiding P S) : b ∈ avoiding P S :=
    fun c g => ha c (f ≫ g)
  let q := restrictPointsι P (· ∈ avoiding P S) hR
  let q' := restrictPointsι E (Φ.obj · ∈ avoiding P S) fun f => hR (Φ.map f)
  let Φ' := restrictPointsLift (hP := hR) (q'.comp Φ) fun e => e.property
  have hz' : Limits.IsZero ((crystalPullback q').obj ((crystalPullback Φ).obj M)) :=
    (isZero_iff_forall_homologyVanishes _).2 fun w n =>
      (homologyVanishes_crystalPullback_iff q' _ w n).2 (hM _ (by
        rw [classicalPointAt_dgPointsMap]
        exact fun b f hb hbS => (ClassicalPrestack.classicalPointAt w).property (Φ.obj b) (Φ.map f)
          (Φ.w_obj b ▸ hb) (hS b hbS)) n)
  have hz : Limits.IsZero ((crystalPullback q).obj M) := by
    refine SatakeTheory.Tori.isZero_of_isZero_obj_sheafPullback (q := Φ')
      (isConservative_dmodPullback_of_reached Φ' fun x hx p => ?_)
      (hz'.of_iso (eqToIso (Functor.congr_obj
        ((crystalPullback_comp Φ' q).symm.trans (crystalPullback_comp q' Φ)) M)))
    obtain ⟨b, m, hm⟩ := h.exists_smooth x.obj trivial hx p
    exact ⟨⟨b, hR m x.property⟩, ⟨Φ.obj b, hR m x.property⟩, ObjectProperty.homMk m, ⟨𝟙 _⟩, hm⟩
  intro y hy n
  obtain ⟨z, rfl, -⟩ := exists_dgPoint_lift q y (w := ⟨_, hy⟩) rfl
  exact (homologyVanishes_crystalPullback_iff q M z n).1
    ((isZero_iff_forall_homologyVanishes _).1 hz z n)

end SatakeTheory.OneLabel

end
