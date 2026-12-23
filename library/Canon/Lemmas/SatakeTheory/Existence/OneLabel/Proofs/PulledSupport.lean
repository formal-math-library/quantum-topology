import Canon.Lemmas.LanglandsTheory.Kashiwara.SubPrestack
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceDGPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues

/-!
# Supports of pullbacks of crystals

The values of the pullback of a crystal are those at the images.  So the pullback of a crystal that
vanishes off a set of points vanishes off the points that go there.

## Main results

* `SatakeTheory.OneLabel.ZeroOver.pullback`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (avoiding)

namespace SatakeTheory

variable {k : Type u} [Field k] {E P : ClassicalPrestack k}
  (G : E.toBasedCategory ⥤ᵇ P.toBasedCategory)

/-- The homology of a pullback is that at the images. -/
theorem OneLabel.homologyVanishes_crystalPullback_iff [CharZero k] (M : Crystals P) (z) (n : ℤ) :
    (∀ a, ((Prestack.valueTuple E.deRham ((crystalPullback G).obj M).as.as z).obj
        a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((Prestack.valueTuple P.deRham M.as.as
        ((Prestack.dgPointsMap (deRhamMap G)).app _ z)).obj a).toDGModule.HomologyVanishes n := by
  have e := Prestack.valueTuple_pullback (deRhamMap G) M.as.as z
  rw [← e]
  exact Iff.rfl

variable {S : Set P.obj} (hS : ∀ {a b : P.obj}, (a ⟶ b) → a ∈ S → b ∈ S)

include hS

theorem obj_mem_avoiding {e : E.obj} (he : e ∈ avoiding E {e | G.obj e ∈ S}) :
    G.obj e ∈ avoiding P S := fun b f hb hbS => by
  obtain ⟨e', χ, θ, hθ, -⟩ := Kashiwara.CutOut.exists_hom_map_lift G f
  have := BunPicard.isIso_of_isHomLift_id P θ (R := P.p.obj b)
  have h := IsHomLift.domain_eq P.p (𝟙 (P.p.obj b)) θ
  exact he e' χ ((G.w_obj e').symm.trans h ▸ hb) (hS (inv θ) hbS)

/-- **Supports of pullbacks.** -/
theorem OneLabel.ZeroOver.pullback [CharZero k] {M : Crystals P} (hM : ZeroOver (avoiding P S) M) :
    ZeroOver (avoiding E {e | G.obj e ∈ S}) ((crystalPullback G).obj M) := fun y hy n =>
  (homologyVanishes_crystalPullback_iff G M y n).2 (hM _ (by
    rw [classicalPointAt_dgPointsMap]
    exact obj_mem_avoiding G hS hy) n)

end SatakeTheory

end
