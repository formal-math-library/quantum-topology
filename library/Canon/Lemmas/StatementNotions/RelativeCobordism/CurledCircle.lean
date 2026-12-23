/-
The circle twisted with a cable, read as a class of Kirby diagrams.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistedCircle
import Canon.Lemmas.StatementNotions.RelativeCobordism.BlowDown
import Canon.Lemmas.StatementNotions.RelativeCobordism.Reading
import Canon.Lemmas.Tangle.Ribbon.Realisation

/-!
# The circle twisted with a cable, read as a class of Kirby diagrams

In the presented ribbon category the circle `TangleB.RibbonCat.twistedCircle` beside the strands of
a word gets a full twist together with them.  It is read as a circle that gets a positive or
negative curl together with the bundle beside it, which is blown down.

## Main results

* `StatementNotions.KirbyReading.reading_twistedCircle`: the reading of the circle.
* `StatementNotions.KirbyReading.frontBoundaryRel_reading_twistedCircle`: the circle is blown down.
-/

open CategoryTheory MonoidalCategory
open TangleB (RibbonCat)
open TangleB.RibbonCat (ofList)
open Kirby Kirby.KirbyTangleCat

noncomputable section

namespace StatementNotions.KirbyReading

attribute [local instance] strandPairing

/-- Equalities of words are read as equalities of rows. -/
theorem reading_iso_heq {u v : RibbonCat} (e : u ≅ v) {h : u = v} (he : e.hom = eqToHom h)
    {A B : KirbyTangleCat} (hA : reading.obj u = A) (h' : A = B) :
    HEq (reading.map e.hom) (eqToIso h').hom ∧ HEq (reading.map e.inv) (eqToIso h').inv := by
  subst h hA h'
  obtain rfl : e = Iso.refl u := Iso.ext he
  exact ⟨heq_of_eq (reading.map_id u), heq_of_eq (reading.map_id u)⟩

/-- The power `1` or `-1` of the twist of a word is read as the curl of the bundle. -/
theorem reading_twistWordAut (b : Bool) (w : List Bool) :
    reading.map (RibbonCat.twistWordAut w ^ (if b then 1 else -1 : ℤ)).hom =
      bundleTwist b (KirbyTangleCat.mk w.length) := by
  cases b
  · rw [if_neg (by simp), zpow_neg_one]
    exact reading_twist_inv (ofList w)
  · rw [if_pos rfl, zpow_one]
    exact reading_twistApp (ofList w)

/-- The circle twisted with a cable is read as the circle that gets a curl together with the
bundle. -/
theorem reading_twistedCircle (b : Bool) (w : List Bool) :
    reading.map (RibbonCat.twistedCircle (if b then 1 else -1) w) =
      LoopTurn.closing (bundleTwist b (KirbyTangleCat.mk w.length ⊗ strand)) := by
  have hm : ∀ {u v v' : RibbonCat} (f : u ⟶ v) (g : v ⟶ v'), reading.map (f ≫ g) =
    reading.map f ≫ reading.map g := fun f g => reading.map_comp f g
  have hn : ∀ u : List Bool, reading.obj (ofList w ⊗ ofList u) =
    KirbyTangleCat.mk w.length ⊗ KirbyTangleCat.mk u.length :=
      fun u => reading_obj_tensor (ofList w) (ofList u)
  have hw : reading.obj ((ofList w ⊗ RibbonCat.pt false) ⊗ RibbonCat.pt true) =
      (KirbyTangleCat.mk w.length ⊗ strand) ⊗ strand :=
    (reading_obj_tensor (ofList (w ++ [false])) (RibbonCat.pt true)).trans
      (congrArg (· ⊗ strand) (hn [false]))
  refine eq_of_heq ?_
  rw [RibbonCat.twistedCircle, hm, hm, hm, hm, hm, hm, LoopTurn.closing, LoopTurn.bendAt]
  simp only [Category.assoc]
  refine comp_heq_comp rfl (hn []) rfl
    (reading_iso_heq _ (RibbonCat.rightUnitor_hom_eq _) (hn []) _).2 ?_
  refine comp_heq_comp (hn []) (hn [false, true]) rfl
    ((reading_whiskerLeft (ofList w) (RibbonCat.cup false)).trans
      (whiskerLeft_heq rfl rfl rfl (heq_of_eq (reading_cup false)))) ?_
  refine comp_heq_comp (hn [false, true]) hw rfl
    (reading_iso_heq _ (RibbonCat.associator_hom_eq _ _ _) hw _).2 ?_
  refine comp_heq_comp hw hw rfl ((reading_whiskerRight _ (RibbonCat.pt true)).trans
    (whiskerRight_heq rfl (hn [false]) (hn [false])
      ((heq_of_eq (reading_twistWordAut b (w ++ [false]))).trans
        (bundleTwist_heq b (hn [false]))))) ?_
  refine comp_heq_comp hw (hn [false, true]) rfl
    (reading_iso_heq _ (RibbonCat.associator_hom_eq _ _ _) hw _).1 ?_
  exact comp_heq_comp (hn [false, true]) (hn []) rfl
    ((reading_whiskerLeft (ofList w) (RibbonCat.cap' false)).trans
      (whiskerLeft_heq rfl rfl rfl (heq_of_eq (reading_cap true))))
    (reading_iso_heq _ (RibbonCat.rightUnitor_hom_eq _) (hn []) _).1

/-- A circle twisted with a cable is blown down: its reading is the identity up to front boundary
equivalence. -/
theorem frontBoundaryRel_reading_twistedCircle (b : Bool) (w : List Bool) :
    FrontBoundaryRel (reading.map (RibbonCat.twistedCircle (if b then 1 else -1) w))
      (𝟙 (KirbyTangleCat.mk w.length)) := by
  rw [reading_twistedCircle]
  exact frontBoundaryRel_closing_bundleTwist b (KirbyTangleCat.mk w.length)

end StatementNotions.KirbyReading

end
