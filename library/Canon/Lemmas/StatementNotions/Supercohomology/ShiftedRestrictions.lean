import Canon.Lemmas.StatementNotions.Supercohomology.PassageMaps
import Canon.Lemmas.StatementNotions.Supercohomology.ShiftedCells

/-!
# Restrictions of shifted even cells

The shifts of even cells commute with restrictions along maps of vertices.

## Main results

* `StatementNotions.EvenCells.restrict_act`: this statement.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion

noncomputable section

namespace StatementNotions

open FurtherProofs Cells KappaPassage
open FurtherProofs.EmergentFermions (FermionLines)

variable {ι κ : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  (t : κ → ι) {i j l : κ}

/-- A 2-morphism with a parity of a restricted linear Gray category. -/
abbrev OddHom.unrestrict {x y : (X.reindex t).toGrayCat.hom i j}
    {f g : OddArrow (X.reindex t) F x y} (η : OddHom f g) : OddHom (X := X) (F := F) (i := t i)
      (j := t j) (x := x) (y := y) ⟨f.toHom⟩ ⟨g.toHom⟩ :=
  ⟨η.parity, η.arrow⟩

namespace OddCells

/-- Words of 2-morphisms of a restricted linear Gray category. -/
def unrestrict : OddCells (X.reindex t) F i j →* OddCells X F (t i) (t j) :=
  lift (fun η => (η.unrestrict t).word)
    (fun η θ => OddHom.word_comp (η.unrestrict t) (θ.unrestrict t))
    (fun f => OddHom.word_id (X := X) (i := t i) (j := t j) ⟨f.toHom⟩)

theorem unrestrict_word {x y : (X.reindex t).toGrayCat.hom i j} {f g : OddArrow (X.reindex t) F x y}
    (η : OddHom f g) : unrestrict t η.word = (η.unrestrict t).word := rfl

theorem unrestrict_tensorLeft (a : (X.reindex t).toGrayCat.hom i j)
    (ω : OddCells (X.reindex t) F j l) : unrestrict t (tensorLeft a ω) =
      tensorLeft (X := X) (i := t i) (j := t j) a (unrestrict t ω) := by
  refine DFunLike.congr_fun (f := (unrestrict t).comp (tensorLeft a))
    (g := (tensorLeft (X := X) (i := t i) (j := t j) a).comp (unrestrict t)) (hom_ext fun η => ?_) ω
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, tensorLeft_word, unrestrict_word, unrestrict_word]
  rfl

theorem unrestrict_tensorRight (b : (X.reindex t).toGrayCat.hom j l)
    (ω : OddCells (X.reindex t) F i j) : unrestrict t (tensorRight b ω) =
      tensorRight (X := X) (j := t j) (l := t l) b (unrestrict t ω) := by
  refine DFunLike.congr_fun (f := (unrestrict t).comp (tensorRight b))
    (g := (tensorRight (X := X) (j := t j) (l := t l) b).comp (unrestrict t))
      (hom_ext fun η => ?_) ω
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, tensorRight_word, unrestrict_word,
    unrestrict_word]
  rfl

theorem unrestrict_right {x y z : (X.reindex t).toGrayCat.hom i j} (q : y ⟶ z)
    {f g : OddArrow (X.reindex t) F x y} (η : OddHom f g) :
    unrestrict t (right q η.word) =
      right (X := X) (i := t i) (j := t j) (y := y) (z := z) q (unrestrict t η.word) :=
  (congrArg (unrestrict t) (right_word q η)).trans
    (right_word (X := X) (i := t i) (j := t j) (y := y) (z := z) q (η.unrestrict t)).symm

end OddCells

variable {w : ℂ} (P : KappaPassage X F w)

theorem KappaPassage.unrestrict_passPow {x y : (X.reindex t).toGrayCat.hom i j} (f : x ⟶ y)
    (p : ZMod 2) : OddCells.unrestrict t ((P.reindex t).passPow f p).word =
      (P.passPow (i := t i) (j := t j) (x := x) (y := y) f p).word := by
  obtain rfl | rfl := eq_zero_or_eq_one p
  · refine Eq.trans ?_ (P.word_passPow_zero (i := t i) (j := t j) (x := x) (y := y) f).symm
    rw [word_passPow_zero, map_one]
  · refine Eq.trans ?_ (P.word_passPow_one (i := t i) (j := t j) (x := x) (y := y) f).symm
    rw [word_passPow_one]
    rfl

namespace EvenCells

variable {z : ι → ι → ZMod 2} (hz : ∀ a b c, z b c + z a c + z a b = 0) (c : EvenCells X F.line)

theorem unrestrict_oddAssoc_restrict (a b d e : κ) :
    OddCells.unrestrict t ((c.restrict t).oddAssoc a b d e).word =
      (c.oddAssoc (t a) (t b) (t d) (t e)).word := rfl

theorem unrestrict_actPass (a b d e : κ) : OddCells.unrestrict t ((c.restrict t).actPass
    (P.reindex t) (z := fun a b => z (t a) (t b)) (fun _ _ _ => hz _ _ _) a b d e).word =
      (c.actPass P hz (t a) (t b) (t d) (t e)).word := by
  rw [word_actPass, word_actPass, OddCells.unrestrict_tensorLeft, OddCells.unrestrict_tensorRight]
  refine congrArg (OddCells.tensorLeft _) (congrArg (OddCells.tensorRight _) ?_)
  exact P.unrestrict_passPow t _ _

/-- The restriction of shifted cells is the shift of the restriction. -/
theorem restrict_act : (c.act P hz).restrict t =
    (c.restrict t).act (P.reindex t) (z := fun a b => z (t a) (t b)) fun _ _ _ => hz _ _ _ := by
  let c' := (c.restrict t).act (P.reindex t) (z := fun a b => z (t a) (t b)) fun _ _ _ => hz _ _ _
  have h a b d e : ((c.act P hz).oddAssoc (t a) (t b) (t d) (t e)).word =
      ((c'.oddAssoc a b d e).unrestrict t).word := by
    refine Eq.trans ?_ (OddCells.unrestrict_word t _)
    rw [word_oddAssoc_act, word_oddAssoc_act, map_mul, OddCells.unrestrict_tensorLeft,
      unrestrict_oddAssoc_restrict, ← unrestrict_actPass]
    exact congrArg (· * _) (OddCells.unrestrict_right t (c'.mul a d e) _).symm
  have h' a b d e := OddHom.eq_of_word rfl rfl rfl rfl (h a b d e)
  refine ext' (fun _ _ => rfl) (fun _ _ _ => rfl) (fun a b d e => (h' a b d e).1) fun a b d e => ?_
  rw [← cell_oddAssoc, ← cell_oddAssoc]
  exact (h' a b d e).2

end EvenCells

end StatementNotions
