import Canon.Lemmas.DouglasReutter.Strictification.Deloop
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Strict evaluation of signed words

A monoidal functor `f` from a category `C` to the endomorphisms of an object of a strict
bicategory extends to a functor on the signed words of `C` that takes concatenation to
composition on the nose and is monoidally isomorphic to `f` after forgetting words.

## Main definitions

* `ShortProofs.HigherFusion.WittVertices.eval f`: the extension of `f` to words.
* `ShortProofs.HigherFusion.WittVertices.evalIso f`: its comparison with `f` after forgetting words.

## Main results

* `ShortProofs.HigherFusion.WittVertices.eval_μ`: its tensor cells are identifications.
-/

universe v v' u u' u''

open CategoryTheory MonoidalCategory DouglasReutter DouglasReutter.SignedWord

namespace ShortProofs.HigherFusion.WittVertices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {B : Type u''} [Bicategory.{v', u'} B] [Bicategory.Strict B] {b : B} (f : C ⥤ (b ⟶ b))

/-- The composite of the values of the letters of a list. -/
def evalObj : List (C × Bool) → (b ⟶ b)
  | [] => 𝟙_ (b ⟶ b)
  | a :: l => f.obj (letterObj a) ⊗ evalObj l

/-- Lists in a row give composites. -/
theorem evalObj_append : ∀ l l' : List (C × Bool),
    evalObj f (l ++ l') = evalObj f l ⊗ evalObj f l'
  | [], _ => (Category.id_comp _).symm
  | a :: l, _ =>
    (congrArg (f.obj (letterObj a) ⊗ ·) (evalObj_append l _)).trans (Category.assoc _ _ _).symm

variable [f.Monoidal]

/-- The composite of the values of the letters is the value of their tensor product. -/
def evalObjIso : ∀ l : List (C × Bool), evalObj f l ≅ f.obj (listObj l)
  | [] => Functor.Monoidal.εIso f
  | _ :: l => whiskerLeftIso _ (evalObjIso l) ≪≫ Functor.Monoidal.μIso f _ _

open Functor.LaxMonoidal in
/-- The comparison respects merging of lists. -/
theorem evalObjIso_append : ∀ l l' : List (C × Bool),
    (evalObjIso f l).hom ▷ evalObj f l' ≫ f.obj (listObj l) ◁ (evalObjIso f l').hom ≫
        μ f (listObj l) (listObj l') ≫ f.map (mergeIso l l').hom =
      eqToHom (evalObj_append f l l').symm ≫ (evalObjIso f (l ++ l')).hom
  | [], l' => by
    change ε f ▷ evalObj f l' ≫ f.obj (𝟙_ C) ◁ (evalObjIso f l').hom ≫
      μ f (𝟙_ C) (listObj l') ≫ f.map (λ_ (listObj l')).hom = _
    rw [← whisker_exchange_assoc, ← left_unitality, leftUnitor_naturality]
    congr 1
    exact congrArg Iso.hom (Bicategory.Strict.leftUnitor_eqToIso _)
  | a :: l, l' => by
    have ih := evalObjIso_append l l'
    change (f.obj (letterObj a) ◁ (evalObjIso f l).hom ≫ μ f (letterObj a) (listObj l)) ▷
          evalObj f l' ≫ f.obj (letterObj a ⊗ listObj l) ◁ (evalObjIso f l').hom ≫
        μ f (letterObj a ⊗ listObj l) (listObj l') ≫
          f.map ((α_ _ _ _).hom ≫ letterObj a ◁ (mergeIso l l').hom) =
      eqToHom _ ≫ f.obj (letterObj a) ◁ (evalObjIso f (l ++ l')).hom ≫
        μ f (letterObj a) (listObj (l ++ l'))
    rw [comp_whiskerRight_assoc, ← whisker_exchange_assoc, Functor.map_comp,
      associativity_assoc, ← μ_natural_right, tensor_whiskerLeft_assoc, whisker_assoc_assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rw [ih, whiskerLeft_comp_assoc, whiskerLeft_eqToHom]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (congrArg (· ≫ _)
      (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso _ _ _))).trans (eqToHom_trans
        (Category.assoc (f.obj (letterObj a)) (evalObj f l) (evalObj f l')) _)

/-- The extension of a functor to words: concatenation goes to composition on the nose. -/
def eval : SignedWord C ⥤ (b ⟶ b) :=
  (forget C ⋙ f).copyObj (fun w => evalObj f w.letters) fun w => (evalObjIso f w.letters).symm

/-- The extension is the functor after forgetting words. -/
def evalIso : forget C ⋙ f ≅ eval f :=
  (forget C ⋙ f).isoCopyObj _ _

noncomputable instance evalMonoidal : (eval f).Monoidal :=
  Functor.Monoidal.transport (evalIso f)

instance evalIso_isMonoidal : NatTrans.IsMonoidal (evalIso f).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport _

omit [Bicategory.Strict B] in
/-- The unit cell of the extension is the identity. -/
theorem eval_ε : Functor.LaxMonoidal.ε (eval f) = 𝟙 (𝟙_ (b ⟶ b)) := by
  refine (Functor.Monoidal.transport_ε (evalIso f)).trans ?_
  rw [Functor.LaxMonoidal.comp_ε]
  change (Functor.LaxMonoidal.ε f ≫ f.map (𝟙 (𝟙_ C))) ≫ (Functor.Monoidal.εIso f).inv = _
  rw [f.map_id, Category.comp_id]
  exact (Functor.Monoidal.εIso f).hom_inv_id

/-- The tensor cells of the extension are identifications of equal composites. -/
theorem eval_μ (w w' : SignedWord C) :
    Functor.LaxMonoidal.μ (eval f) w w' =
      eqToHom (evalObj_append f w.letters w'.letters).symm := by
  refine (Functor.Monoidal.transport_μ (evalIso f) w w').trans ?_
  rw [Functor.LaxMonoidal.comp_μ]
  change ((evalObjIso f w.letters).hom ⊗ₘ (evalObjIso f w'.letters).hom) ≫
    (Functor.LaxMonoidal.μ f _ _ ≫ f.map (mergeIso w.letters w'.letters).hom) ≫
      (evalObjIso f (w.letters ++ w'.letters)).inv = _
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
    reassoc_of% (evalObjIso_append f w.letters w'.letters), Iso.hom_inv_id]
  exact Category.comp_id _

/-- The extension carries left whiskering to left whiskering. -/
theorem eval_whiskerLeft (w : SignedWord C) {v v' : SignedWord C} (h : v ⟶ v') :
    (eval f).map (w ◁ h) = eqToHom (evalObj_append f w.letters v.letters) ≫
      ((eval f).obj w ◁ (eval f).map h) ≫
      eqToHom (evalObj_append f w.letters v'.letters).symm := by
  have e := Functor.LaxMonoidal.μ_natural_right (eval f) w h
  rw [eval_μ, eval_μ] at e
  exact (eqToHom_comp_iff _ _ _).1 e.symm

/-- The extension carries right whiskering to right whiskering. -/
theorem eval_whiskerRight {v v' : SignedWord C} (h : v ⟶ v') (w : SignedWord C) :
    (eval f).map (h ▷ w) = eqToHom (evalObj_append f v.letters w.letters) ≫
      ((eval f).map h ▷ (eval f).obj w) ≫
      eqToHom (evalObj_append f v'.letters w.letters).symm := by
  have e := Functor.LaxMonoidal.μ_natural_left (eval f) h w
  rw [eval_μ, eval_μ] at e
  exact (eqToHom_comp_iff _ _ _).1 e.symm

instance eval_isEquivalence [f.IsEquivalence] : (eval f).IsEquivalence :=
  Functor.isEquivalence_of_iso (evalIso f)

section Braided

variable [BraidedCategory C] [BraidedCategory (b ⟶ b)] (g : C ⥤ (b ⟶ b)) [g.Braided]

/-- The extension of a braided functor is braided. -/
theorem eval_map_braiding (w w' : SignedWord C) :
    (eval g).map (β_ w w').hom = eqToHom (evalObj_append g w.letters w'.letters) ≫
      (β_ ((eval g).obj w) ((eval g).obj w')).hom ≫
      eqToHom (evalObj_append g w'.letters w.letters).symm := by
  let _ : (eval g).LaxBraided :=
    @Functor.LaxBraided.ofNatIso _ _ _ _ _ _ _ _ _ _ (evalIso g) _ _ (evalIso_isMonoidal g)
  have e := Functor.LaxBraided.braided (F := eval g) w w'
  rw [eval_μ, eval_μ] at e
  exact (eqToHom_comp_iff _ _ _).1 e

end Braided

end ShortProofs.HigherFusion.WittVertices
