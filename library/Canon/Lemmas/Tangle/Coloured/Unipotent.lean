import Canon.Lemmas.Tangle.Coloured.Value
import Canon.Lemmas.Tangle.Ribbon.EvalAut
import Canon.Lemmas.CategoryTheory.MatMonoidal.Unipotent

/-!
# The action of an elementary unipotent automorphism of a family on the images of sign words

Let `U` be a finite family of objects of a ribbon category `C`, with two distinct members `x`,
`y` and a morphism `g` from the object of `x` to the object of `y`. The elementary unipotent
automorphism `Mat_.unipotent U hxy g` of `U` acts on the image of every sign word in the
additive envelope, by itself on the letters `true` and by the dual of its inverse on the letters
`false` (`TangleB.RibbonCat.autLetter`). The entries of this action:

* `listMap_autLetter_unipotent_apply_ne_zero`: a nonzero entry joins two members that choose,
  at every letter, the same member of `U` or the two members `x` and `y`;
* `listMap_autLetter_unipotent_apply_join_heq`: between two members that differ in one letter
  `true`, where they choose `x` and `y`, the entry is `g` at that letter;
* `listMap_autLetter_unipotent_symm_apply_join_heq`: for the inverse automorphism, between two
  members that differ in one letter `false`, where they choose `y` and `x`, the entry is the
  dual of `g` at that letter.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace CategoryTheory

/-- The dual of a zero morphism is zero. -/
theorem rightAdjointMate_zero {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X Y : C} [HasRightDual X] [HasRightDual Y] :
    ((0 : X ⟶ Y)ᘁ : Yᘁ ⟶ Xᘁ) = 0 := by
  simp [rightAdjointMate]

end CategoryTheory

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C]

section Letters

variable (U : Mat_ C)

/-- A nonzero entry of a tensor product of matrices over a sign word joins two members whose
chosen members of `U` are related, letter by letter, by the nonzero entries of the matrices. -/
theorem listMap_apply_ne_zero (E : ∀ s : Bool, valuationObj U s ⟶ valuationObj U s)
    {R : U.ι → U.ι → Prop}
    (hE : ∀ (s : Bool) (a b : (valuationObj U s).ι), E s a b ≠ 0 →
      R (letterColour U ⟨s, a⟩) (letterColour U ⟨s, b⟩))
    (w : List Bool) {i k : (listObj (valuationObj U) w).ι} (h : listMap E w i k ≠ 0) :
    List.Forall₂ R (memberColours U w i) (memberColours U w k) := by
  induction w with
  | nil => exact List.Forall₂.nil
  | cons s w ih =>
    obtain ⟨a, i⟩ := i
    obtain ⟨b, k⟩ := k
    obtain ⟨h₁, h₂⟩ := Mat_.listMap_cons_apply_ne_zero (valuationObj U) E s w h
    exact List.Forall₂.cons (hE s a b h₁) (ih h₂)

variable {U} {x y : U.ι} (hxy : x ≠ y) (g : U.X x ⟶ U.X y)

/-- The diagonal entries of the action of an elementary unipotent automorphism on the objects of
the two signs are identities. -/
theorem autLetter_unipotent_apply_self (s : Bool) (c : (valuationObj U s).ι) :
    autLetter (Mat_.unipotent U hxy g) s c c = 𝟙 ((valuationObj U s).X c) := by
  cases s
  · exact (Mat_.rightAdjointMate_apply (Mat_.unipotent U hxy g).inv c c).trans
      ((congrArg rightAdjointMate (Mat_.unipotent_inv_apply_self U hxy g c)).trans
        rightAdjointMate_id)
  · exact Mat_.unipotent_hom_apply_self U hxy g c

/-- The diagonal entries of the action of the inverse of an elementary unipotent automorphism on
the objects of the two signs are identities. -/
theorem autLetter_unipotent_symm_apply_self (s : Bool) (c : (valuationObj U s).ι) :
    autLetter (Mat_.unipotent U hxy g).symm s c c = 𝟙 ((valuationObj U s).X c) := by
  cases s
  · exact (Mat_.rightAdjointMate_apply (Mat_.unipotent U hxy g).hom c c).trans
      ((congrArg rightAdjointMate (Mat_.unipotent_hom_apply_self U hxy g c)).trans
        rightAdjointMate_id)
  · exact Mat_.unipotent_inv_apply_self U hxy g c

/-- A nonzero entry of the action of an elementary unipotent automorphism on the objects of the
two signs lies on the diagonal or joins the two members `x` and `y`. -/
theorem autLetter_unipotent_apply_ne_zero (s : Bool) (a b : (valuationObj U s).ι)
    (h : autLetter (Mat_.unipotent U hxy g) s a b ≠ 0) :
    letterColour U ⟨s, a⟩ = letterColour U ⟨s, b⟩ ∨
      (letterColour U ⟨s, a⟩ = x ∧ letterColour U ⟨s, b⟩ = y) ∨
      (letterColour U ⟨s, a⟩ = y ∧ letterColour U ⟨s, b⟩ = x) := by
  cases s
  · have h' : (Mat_.unipotent U hxy g).inv b a ≠ 0 := fun e =>
      h ((Mat_.rightAdjointMate_apply (Mat_.unipotent U hxy g).inv a b).trans
        ((congrArg rightAdjointMate e).trans rightAdjointMate_zero))
    by_contra hn
    rw [not_or, not_or] at hn
    exact h' (Mat_.unipotent_inv_apply_of_ne U hxy g (fun e => hn.1 e.symm)
      fun e => hn.2.2 ⟨e.2, e.1⟩)
  · by_contra hn
    rw [not_or, not_or] at hn
    exact h (Mat_.unipotent_hom_apply_of_ne U hxy g hn.1 hn.2.1)

/-- A nonzero entry of the action of the inverse of an elementary unipotent automorphism on the
objects of the two signs lies on the diagonal or joins the two members `x` and `y`. -/
theorem autLetter_unipotent_symm_apply_ne_zero (s : Bool) (a b : (valuationObj U s).ι)
    (h : autLetter (Mat_.unipotent U hxy g).symm s a b ≠ 0) :
    letterColour U ⟨s, a⟩ = letterColour U ⟨s, b⟩ ∨
      (letterColour U ⟨s, a⟩ = x ∧ letterColour U ⟨s, b⟩ = y) ∨
      (letterColour U ⟨s, a⟩ = y ∧ letterColour U ⟨s, b⟩ = x) := by
  cases s
  · have h' : (Mat_.unipotent U hxy g).hom b a ≠ 0 := fun e =>
      h ((Mat_.rightAdjointMate_apply (Mat_.unipotent U hxy g).hom a b).trans
        ((congrArg rightAdjointMate e).trans rightAdjointMate_zero))
    by_contra hn
    rw [not_or, not_or] at hn
    exact h' (Mat_.unipotent_hom_apply_of_ne U hxy g (fun e => hn.1 e.symm)
      fun e => hn.2.2 ⟨e.2, e.1⟩)
  · by_contra hn
    rw [not_or, not_or] at hn
    exact h (Mat_.unipotent_inv_apply_of_ne U hxy g hn.1 hn.2.1)

end Letters

section Words

variable {U : Mat_ C} {x y : U.ι} (hxy : x ≠ y) (g : U.X x ⟶ U.X y)

/-- A nonzero entry of the action of an elementary unipotent automorphism on the image of a
sign word joins two members that choose, at every letter, the same member of `U` or the two
members `x` and `y`. -/
theorem listMap_autLetter_unipotent_apply_ne_zero (w : List Bool)
    {i k : (listObj (valuationObj U) w).ι}
    (h : listMap (autLetter (Mat_.unipotent U hxy g)) w i k ≠ 0) :
    List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
      (memberColours U w i) (memberColours U w k) :=
  listMap_apply_ne_zero U _ (autLetter_unipotent_apply_ne_zero hxy g) w h

/-- A nonzero entry of the action of the inverse of an elementary unipotent automorphism on the
image of a sign word joins two members that choose, at every letter, the same member of `U` or
the two members `x` and `y`. -/
theorem listMap_autLetter_unipotent_symm_apply_ne_zero (w : List Bool)
    {i k : (listObj (valuationObj U) w).ι}
    (h : listMap (autLetter (Mat_.unipotent U hxy g).symm) w i k ≠ 0) :
    List.Forall₂ (fun a b => a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x))
      (memberColours U w i) (memberColours U w k) :=
  listMap_apply_ne_zero U _ (autLetter_unipotent_symm_apply_ne_zero hxy g) w h

/-- The entry of the action of an elementary unipotent automorphism on the image of a sign
word, between two members that differ in one letter `true`, where they choose `x` and `y`: the
morphism `g` at that letter, between the passive letters. -/
theorem listMap_autLetter_unipotent_apply_join_heq (l r : List Bool)
    (kL : (listObj (valuationObj U) l).ι) (kR : (listObj (valuationObj U) r).ι) :
    HEq (listMap (autLetter (Mat_.unipotent U hxy g)) (l ++ true :: r)
        (Mat_.join (valuationObj U) l (true :: r) (kL, (x, kR)))
        (Mat_.join (valuationObj U) l (true :: r) (kL, (y, kR))))
      (letterMap signedObj (memberWord U l kL) (x := (U.X x, true)) (y := (U.X y, true)) g
        (memberWord U r kR)) :=
  (Mat_.listMap_apply_join_heq (valuationObj U) _ (autLetter_unipotent_apply_self hxy g) l true r
    kL x y kR).trans
    (letterMap_heq (map_signedObj_memberWord U l kL).symm (map_signedObj_memberWord U r kR).symm
      rfl rfl (heq_of_eq (Mat_.unipotent_hom_apply U hxy g)))

/-- The entry of the action of the inverse of an elementary unipotent automorphism on the image
of a sign word, between two members that differ in one letter `false`, where they choose `y`
and `x`: the dual of the morphism `g` at that letter, between the passive letters. -/
theorem listMap_autLetter_unipotent_symm_apply_join_heq (l r : List Bool)
    (kL : (listObj (valuationObj U) l).ι) (kR : (listObj (valuationObj U) r).ι) :
    HEq (listMap (autLetter (Mat_.unipotent U hxy g).symm) (l ++ false :: r)
        (Mat_.join (valuationObj U) l (false :: r) (kL, (y, kR)))
        (Mat_.join (valuationObj U) l (false :: r) (kL, (x, kR))))
      (letterMap signedObj (memberWord U l kL) (x := (U.X y, false)) (y := (U.X x, false)) (gᘁ)
        (memberWord U r kR)) :=
  (Mat_.listMap_apply_join_heq (valuationObj U) _ (autLetter_unipotent_symm_apply_self hxy g) l
    false r kL y x kR).trans
    (letterMap_heq (map_signedObj_memberWord U l kL).symm (map_signedObj_memberWord U r kR).symm
      rfl rfl (heq_of_eq ((Mat_.rightAdjointMate_apply (Mat_.unipotent U hxy g).hom y x).trans
        (congrArg rightAdjointMate (Mat_.unipotent_hom_apply U hxy g)))))

end Words

end TangleB.RibbonCat
