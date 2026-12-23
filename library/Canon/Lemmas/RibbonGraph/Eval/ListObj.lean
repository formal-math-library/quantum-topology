/-
The two tensor products of a list of objects of a monoidal category.
-/
import Canon.Lemmas.RibbonGraph.Eval.TensorList
import Canon.Lemmas.Autonomous.ListTensor

/-!
# The two tensor products of a list of objects

The evaluation of an object of the category of ribbon diagrams is the product
`RibbonGraphB.tensorList` of the colours of its points, without a unit factor: the object itself
for a list of length one. The value of a tangle goes between the products
`Autonomous.listObj`, which end with a unit factor. This file compares the two.

* `RibbonGraphB.tensorListIso`: the comparison of the two products of a list.
* `RibbonGraphB.tensorListIso_append`: the comparison is compatible with the comparisons of the
  product of a concatenation with the tensor product of the two products.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace RibbonGraphB

variable {S : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] (o : S → C)

/-- The tensor product of the objects of a list without a unit factor is isomorphic to their
tensor product with a unit factor at the end: by the unitor. -/
def tensorListIso : ∀ l : List S, tensorList (l.map o) ≅ Autonomous.listObj o l
  | [] => Iso.refl _
  | x :: l => tensorListCons (o x) (l.map o) ≪≫ whiskerLeftIso (o x) (tensorListIso l)

/-- The comparison of the two products of the empty list is the identity of the unit. -/
@[simp]
theorem tensorListIso_nil : tensorListIso o [] = Iso.refl _ := rfl

/-- The comparison of the two products of a list `x :: l` in terms of the comparison for `l`. -/
theorem tensorListIso_cons_hom (x : S) (l : List S) :
    (tensorListIso o (x :: l)).hom =
      (tensorListCons (o x) (l.map o)).hom ≫ o x ◁ (tensorListIso o l).hom := rfl

/-- The comparison of the two products of a list with one entry is the inverse of the right
unitor. -/
theorem tensorListIso_singleton_hom (x : S) : (tensorListIso o [x]).hom = (ρ_ (o x)).inv := by
  rw [tensorListIso_cons_hom]
  change (ρ_ (o x)).inv ≫ o x ◁ 𝟙 (𝟙_ C) = _
  simp

/-- **The comparison of the two products is compatible with concatenation.** The comparison of
the products of `l ++ l'`, between the comparisons of the products of a concatenation with the
tensor products of the products, is the tensor product of the comparisons for `l` and `l'`. -/
theorem tensorListIso_append (l l' : List S) :
    (tensorListAppend (l.map o) (l'.map o)).hom ≫
        eqToHom (congrArg tensorList (List.map_append (f := o)).symm) ≫
          (tensorListIso o (l ++ l')).hom ≫ (Autonomous.appIso o l l').hom =
      (tensorListIso o l).hom ⊗ₘ (tensorListIso o l').hom := by
  induction l with
  | nil =>
    change (λ_ (tensorList (l'.map o))).hom ≫ 𝟙 _ ≫ (tensorListIso o l').hom ≫
      (λ_ (Autonomous.listObj o l')).inv = 𝟙 (𝟙_ C) ⊗ₘ (tensorListIso o l').hom
    simp
  | cons x l ih =>
    have h' := tensorListCons_inv_eqToHom (o x) (List.map_append (f := o) (l₁ := l) (l₂ := l')).symm
    have ih' := congrArg (fun f => o x ◁ f) ih
    simp only [MonoidalCategory.whiskerLeft_comp] at ih'
    change ((tensorListCons (o x) (l.map o)).hom ▷ tensorList (l'.map o) ≫
        (α_ (o x) (tensorList (l.map o)) (tensorList (l'.map o))).hom ≫
        o x ◁ (tensorListAppend (l.map o) (l'.map o)).hom ≫
        (tensorListCons (o x) (l.map o ++ l'.map o)).inv) ≫
        eqToHom (congrArg (fun M => tensorList (o x :: M))
          (List.map_append (f := o) (l₁ := l) (l₂ := l')).symm) ≫
        ((tensorListCons (o x) ((l ++ l').map o)).hom ≫ o x ◁ (tensorListIso o (l ++ l')).hom) ≫
        (o x ◁ (Autonomous.appIso o l l').hom ≫
          (α_ (o x) (Autonomous.listObj o l) (Autonomous.listObj o l')).inv) =
      ((tensorListCons (o x) (l.map o)).hom ≫ o x ◁ (tensorListIso o l).hom) ⊗ₘ
        (tensorListIso o l').hom
    simp only [Category.assoc]
    rw [reassoc_of% h', Iso.inv_hom_id_assoc, reassoc_of% ih']
    simp [tensorHom_def]

end RibbonGraphB
