/-
Iterated tensor products of lists of objects of a monoidal category: the comparison of the
product of a concatenation with the product of the two products, and its coherence.
-/
import Canon.RibbonGraph.Graph
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Tensor products of lists of objects

`RibbonGraphB.tensorList` is the tensor product of a list of objects of a monoidal category,
bracketed to the right, with the unit object for the empty list and the object itself for a list
of length one. This file compares the product of a concatenation of two lists with the tensor
product of the two products.

## Main definitions and results

* `RibbonGraphB.tensorListCons`: the product of `X :: L` is `X ⊗` the product of `L`.
* `RibbonGraphB.tensorListAppend`: the product of `L ++ L'` is the tensor product of the
  products of `L` and of `L'`.
* `RibbonGraphB.tensorListAppend_assoc`: the two comparisons of the product of three lists
  agree, up to the associator.
* `RibbonGraphB.tensorListAppend_nil_hom`, `RibbonGraphB.tensorListAppend_nil_right`: the
  comparisons with the empty list are the unitors.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of the list `X :: L` is the tensor product of `X` and of the tensor
product of `L`: by the right unitor when `L` is empty, and by definition otherwise. -/
def tensorListCons (X : C) : ∀ L : List C, tensorList (X :: L) ≅ X ⊗ tensorList L
  | [] => (ρ_ X).symm
  | _ :: _ => Iso.refl _

/-- The comparison `tensorListCons` commutes with an equality of the tails. -/
theorem tensorListCons_inv_eqToHom (X : C) {L L' : List C} (h : L = L') :
    (tensorListCons X L).inv ≫ eqToHom (congrArg (fun M => tensorList (X :: M)) h) =
      X ◁ eqToHom (congrArg tensorList h) ≫ (tensorListCons X L').inv := by
  subst h
  simp

/-- The tensor product of the concatenation `L ++ L'` is the tensor product of the tensor
products of `L` and of `L'`. -/
def tensorListAppend : ∀ L L' : List C, tensorList L ⊗ tensorList L' ≅ tensorList (L ++ L')
  | [], L' => λ_ (tensorList L')
  | X :: L, L' =>
    whiskerRightIso (tensorListCons X L) (tensorList L') ≪≫ α_ X (tensorList L) (tensorList L') ≪≫
      whiskerLeftIso X (tensorListAppend L L') ≪≫ (tensorListCons X (L ++ L')).symm

/-- The comparison of the empty list with a list on its right is the left unitor. -/
theorem tensorListAppend_nil_hom (L' : List C) :
    (tensorListAppend [] L').hom = (λ_ (tensorList L')).hom := rfl

/-- The comparison for a list `X :: L` in terms of the comparison for `L`. -/
theorem tensorListAppend_cons_hom (X : C) (L L' : List C) :
    (tensorListAppend (X :: L) L').hom =
      (tensorListCons X L).hom ▷ tensorList L' ≫ (α_ X (tensorList L) (tensorList L')).hom ≫
        X ◁ (tensorListAppend L L').hom ≫ (tensorListCons X (L ++ L')).inv := rfl

/-- The comparison of a list with the empty list on its right is the right unitor. -/
theorem tensorListAppend_nil_right (L : List C) :
    (tensorListAppend L []).hom =
      (ρ_ (tensorList L)).hom ≫ eqToHom (congrArg tensorList (List.append_nil L).symm) := by
  induction L with
  | nil =>
    rw [tensorListAppend_nil_hom]
    simp only [eqToHom_refl, Category.comp_id]
    exact unitors_equal
  | cons X L ih =>
    rw [tensorListAppend_cons_hom, ih]
    have h' := tensorListCons_inv_eqToHom X (List.append_nil L).symm
    have hr : (tensorListCons X L).hom ▷ 𝟙_ C ≫ (α_ X (tensorList L) (𝟙_ C)).hom ≫
        X ◁ (ρ_ (tensorList L)).hom =
        (ρ_ (tensorList (X :: L))).hom ≫ (tensorListCons X L).hom := by
      rw [← rightUnitor_naturality]
      simp
    change (tensorListCons X L).hom ▷ 𝟙_ C ≫ (α_ X (tensorList L) (𝟙_ C)).hom ≫
        X ◁ ((ρ_ (tensorList L)).hom ≫ eqToHom _) ≫ (tensorListCons X (L ++ [])).inv = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h', reassoc_of% hr]
    simp

/-- **Associativity of the comparison.** The two ways of comparing the tensor product of three
lists with the product of their concatenation agree, up to the associator. -/
theorem tensorListAppend_assoc (L L' L'' : List C) :
    (tensorListAppend L L').hom ▷ tensorList L'' ≫ (tensorListAppend (L ++ L') L'').hom ≫
        eqToHom (congrArg tensorList (List.append_assoc L L' L'')) =
      (α_ (tensorList L) (tensorList L') (tensorList L'')).hom ≫
        tensorList L ◁ (tensorListAppend L' L'').hom ≫ (tensorListAppend L (L' ++ L'')).hom := by
  induction L with
  | nil =>
    change (λ_ (tensorList L')).hom ▷ tensorList L'' ≫ (tensorListAppend L' L'').hom ≫ 𝟙 _ =
      (α_ (𝟙_ C) (tensorList L') (tensorList L'')).hom ≫
        𝟙_ C ◁ (tensorListAppend L' L'').hom ≫ (λ_ (tensorList (L' ++ L''))).hom
    rw [leftUnitor_naturality]
    simp
  | cons X L ih =>
    have h' := tensorListCons_inv_eqToHom X (List.append_assoc L L' L'')
    have ih' := congrArg (fun f => X ◁ f) ih
    simp only [MonoidalCategory.whiskerLeft_comp] at ih'
    change ((tensorListCons X L).hom ▷ tensorList L' ≫ (α_ X (tensorList L) (tensorList L')).hom ≫
        X ◁ (tensorListAppend L L').hom ≫ (tensorListCons X (L ++ L')).inv) ▷ tensorList L'' ≫
        ((tensorListCons X (L ++ L')).hom ▷ tensorList L'' ≫
          (α_ X (tensorList (L ++ L')) (tensorList L'')).hom ≫
          X ◁ (tensorListAppend (L ++ L') L'').hom ≫ (tensorListCons X (L ++ L' ++ L'')).inv) ≫
        eqToHom (congrArg (fun M => tensorList (X :: M)) (List.append_assoc L L' L'')) =
      (α_ (tensorList (X :: L)) (tensorList L') (tensorList L'')).hom ≫
        tensorList (X :: L) ◁ (tensorListAppend L' L'').hom ≫
        ((tensorListCons X L).hom ▷ tensorList (L' ++ L'') ≫
          (α_ X (tensorList L) (tensorList (L' ++ L''))).hom ≫
          X ◁ (tensorListAppend L (L' ++ L'')).hom ≫ (tensorListCons X (L ++ (L' ++ L''))).inv)
    simp only [Category.assoc, h', comp_whiskerRight, inv_hom_whiskerRight_assoc]
    rw [associator_naturality_middle_assoc, reassoc_of% ih', pentagon_assoc,
      whisker_exchange_assoc, associator_naturality_left_assoc,
      associator_naturality_right_assoc]

/-- The comparison of a concatenation commutes with an equality of the first lists. -/
theorem eqToHom_whiskerRight_tensorListAppend {M M' : List C} (h : M = M') (N : List C) :
    eqToHom (congrArg tensorList h) ▷ tensorList N ≫ (tensorListAppend M' N).hom =
      (tensorListAppend M N).hom ≫ eqToHom (congrArg (fun L => tensorList (L ++ N)) h) := by
  subst h
  simp

/-- The comparison of a concatenation commutes with an equality of the second lists. -/
theorem whiskerLeft_eqToHom_tensorListAppend (M : List C) {N N' : List C} (h : N = N') :
    tensorList M ◁ eqToHom (congrArg tensorList h) ≫ (tensorListAppend M N').hom =
      (tensorListAppend M N).hom ≫ eqToHom (congrArg (fun L => tensorList (M ++ L)) h) := by
  subst h
  simp

/-- The comparison of an empty list with a list on its right is the left unitor. -/
theorem eqToHom_whiskerRight_tensorListAppend_of_eq_nil {M : List C} (h : M = []) (N : List C)
    (h' : 𝟙_ C = tensorList M) :
    eqToHom h' ▷ tensorList N ≫ (tensorListAppend M N).hom =
      (λ_ (tensorList N)).hom ≫ eqToHom (by rw [h]; rfl) := by
  subst h
  change 𝟙 (𝟙_ C) ▷ tensorList N ≫ (λ_ (tensorList N)).hom = _
  simp

/-- The comparison of a list with an empty list on its right is the right unitor. -/
theorem whiskerLeft_eqToHom_tensorListAppend_of_eq_nil (M : List C) {N : List C} (h : N = [])
    (h' : 𝟙_ C = tensorList N) :
    tensorList M ◁ eqToHom h' ≫ (tensorListAppend M N).hom =
      (ρ_ (tensorList M)).hom ≫ eqToHom (by rw [h, List.append_nil]) := by
  subst h
  change tensorList M ◁ 𝟙 (𝟙_ C) ≫ (tensorListAppend M []).hom = _
  rw [tensorListAppend_nil_right]
  simp

end RibbonGraphB
