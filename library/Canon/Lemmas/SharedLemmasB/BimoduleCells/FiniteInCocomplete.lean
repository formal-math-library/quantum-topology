/-
The bicategory of finite bimodule categories inside that of finitely cocomplete ones.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Cells
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Finite bimodule categories among the finitely cocomplete ones

The library has two bicategories of bimodule categories with right exact functors: one for finite
tensor categories and finite bimodule categories, one for tensor categories that are only finitely
cocomplete and essentially small. The first is the part of the second that consists of the finite
bimodule categories: a strict pseudofunctor from the first to the second is bijective on
1-morphisms and on 2-morphisms, and its values are exactly the bimodule categories whose underlying
linear category is finite. The two bicategories list the two acting categories in opposite orders.

* `SharedLemmasB.finiteBimodules`: the strict pseudofunctor.
* `SharedLemmasB.finiteBimodules_map_bijective`, `SharedLemmasB.finiteBimodules_map₂_bijective`.
* `SharedLemmasB.exists_finiteBimodules_obj_eq_iff`: its values.
-/

namespace SharedLemmasB

open CategoryTheory TensorCat HigherFusion

universe w

variable {k : Type w} [Field k]

/-- The strict pseudofunctor that regards finite bimodule categories between finite tensor
categories as bimodule categories between finitely cocomplete tensor categories. -/
def finiteBimodules (A B : FinTensorCat.{w, w, w + 1} k) :
    StrictPseudofunctor (FinBimodCat k A B) (BimodCatC k (finToCatC B) (finToCatC A)) :=
  StrictPseudofunctor.mk'
    { obj := finBimodToCatC
      map := finHomToCatC
      map₂ := fun η => η }

variable {A B : FinTensorCat.{w, w, w + 1} k}

/-- The 1-morphisms between finite bimodule categories are the same in both bicategories. -/
theorem finiteBimodules_map_bijective (M N : FinBimodCat k A B) :
    Function.Bijective ((finiteBimodules A B).map : (M ⟶ N) → _) :=
  Function.bijective_id

/-- The 2-morphisms between 1-morphisms of finite bimodule categories are the same in both
bicategories. -/
theorem finiteBimodules_map₂_bijective {M N : FinBimodCat k A B} (f g : M ⟶ N) :
    Function.Bijective ((finiteBimodules A B).map₂ : (f ⟶ g) → _) :=
  Function.bijective_id

/-- A bimodule category between finite tensor categories comes from a finite bimodule category
exactly when its underlying linear category is finite. -/
theorem exists_finiteBimodules_obj_eq_iff (M : BimodCatC k (finToCatC B) (finToCatC A)) :
    (∃ N : FinBimodCat k A B, (finiteBimodules A B).obj N = M) ↔ IsFiniteAbelian k M.carrier := by
  constructor
  · rintro ⟨N, rfl⟩
    exact N.isFiniteAbelian
  · intro h
    exact ⟨{ carrier := M.carrier
             leftAction := M.leftAction
             rightAction := M.rightAction
             bimodule := M.bimodule
             isFiniteAbelian := h
             leftAction_bilinear := M.leftAction_bilinear
             rightAction_bilinear := M.rightAction_bilinear }, rfl⟩

end SharedLemmasB
