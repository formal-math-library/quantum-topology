import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Bicategory
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Representations of presented linear 2-categories

A representation of a presented linear 2-category is a 2-functor to linear categories: a category
for each object, a linear functor for each 1-arrow and a natural transformation for each 2-arrow,
linearly in the 2-arrow and compatibly with both compositions.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe v u w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

/-- A 2-representation of a presented `k`-linear 2-category: a pseudofunctor to categories whose
values are `k`-linear categories and `k`-linear functors and whose action on 2-arrows is linear.



-/
structure Representation (S : TwoPresentation.{w} k L X Γ) extends
    Pseudofunctor S.Objects Cat.{v, u} where
  /-- The categories are preadditive. -/
  [preadditive : ∀ a, Preadditive (obj a)]
  /-- The categories are `k`-linear. -/
  [linear : ∀ a, Linear k (obj a)]
  map_additive : ∀ {a b : S.Objects} (f : a ⟶ b), (map f).toFunctor.Additive
  map_linear : ∀ {a b : S.Objects} (f : a ⟶ b),
    haveI := map_additive f
    Functor.Linear k (map f).toFunctor
  map₂_add : ∀ {a b : S.Objects} {f g : a ⟶ b} (η θ : f ⟶ g) (M : obj a),
    (map₂ (η + θ)).toNatTrans.app M = (map₂ η).toNatTrans.app M + (map₂ θ).toNatTrans.app M
  map₂_smul : ∀ {a b : S.Objects} {f g : a ⟶ b} (c : k) (η : f ⟶ g) (M : obj a),
    (map₂ (c • η)).toNatTrans.app M = c • (map₂ η).toNatTrans.app M

namespace Representation

variable {S : TwoPresentation.{w} k L X Γ} (ρ : Representation.{v, u} S)

instance (a : S.Objects) : Preadditive (ρ.obj a) := ρ.preadditive a

instance (a : S.Objects) : Linear k (ρ.obj a) := ρ.linear a

instance {a b : S.Objects} (f : a ⟶ b) : (ρ.map f).toFunctor.Additive := ρ.map_additive f

instance {a b : S.Objects} (f : a ⟶ b) : Functor.Linear k (ρ.map f).toFunctor := ρ.map_linear f

/-- The functor of a 1-arrow of the presentation.

-/
abbrev functor {x y : X} (f : S.ShiftedPath x y) : ρ.obj ⟨x⟩ ⥤ ρ.obj ⟨y⟩ :=
  (ρ.map (X := ⟨x⟩) (Y := ⟨y⟩) f).toFunctor

end Representation

end TwoPresentation

end Canon
