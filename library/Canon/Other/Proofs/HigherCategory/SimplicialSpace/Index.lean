import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Index categories for multi-simplicial spaces and Segal's category of finite pointed sets

This file fixes the indexing used for models of `(∞, n)`-categories by `n`-uple simplicial spaces
and of symmetric monoidal ones by diagrams of such spaces over Segal's category of finite pointed
sets. A *space* is a simplicial set, in any universe.
-/

open CategoryTheory

universe u

namespace Canon

/-- The category `Δ^n` of `n`-tuples of finite non-empty linear orders.

-/
abbrev MultiSimplex (n : ℕ) : Type := Fin n → SimplexCategory

/-- An `n`-uple simplicial space: a functor `(Δ^op)^n ⥤ sSet`.


-/
abbrev MultiSimplicialSpace (n : ℕ) := (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}

/-- An object of Segal's category `Γ` of finite pointed sets, in its skeletal form: the object
`⟨m⟩` has `m` points besides the base point.


-/
structure SegalGamma where
  /-- The number of points other than the base point. -/
  card : ℕ

namespace SegalGamma

/-- A morphism of finite pointed sets `⟨m⟩ ⟶ ⟨k⟩`, recorded by its values away from the base
point, with `none` standing for the base point.

-/
@[ext]
structure Hom (X Y : SegalGamma) where
  /-- The value at a point other than the base point. -/
  toFun : Fin X.card → Option (Fin Y.card)

instance : Category SegalGamma where
  Hom := Hom
  id _ := ⟨some⟩
  comp f g := ⟨fun i ↦ (f.toFun i).bind g.toFun⟩
  id_comp f := by ext1; funext i; rfl
  comp_id f := by ext1; funext i; show (f.toFun i).bind some = f.toFun i; cases f.toFun i <;> rfl
  assoc f g h := by ext1; funext i; exact Option.bind_assoc _ _ _

/-- The Segal map `γ_β : ⟨m⟩ ⟶ ⟨1⟩`, sending `β` to `1` and every other point to the base
point. -/
def proj (m : ℕ) (β : Fin m) : SegalGamma.mk m ⟶ SegalGamma.mk 1 :=
  { toFun := fun i ↦ if i = β then some 0 else none }

end SegalGamma

/-- A diagram of `n`-uple simplicial spaces over Segal's category of finite pointed sets,
written as one functor on the product of the index categories: an object of the category
`PSh_Δ(Γ × Δ^n)` of simplicial presheaves, `Γ` being opposite to finite pointed sets.


-/
abbrev GammaSpace (n : ℕ) := SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}

namespace GammaSpace

/-- The diagram as a functor from Segal's category to `n`-uple simplicial spaces. -/
def levels {n : ℕ} (A : GammaSpace n) : SegalGamma ⥤ MultiSimplicialSpace n :=
  Functor.curry.obj A

/-- The `n`-uple simplicial space sitting at an object `⟨m⟩`. -/
def level {n : ℕ} (A : GammaSpace n) (m : ℕ) : MultiSimplicialSpace n :=
  A.levels.obj (SegalGamma.mk m)

/-- The map between levels induced by a map of finite pointed sets. -/
def levelMap {n : ℕ} (A : GammaSpace n) {m k : ℕ}
    (f : SegalGamma.mk m ⟶ SegalGamma.mk k) : A.level m ⟶ A.level k :=
  A.levels.map f

end GammaSpace

end Canon
