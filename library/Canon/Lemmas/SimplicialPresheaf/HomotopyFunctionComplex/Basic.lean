/-
Resolutions of diagrams of simplicial sets and the homotopy function complexes formed with them.
-/
import Canon.AlgebraicTopology.Reedy.Latching
import Canon.FurtherNotions.LocalObject

/-!
# Homotopy function complexes

A homotopy function complex from `A` to `Z` in a model category is formed with a cosimplicial
resolution of `A` and a fibrant approximation of `Z`, with a cofibrant approximation of `A` and a
simplicial resolution of `Z`, or with both resolutions (Hirschhorn, *Model categories and their
localizations*, Definition 17.4.1). The model category is here the injective one on the diagrams of
simplicial sets of a small shape.

## Main definitions

* `IsCosimplicialResolution`, `IsSimplicialResolution`: the two resolutions.
* `maps X Y`: the simplicial set of maps from a cosimplicial object to a simplicial object.
* `IsHomotopyFunctionMap s Z h`: the map `h` is the one induced by `s : A ⟶ B` from a homotopy
  function complex `map(B, Z)` to a homotopy function complex `map(A, Z)`.
-/

open CategoryTheory SimplicialPresheaf Limits Opposite Simplicial ComparisonTheorems.LocalObject

noncomputable section

universe v u

namespace FurtherNotions.HomotopyFunctionComplex

variable {C : Type u} [Category.{v} C]

/-- The simplicial set of maps from a cosimplicial object `X` to a simplicial object `Y`: its
`n`-simplices are the maps `Xⁿ ⟶ Yₙ`. It is the diagonal of the bisimplicial set of the maps
`Xᵖ ⟶ Y_q`. -/
def maps (X : SimplexCategory ⥤ C) (Y : SimplexCategoryᵒᵖ ⥤ C) : SSet.{v} where
  obj n := X.obj n.unop ⟶ Y.obj n
  map f := ↾fun φ ↦ X.map f.unop ≫ φ ≫ Y.map f
  map_id n := ConcreteCategory.hom_ext _ _ fun φ ↦
    show X.map (𝟙 n.unop) ≫ φ ≫ Y.map (𝟙 n) = φ by simp
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ ↦
    show X.map (g.unop ≫ f.unop) ≫ φ ≫ Y.map (f ≫ g) =
      X.map g.unop ≫ (X.map f.unop ≫ φ ≫ Y.map f) ≫ Y.map g by simp

/-- Composition with a map of cosimplicial objects. -/
def mapsPrecomp {X X' : SimplexCategory ⥤ C} (σ : X ⟶ X') (Y : SimplexCategoryᵒᵖ ⥤ C) :
    maps X' Y ⟶ maps X Y where
  app n := ↾fun φ ↦ σ.app n.unop ≫ φ
  naturality m n f := ConcreteCategory.hom_ext _ _ fun (φ : X'.obj m.unop ⟶ Y.obj m) ↦
    show σ.app n.unop ≫ X'.map f.unop ≫ φ ≫ Y.map f =
      X.map f.unop ≫ (σ.app m.unop ≫ φ) ≫ Y.map f by simp

/-- Composition with a map of simplicial objects. -/
def mapsPostcomp (X : SimplexCategory ⥤ C) {Y Y' : SimplexCategoryᵒᵖ ⥤ C} (τ : Y ⟶ Y') :
    maps X Y ⟶ maps X Y' where
  app n := ↾fun φ ↦ φ ≫ τ.app n
  naturality m n f := ConcreteCategory.hom_ext _ _ fun (φ : X.obj m.unop ⟶ Y.obj m) ↦
    show (X.map f.unop ≫ φ ≫ Y.map f) ≫ τ.app n =
      X.map f.unop ≫ (φ ≫ τ.app m) ≫ Y'.map f by simp

end FurtherNotions.HomotopyFunctionComplex

namespace FurtherNotions.HomotopyFunctionComplex

variable {J : Type u} [SmallCategory J] {A B Z : J ⥤ SSet.{u}}

/-- A **cosimplicial resolution** of `A`: a cosimplicial diagram that is Reedy cofibrant (its
latching maps `L_n X ⟶ Xⁿ` are cofibrations), with a map to the constant one at `A` that is a weak
equivalence in every degree. -/
structure IsCosimplicialResolution {X : SimplexCategory ⥤ J ⥤ SSet.{u}}
    (π : X ⟶ (Functor.const _).obj A) : Prop where
  /-- The map is a weak equivalence in every degree. -/
  weakEquivalence (n : SimplexCategory) : injectiveWeakEquivalences J (π.app n)
  /-- The latching maps are cofibrations. -/
  cofibration (n : ℕ) : injectiveCofibrations J (SimplicialObject.matchingMap n X.op).unop

/-- A **simplicial resolution** of `Z`: a simplicial diagram that is Reedy fibrant (its matching
maps `Y_n ⟶ M_n Y` are fibrations), with a map from the constant one at `Z` that is a weak
equivalence in every degree. -/
structure IsSimplicialResolution {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}}
    (ι : (Functor.const _).obj Z ⟶ Y) : Prop where
  /-- The map is a weak equivalence in every degree. -/
  weakEquivalence (n : SimplexCategoryᵒᵖ) : injectiveWeakEquivalences J (ι.app n)
  /-- The matching maps are fibrations. -/
  fibration (n : ℕ) : injectiveFibrations J (SimplicialObject.matchingMap n Y)

/-- The map `h` of simplicial sets is the one that `s : A ⟶ B` induces from a **homotopy function
complex** `map(B, Z)` to a homotopy function complex `map(A, Z)`, of one of the three kinds. -/
inductive IsHomotopyFunctionMap (s : A ⟶ B) (Z : J ⥤ SSet.{u}) :
    ∀ {M N : SSet.{u}}, (M ⟶ N) → Prop
  /-- Left: cosimplicial resolutions of `A` and `B`, a fibrant approximation of `Z`. -/
  | left {X X' : SimplexCategory ⥤ J ⥤ SSet.{u}}
      {π : X ⟶ (Functor.const _).obj A} (hπ : IsCosimplicialResolution π)
      {π' : X' ⟶ (Functor.const _).obj B} (hπ' : IsCosimplicialResolution π')
      (σ : X ⟶ X') (hσ : σ ≫ π' = π ≫ (Functor.const _).map s)
      (R : FibrantReplacement Z) :
      IsHomotopyFunctionMap s Z (mapsPrecomp σ ((Functor.const _).obj R.obj))
  /-- Right: cofibrant approximations of `A` and `B` (every diagram is cofibrant), a simplicial
  resolution of `Z`. -/
  | right {X X' : J ⥤ SSet.{u}} {p : X ⟶ A} (hp : injectiveWeakEquivalences J p)
      {p' : X' ⟶ B} (hp' : injectiveWeakEquivalences J p') (σ : X ⟶ X') (hσ : σ ≫ p' = p ≫ s)
      {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}} {ι : (Functor.const _).obj Z ⟶ Y}
      (hι : IsSimplicialResolution ι) :
      IsHomotopyFunctionMap s Z (mapsPrecomp ((Functor.const _).map σ) Y)
  /-- Two-sided: cosimplicial resolutions of `A` and `B`, a simplicial resolution of `Z`. -/
  | twoSided {X X' : SimplexCategory ⥤ J ⥤ SSet.{u}}
      {π : X ⟶ (Functor.const _).obj A} (hπ : IsCosimplicialResolution π)
      {π' : X' ⟶ (Functor.const _).obj B} (hπ' : IsCosimplicialResolution π')
      (σ : X ⟶ X') (hσ : σ ≫ π' = π ≫ (Functor.const _).map s)
      {Y : SimplexCategoryᵒᵖ ⥤ J ⥤ SSet.{u}} {ι : (Functor.const _).obj Z ⟶ Y}
      (hι : IsSimplicialResolution ι) :
      IsHomotopyFunctionMap s Z (mapsPrecomp σ Y)

end FurtherNotions.HomotopyFunctionComplex
