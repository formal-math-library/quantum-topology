/-
The singular simplices of a space with a product.
-/
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.AlgebraicTopology.SingularSet

/-!
# The singular simplices of a space with a product

Let `G` be a space with an associative product and a unit, such that continuous maps from a compact
Hausdorff space to `G` have a continuous product.  Then the singular simplices of `G` form a
simplicial monoid.

## Main definitions

* `StatementNotions.SimplicialMonoid.HasCompactMul G`: the condition on `G`.
* `StatementNotions.SimplicialMonoid.singularSimplices G`: the simplicial monoid.
-/

open CategoryTheory

universe u

noncomputable section

namespace StatementNotions.SimplicialMonoid

/-- Continuous maps from a compact Hausdorff space to `G` have a continuous product. -/
class HasCompactMul (G : Type u) [TopologicalSpace G] [Monoid G] : Prop where
  continuous_mul {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] (f g : C(T, G)) :
    Continuous fun t => f t * g t

instance {G : Type u} [TopologicalSpace G] [Monoid G] [ContinuousMul G] : HasCompactMul G :=
  ⟨fun f g => f.continuous.mul g.continuous⟩

variable {G H : Type u} [TopologicalSpace G] [Monoid G] [HasCompactMul G] [TopologicalSpace H]
  [Monoid H] [HasCompactMul H]

/-- Continuous maps are multiplied point by point. -/
abbrev continuousMapMonoid (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] :
    Monoid C(T, G) where
  mul f g := ⟨fun t => f t * g t, HasCompactMul.continuous_mul f g⟩
  one := .const T 1
  mul_assoc f g h := ContinuousMap.ext fun t => mul_assoc (f t) (g t) (h t)
  one_mul f := ContinuousMap.ext fun t => one_mul (f t)
  mul_one f := ContinuousMap.ext fun t => mul_one (f t)

/-- Singular simplices are multiplied for each parameter. -/
abbrev singularSimplexMonoid (G : Type u) [TopologicalSpace G] [Monoid G] [HasCompactMul G]
    (j : SimplexCategoryᵒᵖ) : Monoid ((TopCat.toSSet.obj (.of G)).obj j) :=
  let := continuousMapMonoid (G := G) (stdSimplex ℝ (Fin (j.unop.len + 1)))
  (TopCat.toSSetObjEquiv (.of G) j).monoid

attribute [local instance] singularSimplexMonoid

variable (G) in
/-- The **simplicial monoid of the singular simplices** of `G`. -/
def singularSimplices : SimplicialObject MonCat.{u} where
  obj j := .of ((TopCat.toSSet.obj (.of G)).obj j)
  map θ := MonCat.ofHom
    { toFun := (TopCat.toSSet.obj (.of G)).map θ
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id _ := MonCat.ext fun σ => congr($((TopCat.toSSet.obj (.of G)).map_id _) σ)
  map_comp _ _ := MonCat.ext fun σ => congr($((TopCat.toSSet.obj (.of G)).map_comp _ _) σ)

/-- A continuous multiplicative map, on singular simplices. -/
def singularSimplicesMap (φ : G →* H) (hφ : Continuous φ) :
    singularSimplices G ⟶ singularSimplices H where
  app j := MonCat.ofHom
    { toFun := (TopCat.toSSet.map (TopCat.ofHom ⟨φ, hφ⟩)).app j
      map_one' := (TopCat.toSSetObjEquiv (.of H) j).injective <|
        ContinuousMap.ext fun _ => φ.map_one
      map_mul' _ _ := (TopCat.toSSetObjEquiv (.of H) j).injective <|
        ContinuousMap.ext fun _ => φ.map_mul _ _ }

end StatementNotions.SimplicialMonoid

end
