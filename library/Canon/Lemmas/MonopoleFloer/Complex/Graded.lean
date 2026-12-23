/-
Graded complexes with an action of degree minus two, and equivalences of them in low degrees.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour

/-!
# Graded complexes with an action

The complexes of monopole Floer homology are free modules with finitely many generators below each
degree.  The differential lowers the degree by one and `U` lowers it by two.

## Main definitions

* `MonopoleFloer.IsGradedComplex deg δ V`: a graded complex with an action.
* `MonopoleFloer.IsEquivalenceBelow N deg δ V deg' δ' V' f`: the map `f` is an isomorphism of the
  homologies in degrees below `N`.
-/

open Finsupp

namespace MonopoleFloer

variable {R : Type*} [CommRing R] {G G' : Type*}

/-- The linear map changes degrees by `j`. -/
def HasDegree (deg : G → ℤ) (deg' : G' → ℤ) (j : ℤ) (f : (G →₀ R) →ₗ[R] (G' →₀ R)) : Prop :=
  ∀ x, f (single x 1) ∈ supported R R {y | deg' y = deg x + j}

/-- The free module on `G` with the degrees `deg` has finitely many generators below each degree,
and the differential `δ` of degree minus one commutes with `V`, which has degree minus two. -/
structure IsGradedComplex (deg : G → ℤ) (δ V : Module.End R (G →₀ R)) : Prop where
  finite (n : ℤ) : {x | deg x ≤ n}.Finite
  hasDegree_differential : HasDegree deg deg (-1) δ
  hasDegree_action : HasDegree deg deg (-2) V
  differential_apply_differential (x : G →₀ R) : δ (δ x) = 0
  commute : Commute V δ

/-- The map `f` of degree zero is a chain map in degrees up to `N`, and in degrees below `N` it is
bijective on the homology and commutes there with the actions. -/
structure IsEquivalenceBelow (N : ℤ) (deg : G → ℤ) (δ V : Module.End R (G →₀ R)) (deg' : G' → ℤ)
    (δ' V' : Module.End R (G' →₀ R)) (f : (G →₀ R) →ₗ[R] (G' →₀ R)) : Prop where
  hasDegree : HasDegree deg deg' 0 f
  map_differential (x : G →₀ R) : x ∈ supported R R {x | deg x ≤ N} → f (δ x) = δ' (f x)
  mem_range (x : G →₀ R) : x ∈ supported R R {x | deg x < N} → δ x = 0 → f x ∈ LinearMap.range δ' →
    x ∈ LinearMap.range δ
  exists_sub_mem_range (y : G' →₀ R) : y ∈ supported R R {y | deg' y < N} → δ' y = 0 →
    ∃ x ∈ supported R R {x | deg x < N}, δ x = 0 ∧ f x - y ∈ LinearMap.range δ'
  map_action (x : G →₀ R) : x ∈ supported R R {x | deg x < N} → δ x = 0 →
    f (V x) - V' (f x) ∈ LinearMap.range δ'

end MonopoleFloer
