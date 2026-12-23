/-
The class of a map to the circle, for products, inverses and composites of maps.
-/
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.ThreeManifold.FiberedClass

/-!
# The class of a map to the circle

The class in `H¹(N; ℤ) = Hom(π₁(N), ℤ)` of a map `N → S¹` is additive for the pointwise product of
maps, and it vanishes when the map has a continuous logarithm.

## Main results

* `Published3.inducedClassOfMap_mul`, `Published3.inducedClassOfMap_inv`: products and inverses.
* `Published3.inducedClassOfMap_one`: the constant map `1`.
* `Published3.inducedClassOfMap_comp`: the class of a composite, on the classes of loops.
* `Published3.inducedClassOfMap_eq_one`: the class over a simply connected space.
-/

namespace Published3

universe u v

variable {N : Type u} {M : Type v} [TopologicalSpace N] [TopologicalSpace M]

/-- The class of a map to the circle in terms of the isomorphism `π₁(S¹) ≅ ℤ` of the lemma
library. -/
theorem inducedClassOfMap_apply (f : C(N, Circle)) (x : N) (γ : FundamentalGroup.Concat N x) :
    Circle.inducedClassOfMap f x γ =
      Circle.fundamentalGroupEquiv (f x) (FundamentalGroup.map f x γ.unop) :=
  Circle.ofAdd_round_monodromy_exp _ _

/-- The class of the pointwise product of two maps to the circle is the sum of their classes. -/
theorem inducedClassOfMap_mul (f g : C(N, Circle)) (x : N) :
    Circle.inducedClassOfMap (f * g) x =
      Circle.inducedClassOfMap f x * Circle.inducedClassOfMap g x :=
  MonoidHom.ext fun γ => by
    rw [MonoidHom.mul_apply, inducedClassOfMap_apply, inducedClassOfMap_apply,
      inducedClassOfMap_apply, Circle.fundamentalGroupEquiv_map_mul]

/-- The class of the constant map `1` is zero. -/
theorem inducedClassOfMap_one (x : N) : Circle.inducedClassOfMap (1 : C(N, Circle)) x = 1 := by
  have h := inducedClassOfMap_mul (1 : C(N, Circle)) 1 x
  rw [mul_one] at h
  exact (left_eq_mul.1 h)

/-- The class of the pointwise inverse of a map to the circle is minus its class. -/
theorem inducedClassOfMap_inv (f : C(N, Circle)) (x : N) :
    Circle.inducedClassOfMap f⁻¹ x = (Circle.inducedClassOfMap f x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← inducedClassOfMap_mul, inv_mul_cancel, inducedClassOfMap_one]

/-- The class of `f ∘ i` at a loop `γ` is the class of `f` at the loop `i ∘ γ`. -/
theorem inducedClassOfMap_comp (f : C(M, Circle)) (i : C(N, M)) {x : N} (γ : Path x x) :
    Circle.inducedClassOfMap (f.comp i) x (FundamentalGroup.Concat.mk γ) =
      Circle.inducedClassOfMap f (i x) (FundamentalGroup.Concat.mk (γ.map i.continuous)) :=
  rfl

/-- Every map from a simply connected space to the circle has class zero. -/
theorem inducedClassOfMap_eq_one [SimplyConnectedSpace N] (f : C(N, Circle)) (x : N) :
    Circle.inducedClassOfMap f x = 1 :=
  MonoidHom.ext fun γ => by
    have h : γ.unop = 1 := Subsingleton.elim _ _
    rw [inducedClassOfMap_apply, h, map_one, map_one, MonoidHom.one_apply]

end Published3
