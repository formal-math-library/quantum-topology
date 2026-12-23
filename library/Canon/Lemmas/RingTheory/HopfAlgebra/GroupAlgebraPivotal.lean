import Canon.RingTheory.HopfAlgebra.Representation
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Group algebras: pivotal elements and traces in the regular representation

Computations used in the examples of pivotal and spherical elements of a Hopf algebra.

* `HopfAlgebra.FDRep.regular`: a finite-dimensional algebra acting on itself on the left, and
  `HopfAlgebra.FDRep.regularMul`: multiplication by an element of a commutative algebra as an
  endomorphism of it.
* `HopfAlgebra.PivotalElement.ofCommGroup`: in the group algebra of a commutative group every
  group element is pivotal.
* `HopfAlgebra.trace_lmul_single`: left multiplication by a group element `g` on the group algebra
  of a finite group has trace `|G|` if `g = 1` and `0` otherwise.
* `HopfAlgebra.trace_sq_zmod_two`: over the field with two elements an endomorphism and its square
  have the same trace.
-/

universe u

namespace HopfAlgebra

open MonoidAlgebra

variable (k : Type u) [Field k]

/-- The regular representation of a finite-dimensional algebra: the algebra acts on itself by
multiplication on the left. -/
noncomputable def FDRep.regular (U : Type u) [Ring U] [Algebra k U] [Module.Finite k U] :
    FDRep k U where
  carrier := U
  ρ := Algebra.lmul k U

/-- Multiplication by an element of a commutative finite-dimensional algebra, as an endomorphism
of the regular representation. -/
noncomputable def FDRep.regularMul (U : Type u) [CommRing U] [Algebra k U] [Module.Finite k U]
    (z : U) : FDRep.regular k U ⟶ FDRep.regular k U :=
  FDRep.Hom.mk (Algebra.lmul k U z) fun a => LinearMap.ext fun x => mul_left_comm z a x

/-- In the group algebra of a commutative group every group element `g` is pivotal: `[g]` is
group-like, and the square of the antipode, which is the identity, is conjugation by `[g]`. -/
noncomputable def PivotalElement.ofCommGroup {G : Type*} [CommGroup G] (g : G) :
    PivotalElement k (MonoidAlgebra k G) where
  val := single g 1
  isGroupLikeElem := isGroupLikeElem_single_one g
  antipode_antipode x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, mul_zero, zero_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, add_mul]
    | single h c => simp [MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single]

/-- On the group algebra of a finite group, left multiplication by a group element `g` has trace
`|G|` if `g = 1` and `0` otherwise. -/
theorem trace_lmul_single {G : Type u} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    LinearMap.trace k (MonoidAlgebra k G) (Algebra.lmul k (MonoidAlgebra k G) (single g 1)) =
      if g = 1 then (Fintype.card G : k) else 0 := by
  have hr (h : G) : (MonoidAlgebra.basis G k).repr (single h 1) = Finsupp.single h 1 := by
    rw [← MonoidAlgebra.basis_apply, Module.Basis.repr_self]
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, MonoidAlgebra.single_mul_single, hr,
    Finsupp.single_apply]

/-- Over the field with two elements an endomorphism of a finite-dimensional space and its square
have the same trace: `tr (f²) = (tr f)² = tr f`. -/
theorem trace_sq_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (f : V →ₗ[ZMod 2] V) :
    LinearMap.trace (ZMod 2) V (f ∘ₗ f) = LinearMap.trace (ZMod 2) V f := by
  classical
  have b := Module.finBasis (ZMod 2) V
  rw [LinearMap.trace_eq_matrix_trace _ b, LinearMap.trace_eq_matrix_trace _ b,
    LinearMap.toMatrix_comp b b b, ← pow_two, ZMod.trace_pow_card, ZMod.pow_card]

end HopfAlgebra
