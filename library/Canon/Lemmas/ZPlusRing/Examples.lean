import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Examples of rings with a distinguished `ℤ`-basis

Material on Mathlib's rings and on rings given by tables of structure constants, for the tests
of `ℤ₊`-rings, based rings and Frobenius–Perron dimensions.  This file imports Mathlib only, so
that statements about the examples can be checked against changed definitions.

* `Module.Basis`: coordinates of products in a ring with a `ℤ`-basis.
* `StructureConstants`: the ring defined by a table of structure constants, and the tables of
  the Ising ring, of the representation ring of `S₃`, of the centre of the group ring of `S₃`,
  of a twisted rank two ring and of the cubic ring `ℤ[x] / (x³ - 2x² - 1)`.
* `QuadraticAlgebra`: the rank two rings with `ω² = a + bω` and their basis `1, ω`.
* `Matrix`: matrix rings with the basis of matrix units.
* `MonoidAlgebra`: group rings with the basis of group elements.
* `ClebschGordanRing`: the polynomial ring `ℤ[X]` with the basis of the polynomials
  `Polynomial.Chebyshev.S ℤ n`, and the Clebsch–Gordan rule for their products.
-/

section BasisExt

/-!
## Checking multiplicative identities on a basis

For a ring `A` with a `ℤ`-basis `b`, an additive map that reverses (or preserves) the products
of basis elements reverses (or preserves) all products.
-/

open Module

namespace Module.Basis

variable {ι A : Type*} [Ring A]

/-- A linear map that reverses the products of basis elements reverses all products. -/
theorem map_mul_rev_of_basis (b : Basis ι ℤ A) (f : A →ₗ[ℤ] A)
    (h : ∀ i j, f (b i * b j) = f (b j) * f (b i)) (x y : A) : f (x * y) = f y * f x := by
  have key : (LinearMap.mul ℤ A).compr₂ f = ((LinearMap.mul ℤ A).flip.comp f).compl₂ f := by
    refine b.ext fun i => b.ext fun j => ?_
    simpa using h i j
  have := congrArg (fun F : A →ₗ[ℤ] A →ₗ[ℤ] A => F x y) key
  simpa using this

/-- A linear map that preserves the products of basis elements preserves all products. -/
theorem map_mul_of_basis (b : Basis ι ℤ A) (f : A →ₗ[ℤ] A)
    (h : ∀ i j, f (b i * b j) = f (b i) * f (b j)) (x y : A) : f (x * y) = f x * f y := by
  have key : (LinearMap.mul ℤ A).compr₂ f = ((LinearMap.mul ℤ A).comp f).compl₂ f := by
    refine b.ext fun i => b.ext fun j => ?_
    simpa using h i j
  have := congrArg (fun F : A →ₗ[ℤ] A →ₗ[ℤ] A => F x y) key
  simpa using this

end Module.Basis

end BasisExt

section Tables

/-!
## Rings given by structure constants

A unital associative ring structure on the free `ℤ`-module on a finite set `ι` is the same as a
family of integers `c i j k` (the coefficient of the `k`-th basis vector in the product of the
`i`-th and the `j`-th) and a vector `u` (the coordinates of the identity) subject to the
associativity and unit equations.  `StructureConstants ι` packages such a family, and
`D.Carrier` is the resulting ring on `ι → ℤ`, with its basis `D.basis` of coordinate vectors.

The file imports Mathlib only.
-/

open Finset

/-- Structure constants of a unital associative ring on the free `ℤ`-module with basis `ι`:
`c i j k` is the coefficient of the `k`-th basis element in the product of the `i`-th and the
`j`-th, and `u i` is the coefficient of the `i`-th basis element in the identity. -/
structure StructureConstants (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The coefficient of the `k`-th basis element in the product of the `i`-th and the `j`-th. -/
  c : ι → ι → ι → ℤ
  /-- The coordinates of the identity. -/
  u : ι → ℤ
  /-- Associativity, on basis elements. -/
  assoc : ∀ i j k l, ∑ m, c i j m * c m k l = ∑ m, c j k m * c i m l
  /-- The vector `u` is a left identity. -/
  unit_mul : ∀ j k, ∑ i, u i * c i j k = if j = k then 1 else 0
  /-- The vector `u` is a right identity. -/
  mul_unit : ∀ j k, ∑ i, u i * c j i k = if j = k then 1 else 0

namespace StructureConstants

/-- Reordering of a fourfold sum: the last two indices are moved in front. -/
theorem sum_rotate_four {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ℤ) :
    ∑ m, ∑ k, ∑ i, ∑ j, F i j k m = ∑ i, ∑ j, ∑ k, ∑ m, F i j k m :=
  calc ∑ m, ∑ k, ∑ i, ∑ j, F i j k m
      = ∑ m, ∑ i, ∑ k, ∑ j, F i j k m := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ m, ∑ k, ∑ j, F i j k m := sum_comm
    _ = ∑ i, ∑ m, ∑ j, ∑ k, F i j k m :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, ∑ m, ∑ k, F i j k m := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ m, F i j k m :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

/-- Reordering of a threefold sum: the first index is moved to the end. -/
theorem sum_rotate_three {ι : Type*} [Fintype ι] (G : ι → ι → ι → ℤ) :
    ∑ m, ∑ j, ∑ k, G j k m = ∑ j, ∑ k, ∑ m, G j k m :=
  calc ∑ m, ∑ j, ∑ k, G j k m
      = ∑ j, ∑ m, ∑ k, G j k m := sum_comm
    _ = ∑ j, ∑ k, ∑ m, G j k m := sum_congr rfl fun _ _ => sum_comm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : StructureConstants ι)

/-- The underlying type of the ring with structure constants `D`: integer vectors indexed by
`ι`. -/
def Carrier (_D : StructureConstants ι) : Type _ := ι → ℤ

instance : AddCommGroup D.Carrier := inferInstanceAs (AddCommGroup (ι → ℤ))

instance : Mul D.Carrier := ⟨fun x y k => ∑ i, ∑ j, x i * y j * D.c i j k⟩

instance : One D.Carrier := ⟨D.u⟩

/-- Coordinates of a product. -/
theorem mul_apply (x y : D.Carrier) (k : ι) :
    (x * y) k = ∑ i, ∑ j, x i * y j * D.c i j k := rfl

/-- Coordinates of the identity. -/
theorem one_apply (k : ι) : (1 : D.Carrier) k = D.u k := rfl

/-- Coordinates of a sum. -/
theorem add_apply (x y : D.Carrier) (k : ι) : (x + y) k = x k + y k := rfl

/-- Coordinates of zero. -/
theorem zero_apply (k : ι) : (0 : D.Carrier) k = 0 := rfl

/-- Two elements with the same coordinates are equal. -/
theorem ext {x y : D.Carrier} (h : ∀ k, x k = y k) : x = y := funext h

/-- The multiplication defined by structure constants is associative. -/
theorem mul_assoc' (x y z : D.Carrier) : x * y * z = x * (y * z) := by
  refine D.ext fun l => ?_
  simp only [mul_apply]
  calc ∑ m, ∑ k, (∑ i, ∑ j, x i * y j * D.c i j m) * z k * D.c m k l
      = ∑ m, ∑ k, ∑ i, ∑ j, x i * y j * z k * (D.c i j m * D.c m k l) := by
        refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, ∑ k, ∑ m, x i * y j * z k * (D.c i j m * D.c m k l) :=
        sum_rotate_four fun i j k m => x i * y j * z k * (D.c i j m * D.c m k l)
    _ = ∑ i, ∑ j, ∑ k, ∑ m, x i * y j * z k * (D.c j k m * D.c i m l) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
        rw [← mul_sum, ← mul_sum, D.assoc]
    _ = ∑ i, ∑ m, ∑ j, ∑ k, x i * y j * z k * (D.c j k m * D.c i m l) :=
        sum_congr rfl fun i _ =>
          (sum_rotate_three fun j k m => x i * y j * z k * (D.c j k m * D.c i m l)).symm
    _ = ∑ i, ∑ m, x i * (∑ j, ∑ k, y j * z k * D.c j k m) * D.c i m l := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun m _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        ring

/-- The vector `u` is a left identity for the multiplication. -/
theorem one_mul' (x : D.Carrier) : 1 * x = x := by
  refine D.ext fun k => ?_
  simp only [mul_apply, one_apply]
  calc ∑ i, ∑ j, D.u i * x j * D.c i j k
      = ∑ j, x j * ∑ i, D.u i * D.c i j k := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ j, if j = k then x j else 0 := by
        refine sum_congr rfl fun j _ => ?_
        rw [D.unit_mul]
        split_ifs <;> simp
    _ = x k :=
        (sum_eq_single k (fun b _ hb => if_neg hb) (fun h => absurd (mem_univ k) h)).trans
          (if_pos rfl)

/-- The vector `u` is a right identity for the multiplication. -/
theorem mul_one' (x : D.Carrier) : x * 1 = x := by
  refine D.ext fun k => ?_
  simp only [mul_apply, one_apply]
  calc ∑ i, ∑ j, x i * D.u j * D.c i j k
      = ∑ i, x i * ∑ j, D.u j * D.c i j k := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, if i = k then x i else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [D.mul_unit]
        split_ifs <;> simp
    _ = x k :=
        (sum_eq_single k (fun b _ hb => if_neg hb) (fun h => absurd (mem_univ k) h)).trans
          (if_pos rfl)

instance : Ring D.Carrier :=
  { (inferInstance : AddCommGroup D.Carrier) with
    mul := (· * ·)
    one := 1
    left_distrib := fun x y z => D.ext fun k => by
      simp only [mul_apply, add_apply, mul_add, add_mul, sum_add_distrib]
    right_distrib := fun x y z => D.ext fun k => by
      simp only [mul_apply, add_apply, add_mul, sum_add_distrib]
    zero_mul := fun x => D.ext fun k => by
      simp only [mul_apply, zero_apply, zero_mul, sum_const_zero]
    mul_zero := fun x => D.ext fun k => by
      simp only [mul_apply, zero_apply, mul_zero, zero_mul, sum_const_zero]
    mul_assoc := D.mul_assoc'
    one_mul := D.one_mul'
    mul_one := D.mul_one' }

/-- The basis of coordinate vectors of the ring with structure constants `D`. -/
noncomputable def basis : Module.Basis ι ℤ D.Carrier :=
  Module.Basis.ofEquivFun (LinearEquiv.refl ℤ D.Carrier)

/-- The coordinates with respect to `D.basis` are the entries of the vector. -/
theorem basis_repr (x : D.Carrier) (k : ι) : D.basis.repr x k = x k := rfl

/-- The `i`-th basis vector has `i`-th coordinate `1` and all other coordinates `0`. -/
theorem basis_apply (i k : ι) : D.basis i k = if k = i then 1 else 0 := by
  have h2 : D.basis.repr (D.basis i) k = if k = i then 1 else 0 := by
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    simp only [eq_comm]
  exact h2

/-- The product of two basis vectors has the structure constants as coordinates. -/
theorem basis_mul_basis (i j k : ι) : (D.basis i * D.basis j) k = D.c i j k := by
  rw [mul_apply, sum_eq_single i, sum_eq_single j]
  · rw [basis_apply, basis_apply, if_pos rfl, if_pos rfl, _root_.one_mul, _root_.one_mul]
  · intro b _ hb
    rw [basis_apply D j b, if_neg hb, mul_zero, zero_mul]
  · intro h
    exact absurd (mem_univ j) h
  · intro b _ hb
    refine sum_eq_zero fun a _ => ?_
    rw [basis_apply D i b, if_neg hb, zero_mul, zero_mul]
  · intro h
    exact absurd (mem_univ i) h

/-- The structure constants are the coordinates of products of basis vectors. -/
theorem repr_basis_mul_basis (i j k : ι) :
    D.basis.repr (D.basis i * D.basis j) k = D.c i j k := by
  rw [basis_repr, basis_mul_basis]

/-- The coordinates of the identity are given by `u`. -/
theorem repr_one (k : ι) : D.basis.repr (1 : D.Carrier) k = D.u k := rfl

end StructureConstants

end Tables

section TableExamples

/-!
## Small rings given by structure constants

Four rings of rank two or three, each given by its table of structure constants, with the
relations between their basis elements:

* `StructureConstants.ising`: basis `1, χ, V` with `χ² = 1`, `χV = Vχ = V`, `V² = 1 + χ`;
* `StructureConstants.repS3`: basis `1, χ, V` with `χ² = 1`, `χV = Vχ = V`,
  `V² = 1 + χ + V`, the representation ring of the symmetric group on three letters;
* `StructureConstants.centerS3`: basis `1, c, t` with `c² = 2 + c`, `ct = tc = 2t`,
  `t² = 3 + 3c`, the centre of the group ring of the symmetric group on three letters with
  its basis of class sums (`c` the sum of the two `3`-cycles, `t` of the three
  transpositions);
* `StructureConstants.twisted`: the ring `ℤ × ℤ` with the basis `e = (1, 0)`, `f = (2, 1)`,
  so that `e² = e`, `ef = fe = 2e`, `f² = 2e + f` and `1 = f - e`.

The file imports Mathlib only.
-/

namespace StructureConstants

/-- The Ising ring: basis `1, χ, V` with `χ² = 1`, `χV = Vχ = V`, `V² = 1 + χ`. -/
def ising : StructureConstants (Fin 3) where
  c := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
         ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]],
         ![![0, 0, 1], ![0, 0, 1], ![1, 1, 0]]]
  u := ![1, 0, 0]
  assoc := by decide
  unit_mul := by decide
  mul_unit := by decide

/-- In the Ising ring the first basis element is the identity. -/
theorem ising_basis_zero : ising.basis 0 = 1 := by
  refine ising.ext fun k => ?_
  rw [basis_apply, one_apply]
  revert k
  decide

/-- In the Ising ring `χ * χ = 1`. -/
theorem ising_chi_mul_chi : ising.basis 1 * ising.basis 1 = 1 := by
  refine ising.ext fun k => ?_
  rw [basis_mul_basis, one_apply]
  revert k
  decide

/-- In the Ising ring `χ * V = V`. -/
theorem ising_chi_mul_V : ising.basis 1 * ising.basis 2 = ising.basis 2 := by
  refine ising.ext fun k => ?_
  rw [basis_mul_basis, basis_apply]
  revert k
  decide

/-- In the Ising ring `V * χ = V`. -/
theorem ising_V_mul_chi : ising.basis 2 * ising.basis 1 = ising.basis 2 := by
  refine ising.ext fun k => ?_
  rw [basis_mul_basis, basis_apply]
  revert k
  decide

/-- In the Ising ring `V * V = 1 + χ`. -/
theorem ising_V_mul_V : ising.basis 2 * ising.basis 2 = 1 + ising.basis 1 := by
  refine ising.ext fun k => ?_
  rw [basis_mul_basis, add_apply, one_apply, basis_apply]
  revert k
  decide

/-- The representation ring of the symmetric group on three letters: basis `1, χ, V` with
`χ² = 1`, `χV = Vχ = V`, `V² = 1 + χ + V`. -/
def repS3 : StructureConstants (Fin 3) where
  c := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
         ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]],
         ![![0, 0, 1], ![0, 0, 1], ![1, 1, 1]]]
  u := ![1, 0, 0]
  assoc := by decide
  unit_mul := by decide
  mul_unit := by decide

/-- In the representation ring of `S₃` the first basis element is the identity. -/
theorem repS3_basis_zero : repS3.basis 0 = 1 := by
  refine repS3.ext fun k => ?_
  rw [basis_apply, one_apply]
  revert k
  decide

/-- In the representation ring of `S₃`, `χ * χ = 1`. -/
theorem repS3_chi_mul_chi : repS3.basis 1 * repS3.basis 1 = 1 := by
  refine repS3.ext fun k => ?_
  rw [basis_mul_basis, one_apply]
  revert k
  decide

/-- In the representation ring of `S₃`, `χ * V = V`. -/
theorem repS3_chi_mul_V : repS3.basis 1 * repS3.basis 2 = repS3.basis 2 := by
  refine repS3.ext fun k => ?_
  rw [basis_mul_basis, basis_apply]
  revert k
  decide

/-- In the representation ring of `S₃`, `V * χ = V`. -/
theorem repS3_V_mul_chi : repS3.basis 2 * repS3.basis 1 = repS3.basis 2 := by
  refine repS3.ext fun k => ?_
  rw [basis_mul_basis, basis_apply]
  revert k
  decide

/-- In the representation ring of `S₃`, `V * V = 1 + χ + V`. -/
theorem repS3_V_mul_V : repS3.basis 2 * repS3.basis 2 = 1 + repS3.basis 1 + repS3.basis 2 := by
  refine repS3.ext fun k => ?_
  rw [basis_mul_basis, add_apply, add_apply, one_apply, basis_apply, basis_apply]
  revert k
  decide

/-- The centre of the group ring of `S₃` in its basis of class sums `1, c, t`: `c² = 2 + c`,
`ct = tc = 2t`, `t² = 3 + 3c`. -/
def centerS3 : StructureConstants (Fin 3) where
  c := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
         ![![0, 1, 0], ![2, 1, 0], ![0, 0, 2]],
         ![![0, 0, 1], ![0, 0, 2], ![3, 3, 0]]]
  u := ![1, 0, 0]
  assoc := by decide
  unit_mul := by decide
  mul_unit := by decide

/-- In the centre of the group ring of `S₃` the first basis element is the identity. -/
theorem centerS3_basis_zero : centerS3.basis 0 = 1 := by
  refine centerS3.ext fun k => ?_
  rw [basis_apply, one_apply]
  revert k
  decide

/-- The sum `c` of the two `3`-cycles satisfies `c * c = 2 + c`. -/
theorem centerS3_c_mul_c :
    centerS3.basis 1 * centerS3.basis 1 = 1 + 1 + centerS3.basis 1 := by
  refine centerS3.ext fun k => ?_
  rw [basis_mul_basis, add_apply, add_apply, one_apply, basis_apply]
  revert k
  decide

/-- The class sums `c` and `t` satisfy `c * t = 2t`. -/
theorem centerS3_c_mul_t :
    centerS3.basis 1 * centerS3.basis 2 = centerS3.basis 2 + centerS3.basis 2 := by
  refine centerS3.ext fun k => ?_
  rw [basis_mul_basis, add_apply, basis_apply]
  revert k
  decide

/-- The class sums `c` and `t` satisfy `t * c = 2t`. -/
theorem centerS3_t_mul_c :
    centerS3.basis 2 * centerS3.basis 1 = centerS3.basis 2 + centerS3.basis 2 := by
  refine centerS3.ext fun k => ?_
  rw [basis_mul_basis, add_apply, basis_apply]
  revert k
  decide

/-- The sum `t` of the three transpositions satisfies `t * t = 3 + 3c`. -/
theorem centerS3_t_mul_t :
    centerS3.basis 2 * centerS3.basis 2 =
      1 + 1 + 1 + (centerS3.basis 1 + centerS3.basis 1 + centerS3.basis 1) := by
  refine centerS3.ext fun k => ?_
  rw [basis_mul_basis, add_apply, add_apply, add_apply, add_apply, add_apply, one_apply,
    basis_apply]
  revert k
  decide

/-- The ring `ℤ × ℤ` in the basis `e = (1, 0)`, `f = (2, 1)`: `e² = e`, `ef = fe = 2e`,
`f² = 2e + f`, and the identity is `f - e`. -/
def twisted : StructureConstants (Fin 2) where
  c := ![![![1, 0], ![2, 0]],
         ![![2, 0], ![2, 1]]]
  u := ![-1, 1]
  assoc := by decide
  unit_mul := by decide
  mul_unit := by decide

/-- In the ring `ℤ × ℤ` with basis `e, f`: `e * e = e`. -/
theorem twisted_e_mul_e : twisted.basis 0 * twisted.basis 0 = twisted.basis 0 := by
  refine twisted.ext fun k => ?_
  rw [basis_mul_basis, basis_apply]
  revert k
  decide

/-- In the ring `ℤ × ℤ` with basis `e, f`: `e * f = 2e`. -/
theorem twisted_e_mul_f :
    twisted.basis 0 * twisted.basis 1 = twisted.basis 0 + twisted.basis 0 := by
  refine twisted.ext fun k => ?_
  rw [basis_mul_basis, add_apply, basis_apply]
  revert k
  decide

/-- In the ring `ℤ × ℤ` with basis `e, f`: `f * e = 2e`. -/
theorem twisted_f_mul_e :
    twisted.basis 1 * twisted.basis 0 = twisted.basis 0 + twisted.basis 0 := by
  refine twisted.ext fun k => ?_
  rw [basis_mul_basis, add_apply, basis_apply]
  revert k
  decide

/-- In the ring `ℤ × ℤ` with basis `e, f`: `f * f = 2e + f`. -/
theorem twisted_f_mul_f :
    twisted.basis 1 * twisted.basis 1 = twisted.basis 0 + twisted.basis 0 + twisted.basis 1 := by
  refine twisted.ext fun k => ?_
  rw [basis_mul_basis, add_apply, add_apply, basis_apply, basis_apply]
  revert k
  decide

/-- In the ring `ℤ × ℤ` with basis `e, f` the identity is `f - e`. -/
theorem twisted_one_add_e : 1 + twisted.basis 0 = twisted.basis 1 := by
  refine twisted.ext fun k => ?_
  rw [add_apply, one_apply, basis_apply, basis_apply]
  revert k
  decide

/-- The ring `ℤ[x] / (x³ - 2x² - 1)` in its basis `1, X = x, Y = x² - x`: `X² = X + Y`,
`XY = YX = 1 + X + Y`, `Y² = 2X + Y`. -/
def cubic : StructureConstants (Fin 3) where
  c := ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
         ![![0, 1, 0], ![0, 1, 1], ![1, 1, 1]],
         ![![0, 0, 1], ![1, 1, 1], ![0, 2, 1]]]
  u := ![1, 0, 0]
  assoc := by decide
  unit_mul := by decide
  mul_unit := by decide

/-- In the cubic ring the first basis element is the identity. -/
theorem cubic_basis_zero : cubic.basis 0 = 1 := by
  refine cubic.ext fun k => ?_
  rw [basis_apply, one_apply]
  revert k
  decide

/-- In the cubic ring `X * X = X + Y`. -/
theorem cubic_X_mul_X : cubic.basis 1 * cubic.basis 1 = cubic.basis 1 + cubic.basis 2 := by
  refine cubic.ext fun k => ?_
  rw [basis_mul_basis, add_apply, basis_apply, basis_apply]
  revert k
  decide

/-- In the cubic ring `X * Y = 1 + X + Y`. -/
theorem cubic_X_mul_Y :
    cubic.basis 1 * cubic.basis 2 = 1 + cubic.basis 1 + cubic.basis 2 := by
  refine cubic.ext fun k => ?_
  rw [basis_mul_basis, add_apply, add_apply, one_apply, basis_apply, basis_apply]
  revert k
  decide

/-- In the cubic ring `Y * X = 1 + X + Y`. -/
theorem cubic_Y_mul_X :
    cubic.basis 2 * cubic.basis 1 = 1 + cubic.basis 1 + cubic.basis 2 := by
  refine cubic.ext fun k => ?_
  rw [basis_mul_basis, add_apply, add_apply, one_apply, basis_apply, basis_apply]
  revert k
  decide

/-- In the cubic ring `Y * Y = 2X + Y`. -/
theorem cubic_Y_mul_Y :
    cubic.basis 2 * cubic.basis 2 = cubic.basis 1 + cubic.basis 1 + cubic.basis 2 := by
  refine cubic.ext fun k => ?_
  rw [basis_mul_basis, add_apply, add_apply, basis_apply, basis_apply]
  revert k
  decide

end StructureConstants

end TableExamples

section Quadratic

/-!
## The rank two rings `ℤ[ω] / (ω² = a + bω)` and their basis `1, ω`

Mathlib's `QuadraticAlgebra ℤ a b` is the ring with `ℤ`-basis `1, ω` and `ω * ω = a + b * ω`;
`QuadraticAlgebra.basis a b` is this basis, indexed by `Fin 2`.  This file computes its
structure constants, the coordinates of the identity and the sum of the coordinates at the
indices occurring in the identity.  All statements are about Mathlib's objects; the file
imports Mathlib only.
-/

open Module

namespace QuadraticAlgebra

variable (a b : ℤ)

/-- The first element of the basis is the identity. -/
theorem basis_zero_eq_one : basis a b 0 = 1 := by
  apply (basis a b).repr.injective
  ext i
  fin_cases i <;> simp [basis_repr_apply]

/-- The second element of the basis is `ω`, the element with coordinates `(0, 1)`. -/
theorem basis_one_eq_omega : basis a b 1 = ⟨0, 1⟩ := by
  apply (basis a b).repr.injective
  ext i
  fin_cases i <;> simp [basis_repr_apply]

/-- The coordinate at `1` is the second component. -/
theorem basis_repr_one (x : QuadraticAlgebra ℤ a b) : (basis a b).repr x 1 = x.im := by simp

/-- The square of `ω` is `a + b * ω`, in terms of the basis. -/
theorem basis_one_mul_basis_one :
    basis a b 1 * basis a b 1 = a • basis a b 0 + b • basis a b 1 := by
  rw [basis_one_eq_omega, basis_zero_eq_one]
  ext <;> simp

/-- The structure constants of the basis `1, ω`: the coordinates of `ω * ω` are `a, b`, and
every other product of basis elements is a basis element. -/
theorem basis_repr_mul (i j k : Fin 2) :
    (basis a b).repr (basis a b i * basis a b j) k =
      if i = 0 then (if j = k then 1 else 0)
      else if j = 0 then (if i = k then 1 else 0)
      else if k = 0 then a else b := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [basis_zero_eq_one, basis_one_eq_omega]

/-- The structure constants of the basis `1, ω` are `≥ 0` when `a` and `b` are. -/
theorem basis_repr_mul_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (i j k : Fin 2) :
    0 ≤ (basis a b).repr (basis a b i * basis a b j) k := by
  rw [basis_repr_mul]
  split_ifs <;> first | exact zero_le_one | exact le_rfl | assumption

/-- The coordinates of the identity are `1, 0`. -/
theorem basis_repr_one_apply (i : Fin 2) :
    (basis a b).repr 1 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp

/-- The coordinates of the identity are `≥ 0`. -/
theorem basis_repr_one_nonneg (i : Fin 2) : 0 ≤ (basis a b).repr 1 i := by
  rw [basis_repr_one_apply]
  split_ifs <;> simp

/-- The indices at which the identity has a non-zero coordinate: only `0`. -/
theorem setOf_basis_repr_one_ne_zero : {i | (basis a b).repr 1 i ≠ 0} = {0} := by
  ext i
  fin_cases i <;> simp

/-- The sum of the coordinates of `x` at the indices occurring in the identity is the first
component of `x`. -/
theorem constr_indicator_apply (x : QuadraticAlgebra ℤ a b) :
    (basis a b).constr ℤ (Set.indicator {i | (basis a b).repr 1 i ≠ 0} fun _ => (1 : ℤ)) x =
      x.re := by
  rw [setOf_basis_repr_one_ne_zero, Basis.constr_apply_fintype]
  simp [Fin.sum_univ_two]

/-- The linear map that fixes both basis elements is the identity. -/
theorem constr_basis_apply (x : QuadraticAlgebra ℤ a b) :
    (basis a b).constr ℤ (fun i => basis a b i) x = x := by
  have h := (basis a b).constr_self ℤ (LinearMap.id : QuadraticAlgebra ℤ a b →ₗ[ℤ] _)
  exact congrArg (fun f : QuadraticAlgebra ℤ a b →ₗ[ℤ] QuadraticAlgebra ℤ a b => f x) h

end QuadraticAlgebra

end Quadratic

section MatrixUnits

/-!
## The matrix ring `Matₙ(ℤ)` and its basis of matrix units

`Matrix.stdBasis ℤ n n` is the basis of the ring of square integer matrices consisting of the
matrix units `E i j`, indexed by pairs `(i, j)`.  This file computes its structure constants
(`E i j * E k l` is `E i l` when `j = k` and `0` otherwise), the coordinates of the identity
(`1` at the diagonal pairs), the sum of the coordinates at the diagonal pairs (the trace) and
the linear map that swaps the two indices (the transpose).  All statements are about Mathlib's
objects; the file imports Mathlib only.
-/

open Module

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The coordinate of a matrix at the pair `(i, j)` in the basis of matrix units is its entry
at `(i, j)`. -/
theorem stdBasis_repr_apply (M : Matrix n n ℤ) (p : n × n) :
    (stdBasis ℤ n n).repr M p = M p.1 p.2 := by
  simp [stdBasis]

variable [DecidableEq n]

/-- The product of two matrix units. -/
theorem stdBasis_mul_stdBasis (p q : n × n) :
    stdBasis ℤ n n p * stdBasis ℤ n n q =
      if p.2 = q.1 then stdBasis ℤ n n (p.1, q.2) else 0 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  simp only [stdBasis_eq_single]
  split_ifs with h
  · subst h
    simp
  · exact single_mul_single_of_ne _ _ _ _ h _

/-- The structure constants of the basis of matrix units are `0` or `1`. -/
theorem stdBasis_repr_mul (p q r : n × n) :
    (stdBasis ℤ n n).repr (stdBasis ℤ n n p * stdBasis ℤ n n q) r =
      if p.2 = q.1 ∧ r = (p.1, q.2) then 1 else 0 := by
  rw [stdBasis_mul_stdBasis]
  by_cases h : p.2 = q.1
  · rw [if_pos h, Basis.repr_self, Finsupp.single_apply]
    by_cases h' : r = (p.1, q.2)
    · rw [if_pos h'.symm, if_pos ⟨h, h'⟩]
    · rw [if_neg (fun e => h' e.symm), if_neg (fun e => h' e.2)]
  · rw [if_neg h, if_neg (fun e => h e.1)]
    simp

/-- The structure constants of the basis of matrix units are `≥ 0`. -/
theorem stdBasis_repr_mul_nonneg (p q r : n × n) :
    0 ≤ (stdBasis ℤ n n).repr (stdBasis ℤ n n p * stdBasis ℤ n n q) r := by
  rw [stdBasis_repr_mul]
  split_ifs <;> simp

/-- The coordinates of the identity matrix: `1` at the diagonal pairs, `0` elsewhere. -/
theorem stdBasis_repr_one (p : n × n) :
    (stdBasis ℤ n n).repr 1 p = if p.1 = p.2 then 1 else 0 := by
  rw [stdBasis_repr_apply, one_apply]

/-- The coordinates of the identity matrix are `≥ 0`. -/
theorem stdBasis_repr_one_nonneg (p : n × n) : 0 ≤ (stdBasis ℤ n n).repr 1 p := by
  rw [stdBasis_repr_one]
  split_ifs <;> simp

/-- The pairs at which the identity matrix has a non-zero coordinate are the diagonal pairs. -/
theorem setOf_stdBasis_repr_one_ne_zero :
    {p : n × n | (stdBasis ℤ n n).repr 1 p ≠ 0} = {p | p.1 = p.2} := by
  ext p
  simp only [Set.mem_ofPred_eq, stdBasis_repr_one]
  split_ifs with h <;> simp [h]

/-- The sum of the coordinates of a matrix at the pairs occurring in the identity is its
trace. -/
theorem stdBasis_constr_indicator_apply (M : Matrix n n ℤ) :
    (stdBasis ℤ n n).constr ℤ
        (Set.indicator {p : n × n | (stdBasis ℤ n n).repr 1 p ≠ 0} fun _ => (1 : ℤ)) M =
      M.trace := by
  rw [setOf_stdBasis_repr_one_ne_zero, Basis.constr_apply_fintype]
  simp only [Basis.equivFun_apply, stdBasis_repr_apply, smul_eq_mul, Fintype.sum_prod_type,
    Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.trace, diag_apply]

/-- The linear map that sends the matrix unit `E i j` to `E j i` is the transpose. -/
theorem stdBasis_constr_swap_apply (M : Matrix n n ℤ) :
    (stdBasis ℤ n n).constr ℤ (fun p : n × n => stdBasis ℤ n n p.swap) M = Mᵀ := by
  have h : (stdBasis ℤ n n).constr ℤ (fun p : n × n => stdBasis ℤ n n p.swap) =
      (transposeLinearEquiv n n ℤ ℤ).toLinearMap := by
    refine (stdBasis ℤ n n).ext fun p => ?_
    rw [Basis.constr_basis]
    obtain ⟨i, j⟩ := p
    simp [stdBasis_eq_single]
  rw [h]
  rfl

/-- The trace of a product of two matrix units: `1` when the second is the transpose of the
first and `0` otherwise. -/
theorem trace_stdBasis_mul_stdBasis (p q : n × n) :
    (stdBasis ℤ n n p * stdBasis ℤ n n q).trace = if p = q.swap then 1 else 0 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  rw [stdBasis_mul_stdBasis]
  by_cases h : j = k
  · subst h
    simp only [if_true, stdBasis_eq_single, Prod.swap_prod_mk, Prod.mk.injEq, and_true]
    by_cases h' : i = l
    · subst h'
      simp
    · rw [if_neg h']
      exact trace_single_eq_of_ne _ _ _ h'
  · simp [h]

end Matrix

end MatrixUnits

section GroupRing

/-!
## The group ring `ℤG` and its basis of group elements

`MonoidAlgebra.basis G ℤ` is the basis of the group ring `ℤG` consisting of the group
elements.  This file computes its structure constants (the product of the basis elements of
`g` and `h` is that of `g * h`), the coordinates of the identity, the sum of the coordinates
at the indices occurring in the identity (the coefficient of `1`), and shows that the additive
map induced by inversion reverses products.  All statements are about Mathlib's objects; the
file imports Mathlib only.
-/

open Module

namespace MonoidAlgebra

variable {G : Type*}

section Monoid

variable [Monoid G]

/-- The product of two basis elements of the monoid ring is the basis element of the
product. -/
theorem basis_mul_basis (g h : G) :
    basis G ℤ g * basis G ℤ h = basis G ℤ (g * h) := by
  simp [basis_apply, single_mul_single]

/-- The basis element of the identity of the monoid is the identity of the monoid ring. -/
theorem basis_one : basis G ℤ 1 = 1 := rfl

omit [Monoid G] in
/-- The coordinate of an element at `g` is its coefficient at `g`. -/
theorem basis_repr_apply (x : MonoidAlgebra ℤ G) (g : G) : (basis G ℤ).repr x g = x.coeff g :=
  rfl

/-- The structure constants of the basis of monoid elements are `0` or `1`. -/
theorem basis_repr_mul [DecidableEq G] (g h k : G) :
    (basis G ℤ).repr (basis G ℤ g * basis G ℤ h) k = if g * h = k then 1 else 0 := by
  rw [basis_mul_basis, Basis.repr_self, Finsupp.single_apply]

/-- The structure constants of the basis of monoid elements are `≥ 0`. -/
theorem basis_repr_mul_nonneg (g h k : G) :
    0 ≤ (basis G ℤ).repr (basis G ℤ g * basis G ℤ h) k := by
  classical
  rw [basis_repr_mul]
  split_ifs <;> simp

/-- The coordinates of the identity: `1` at the identity of the monoid, `0` elsewhere. -/
theorem basis_repr_one [DecidableEq G] (g : G) :
    (basis G ℤ).repr 1 g = if g = 1 then 1 else 0 := by
  rw [← basis_one, Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

/-- The coordinates of the identity are `≥ 0`. -/
theorem basis_repr_one_nonneg (g : G) : 0 ≤ (basis G ℤ).repr 1 g := by
  classical
  rw [basis_repr_one]
  split_ifs <;> simp

/-- The only index at which the identity has a non-zero coordinate is the identity of the
monoid. -/
theorem setOf_basis_repr_one_ne_zero : {g : G | (basis G ℤ).repr 1 g ≠ 0} = {1} := by
  classical
  ext g
  simp only [Set.mem_ofPred_eq, basis_repr_one, Set.mem_singleton_iff]
  split_ifs with h <;> simp [h]

/-- The sum of the coordinates of `x` at the indices occurring in the identity is the
coefficient of `x` at the identity of the monoid. -/
theorem basis_constr_indicator_apply (x : MonoidAlgebra ℤ G) :
    (basis G ℤ).constr ℤ
        (Set.indicator {g : G | (basis G ℤ).repr 1 g ≠ 0} fun _ => (1 : ℤ)) x = x.coeff 1 := by
  classical
  have h : (basis G ℤ).constr ℤ
      (Set.indicator {g : G | (basis G ℤ).repr 1 g ≠ 0} fun _ => (1 : ℤ)) =
      (Finsupp.lapply 1).comp (basis G ℤ).repr.toLinearMap := by
    refine (basis G ℤ).ext fun g => ?_
    rw [Basis.constr_basis, setOf_basis_repr_one_ne_zero, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
    simp [Set.indicator_apply]
  rw [h]
  rfl

end Monoid

section Group

variable [Group G]

/-- The additive map of the group ring induced by inversion of group elements reverses
products. -/
theorem basis_constr_inv_mul (x y : MonoidAlgebra ℤ G) :
    (basis G ℤ).constr ℤ (fun g => basis G ℤ g⁻¹) (x * y) =
      (basis G ℤ).constr ℤ (fun g => basis G ℤ g⁻¹) y *
        (basis G ℤ).constr ℤ (fun g => basis G ℤ g⁻¹) x := by
  refine (basis G ℤ).map_mul_rev_of_basis _ (fun g h => ?_) x y
  rw [basis_mul_basis, Basis.constr_basis, Basis.constr_basis, Basis.constr_basis,
    basis_mul_basis, mul_inv_rev]

/-- The coefficient at the identity of a product of two basis elements: `1` when the first is
the inverse of the second and `0` otherwise. -/
theorem coeff_basis_mul_basis_one [DecidableEq G] (g h : G) :
    (basis G ℤ g * basis G ℤ h).coeff 1 = if g = h⁻¹ then 1 else 0 := by
  rw [← basis_repr_apply, basis_repr_mul]
  simp only [mul_eq_one_iff_eq_inv]

end Group

end MonoidAlgebra

end GroupRing

section PolynomialRing

/-!
## The polynomial ring `ℤ[X]` and the Clebsch–Gordan rule

The polynomials `S n = Polynomial.Chebyshev.S ℤ n`, with `S 0 = 1`, `S 1 = X` and
`S (n + 2) = X * S (n + 1) - S n`, form a basis of `ℤ[X]`, and
`S i * S j = ∑ l ≤ min i j, S (i + j - 2 l)`: these are the characters of the irreducible
representations of `SU(2)` as polynomials in the character of the two-dimensional one.  The
file imports Mathlib only.
-/

open Module Polynomial

namespace ClebschGordanRing

open Polynomial.Chebyshev

/-- The polynomial `S n` is monic of degree `n`. -/
theorem monic_S_natDegree (n : ℕ) :
    ((S ℤ n).Monic ∧ (S ℤ n).natDegree = n) ∧
      ((S ℤ (n + 1 : ℕ)).Monic ∧ (S ℤ (n + 1 : ℕ)).natDegree = n + 1) := by
  induction n with
  | zero => simp [S_zero, S_one, monic_one, monic_X]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h : S ℤ ((n + 1 + 1 : ℕ) : ℤ) = X * S ℤ ((n + 1 : ℕ) : ℤ) - S ℤ (n : ℤ) := by
      have := S_add_two ℤ (n : ℤ)
      push_cast at this ⊢
      rw [← this]; ring_nf
    have hm : (X * S ℤ ((n + 1 : ℕ) : ℤ)).Monic := monic_X.mul ih.2.1
    have hd : (X * S ℤ ((n + 1 : ℕ) : ℤ)).natDegree = n + 1 + 1 := by
      rw [monic_X.natDegree_mul ih.2.1, natDegree_X, ih.2.2]; ring
    have hlt : (S ℤ (n : ℤ)).degree < (X * S ℤ ((n + 1 : ℕ) : ℤ)).degree := by
      apply degree_lt_degree
      rw [hd, ih.1.2]; omega
    rw [h]
    refine ⟨hm.sub_of_left hlt, ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, ih.1.2]; omega), hd]

theorem monic_S (n : ℕ) : (S ℤ n).Monic := (monic_S_natDegree n).1.1

theorem natDegree_S (n : ℕ) : (S ℤ n).natDegree = n := (monic_S_natDegree n).1.2

/-- The polynomials `S 0, S 1, …` as a sequence of polynomials of degrees `0, 1, …`. -/
noncomputable def sequence : Polynomial.Sequence ℤ where
  elems' n := S ℤ n
  degree_eq' n := by
    rw [degree_eq_natDegree (monic_S n).ne_zero, natDegree_S]

/-- The basis `S 0, S 1, S 2, …` of the polynomial ring `ℤ[X]`. -/
noncomputable def basis : Basis ℕ ℤ ℤ[X] :=
  sequence.basis fun n => by
    change IsUnit (S ℤ n).leadingCoeff
    rw [(monic_S n).leadingCoeff]; exact isUnit_one

@[simp]
theorem basis_apply (n : ℕ) : basis n = S ℤ n :=
  Polynomial.Sequence.basis_eq_self _ _ n

/-- For a natural number `m` and an integer `n`, `S m * S n = ∑ l ≤ m, S (n + m - 2 l)`. -/
theorem S_mul_S (m : ℕ) (n : ℤ) :
    S ℤ m * S ℤ n = ∑ l ∈ Finset.range (m + 1), S ℤ (n + m - 2 * l) := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simp
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have := S_add_one ℤ n
    simp only [Nat.cast_one, S_one, Nat.cast_zero, mul_zero, sub_zero, mul_one]
    rw [this]; ring_nf
  | more m ih0 ih1 =>
    have h2 : S ℤ ((m + 2 : ℕ) : ℤ) = X * S ℤ ((m + 1 : ℕ) : ℤ) - S ℤ (m : ℤ) := by
      have := S_add_two ℤ (m : ℤ)
      push_cast at this ⊢
      rw [← this]
    have hX : ∀ j : ℤ, X * S ℤ j = S ℤ (j + 1) + S ℤ (j - 1) := fun j => by
      rw [S_add_one ℤ j]; ring
    rw [h2, sub_mul, mul_assoc, ih1, ih0, Finset.mul_sum]
    simp_rw [hX]
    have hA : ∑ l ∈ Finset.range (m + 1 + 1), S ℤ (n + ((m + 1 : ℕ) : ℤ) - 2 * (l : ℤ) + 1) =
        ∑ l ∈ Finset.range (m + 2), S ℤ (n + ((m + 2 : ℕ) : ℤ) - 2 * (l : ℤ)) :=
      Finset.sum_congr rfl fun l _ => by congr 1; push_cast; ring
    have hB : ∑ l ∈ Finset.range (m + 1 + 1), S ℤ (n + ((m + 1 : ℕ) : ℤ) - 2 * (l : ℤ) - 1) =
        ∑ l ∈ Finset.range (m + 1), S ℤ (n + (m : ℤ) - 2 * (l : ℤ)) +
          S ℤ (n + ((m + 2 : ℕ) : ℤ) - 2 * ((m + 2 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun l _ => by congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [Finset.sum_add_distrib, hA, hB, Finset.sum_range_succ _ (m + 2)]
    ring



theorem basis_zero : basis 0 = 1 := by simp

theorem basis_one : basis 1 = X := by simp

/-- The Clebsch–Gordan rule: `S i * S j = ∑ l ≤ min i j, S (i + j - 2 l)`. -/
theorem basis_mul_basis (i j : ℕ) :
    basis i * basis j = ∑ l ∈ Finset.range (min i j + 1), basis (i + j - 2 * l) := by
  wlog h : i ≤ j generalizing i j
  · rw [mul_comm, this j i (le_of_not_ge h), min_comm, Nat.add_comm j i]
  simp only [basis_apply]
  rw [min_eq_left h, S_mul_S]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : 2 * l ≤ i + j := by have := Finset.mem_range.mp hl; omega
  congr 1
  push_cast [Nat.cast_sub hl']
  ring

/-- The coordinates of a product of two basis elements: the structure constants of the
Clebsch–Gordan rule. -/
theorem repr_basis_mul_basis (i j k : ℕ) :
    basis.repr (basis i * basis j) k =
      ∑ l ∈ Finset.range (min i j + 1), if i + j - 2 * l = k then 1 else 0 := by
  rw [basis_mul_basis, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [Basis.repr_self, Finsupp.single_apply]

theorem repr_basis_mul_basis_nonneg (i j k : ℕ) : 0 ≤ basis.repr (basis i * basis j) k := by
  rw [repr_basis_mul_basis]
  exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num

theorem repr_one (k : ℕ) : basis.repr 1 k = if k = 0 then 1 else 0 := by
  rw [← basis_zero, Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

theorem setOf_repr_one_ne_zero : {k | basis.repr 1 k ≠ 0} = {0} := by
  ext k
  simp [repr_one]

/-- The linear form that takes the coordinate at the identity sends `S i * S j` to `1` when
`i = j` and to `0` otherwise. -/
theorem constr_indicator_basis_mul_basis (i j : ℕ) :
    basis.constr ℤ (({k | basis.repr 1 k ≠ 0} : Set ℕ).indicator fun _ => (1 : ℤ))
      (basis i * basis j) = if i = j then 1 else 0 := by
  rw [basis_mul_basis, map_sum]
  simp_rw [Basis.constr_basis, setOf_repr_one_ne_zero, Set.indicator_apply,
    Set.mem_singleton_iff]
  split_ifs with h
  · subst h
    rw [min_self, Finset.sum_eq_single_of_mem i (Finset.self_mem_range_succ i)]
    · exact if_pos (by omega)
    · intro l hl hne
      have := Finset.mem_range.mp hl
      exact if_neg (by omega)
  · refine Finset.sum_eq_zero fun l hl => if_neg ?_
    have := Finset.mem_range.mp hl
    omega

end ClebschGordanRing

end PolynomialRing
