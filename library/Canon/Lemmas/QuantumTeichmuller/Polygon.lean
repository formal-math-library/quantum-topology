/-
Adjacency matrices of triangulated polygons, and the scalars of quantum tori that their
Chekhov–Fock algebras are tested with.
-/
import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.Skein.QuantumTorusLattice
import Canon.Lemmas.QuantumTorus.FractionField
import Mathlib.Data.Fin.VecNotation

/-!
# Chekhov–Fock data of triangulated polygons

The triangle, the square cut by a diagonal and the pentagon cut by two diagonals are the
examples on which Chekhov–Fock algebras are computed.  This file records their adjacency
matrices and which of their edges have vertices on both sides, that is, are inner edges, in a
form that does not mention the algebras.  It ends with the facts about matrices of forms and
about quantum tori that such computations use: the value of a form on basis weights, and the
fact that the scalar by which two basis vectors of a quantum torus commute is determined by the
form.

## Main results

* `FareySet.Polygon.square_adjacency`, `FareySet.Polygon.pentagon_adjacency`: the adjacency
  matrices of the square cut by the diagonal from `0` to `2` and of the pentagon cut by the two
  diagonals from the vertex `0`.
* `FareySet.Polygon.triangle_not_forall_exists_sbtw`,
  `FareySet.Polygon.square_forall_exists_sbtw_iff`,
  `FareySet.Polygon.pentagon_forall_exists_sbtw_iff`: the edges with vertices on both sides.
* `Finset.sum_sum_mul_single_mul_single`,
  `Finset.sum_sum_mul_extend_single_mul_extend_single`: the form with matrix `σ` on two basis
  weights, and on the extensions by zero of two basis weights on a subtype.
* `Skein.QuantumTorus.coe_zpow_eq_mul_of_e_mul_e_eq_smul`: if `e a * e b = c • (e b * e a)` in a
  quantum torus, then `q ^ ω a b = c * q ^ ω b a`.
-/

namespace FareySet

namespace Polygon

open IdealTriangulation

attribute [local instance] sbtwDecidable

/-- No edge of the triangle has a vertex on each of its two sides: whatever the index, some
lift `{a, b}` of the edge has no vertex strictly between `a` and `b`. -/
theorem triangle_not_forall_exists_sbtw (i : Fin 3) :
    ¬ ∀ a b : Fin 3, triangle.label s(a, b) = some i → ∃ c : Fin 3, sbtw a c b := by
  simp only [triangle_label]
  revert i
  decide

/-- The adjacency matrix of the square cut by the diagonal from `0` to `2`.  The diagonal `4`
has `σ 4 j = 1` for the sides `j = 1` and `j = 3`, which follow it counterclockwise around its
two ends, and `σ 4 j = -1` for the sides `j = 0` and `j = 2`, which precede it; two opposite
sides have `σ = 0`. -/
theorem square_adjacency (i j : Fin 5) :
    (square true).adjacency i j =
      (![![0, -1, 0, 0, 1],
        ![1, 0, 0, 0, -1],
        ![0, 0, 0, -1, 1],
        ![0, 0, 1, 0, -1],
        ![-1, 1, -1, 1, 0]] : Fin 5 → Fin 5 → ℤ) i j := by
  rw [adjacency, square_cornerCount, square_cornerCount]
  revert i j
  decide

/-- In the square cut by a diagonal, the edges with a vertex on each of their two sides are the
diagonal alone. -/
theorem square_forall_exists_sbtw_iff (i : Fin 5) :
    (∀ a b : Fin 4, (square true).label s(a, b) = some i → ∃ c : Fin 4, sbtw a c b) ↔ i = 4 := by
  simp only [square_label]
  revert i
  decide

/-- The adjacency matrix of the pentagon cut by the two diagonals from the vertex `0`.  In
particular `σ 5 6 = 1`: at the vertex `0` the diagonal `5` comes first counterclockwise and the
diagonal `6` second. -/
theorem pentagon_adjacency (i j : Fin 7) :
    (pentagon 0 true).adjacency i j =
      (![![0, -1, 0, 0, 0, 1, 0],
        ![1, 0, 0, 0, 0, -1, 0],
        ![0, 0, 0, 0, 0, 1, -1],
        ![0, 0, 0, 0, -1, 0, 1],
        ![0, 0, 0, 1, 0, 0, -1],
        ![-1, 1, -1, 0, 0, 0, 1],
        ![0, 0, 1, -1, 1, -1, 0]] : Fin 7 → Fin 7 → ℤ) i j := by
  rw [adjacency, cornerCount_eq_card, cornerCount_eq_card]
  revert i j
  decide

/-- In the pentagon cut by the two diagonals from the vertex `0`, the edges with a vertex on
each of their two sides are the two diagonals. -/
theorem pentagon_forall_exists_sbtw_iff (i : Fin 7) :
    (∀ a b : Fin 5, (pentagon 0 true).label s(a, b) = some i → ∃ c : Fin 5, sbtw a c b) ↔
      i = 5 ∨ i = 6 := by
  simp only [pentagon_label]
  revert i
  decide

end Polygon

end FareySet

/-! ### Forms given by a matrix, on basis weights -/

/-- The biadditive form with matrix `σ`, evaluated on the weight with the one value `m` at `i`
and the weight with the one value `n` at `j`, is `σ i j * (m * n)`. -/
theorem Finset.sum_sum_mul_single_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι → ι → ℤ) (i j : ι) (m n : ℤ) :
    ∑ x, ∑ y, σ x y * ((Pi.single i m : ι → ℤ) x * (Pi.single j n : ι → ℤ) y) =
      σ i j * (m * n) := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Pi.single_eq_of_ne hx, zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The extension by zero of a weight with one non-zero value on a subtype is the weight with
the same value at the same index. -/
theorem Function.extend_val_single {ι : Type*} [DecidableEq ι] {p : ι → Prop}
    (i : {x : ι // p x}) (m : ℤ) :
    Function.extend Subtype.val (Pi.single i m : {x : ι // p x} → ℤ) 0 =
      Pi.single (i : ι) m := by
  funext x
  by_cases hx : p x
  · rw [Subtype.val_injective.extend_apply (Pi.single i m : {x : ι // p x} → ℤ) 0 ⟨x, hx⟩]
    by_cases hxi : (⟨x, hx⟩ : {x : ι // p x}) = i
    · rw [hxi, Pi.single_eq_same, ← hxi, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hxi, Pi.single_eq_of_ne]
      exact fun h' => hxi (Subtype.ext h')
  · rw [Function.extend_apply', Pi.single_eq_of_ne]
    · rfl
    · rintro rfl
      exact hx i.2
    · rintro ⟨y, rfl⟩
      exact hx y.2

/-- The biadditive form with matrix `σ`, evaluated on the extensions by zero of two weights on
a subtype, each with one non-zero value: the result is `σ i j * (m * n)`. -/
theorem Finset.sum_sum_mul_extend_single_mul_extend_single {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ι → Prop} (σ : ι → ι → ℤ) (i j : {x : ι // p x}) (m n : ℤ) :
    ∑ x, ∑ y, σ x y *
        (Function.extend Subtype.val (Pi.single i m : {x : ι // p x} → ℤ) 0 x *
          Function.extend Subtype.val (Pi.single j n : {x : ι // p x} → ℤ) 0 y) =
      σ i j * (m * n) := by
  rw [Function.extend_val_single, Function.extend_val_single]
  exact Finset.sum_sum_mul_single_mul_single σ i j m n

namespace Skein

namespace QuantumTorus

section Scalars

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The scalar by which two basis vectors of a quantum torus commute is determined by the form:
if `e a * e b = c • (e b * e a)` then `q ^ ω a b = c * q ^ ω b a`. -/
theorem coe_zpow_eq_mul_of_e_mul_e_eq_smul {a b : Λ} {c : R}
    (h : e q ω a * e q ω b = c • (e q ω b * e q ω a)) :
    ((q ^ ω a b : Rˣ) : R) = c * ((q ^ ω b a : Rˣ) : R) := by
  rw [e_mul_e, e_mul_e, add_comm b a, smul_smul] at h
  exact smul_e_injective (a + b) h

/-- Over a non-zero ring, a basis vector of a quantum torus is a scalar multiple of another
basis vector only if the two weights are equal. -/
theorem eq_of_e_eq_smul_e [Nontrivial R] {a b : Λ} {c : R} (h : e q ω a = c • e q ω b) :
    a = b := by
  by_contra hab
  have h' := congrArg (fun x => coeff q ω x a) h
  simp only [map_smul, coeff_e, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at h'
  rw [Finsupp.single_eq_of_ne hab, mul_zero] at h'
  exact one_ne_zero h'

end Scalars

section Fractions

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The scalar by which the images of two basis vectors commute in the skew field of fractions
of a quantum torus is determined by the form: if `e a * e b = c • (e b * e a)` there, then
`q ^ ω a b = c * q ^ ω b a`. -/
theorem coe_zpow_eq_mul_of_toFractionField_mul_eq_smul {a b : Λ} {c : R}
    (h : toFractionField q ω (e q ω a) * toFractionField q ω (e q ω b) =
      c • (toFractionField q ω (e q ω b) * toFractionField q ω (e q ω a))) :
    ((q ^ ω a b : Rˣ) : R) = c * ((q ^ ω b a : Rˣ) : R) := by
  rw [← map_mul, ← map_mul, ← map_smul] at h
  exact coe_zpow_eq_mul_of_e_mul_e_eq_smul (toFractionField_injective h)

end Fractions

end QuantumTorus

end Skein
