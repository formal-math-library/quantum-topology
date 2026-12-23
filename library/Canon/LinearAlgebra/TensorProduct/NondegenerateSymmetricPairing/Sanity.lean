import Canon.LinearAlgebra.TensorProduct.NondegenerateSymmetricPairing
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Tests for `TensorProduct.IsNondegenerateSymmetricPairing`

Nondegeneracy is injectivity of `r ↦ T (r ⊗ -)`, and for a symmetric pairing it holds on either
side. The multiplication of a commutative ring, the real part of the product on `ℂ` over `ℝ` and
the trace form on matrices are nondegenerate symmetric pairings. The zero pairing, a symmetric
pairing with a kernel and a nondegenerate pairing that is not symmetric are not.
-/

namespace TensorProduct.NondegenerateSymmetricPairingSanity

open scoped TensorProduct

variable {C R : Type*} [CommRing C] [Ring R] [Algebra C R]

/-- The nondegeneracy clause says that the map `r ↦ T (r ⊗ -)` from `R` to the `C`-linear forms
on `R` is injective. -/
theorem injective_curry_iff (T : R ⊗[C] R →ₗ[C] C) :
    Function.Injective (TensorProduct.curry T) ↔ ∀ r : R, r ≠ 0 → ∃ s : R, T (r ⊗ₜ[C] s) ≠ 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h r hr
    by_contra hs
    push Not at hs
    exact hr (h r (LinearMap.ext fun s => by simpa using hs s))
  · intro h r hr
    by_contra hr0
    obtain ⟨s, hs⟩ := h r hr0
    exact hs (by simpa using LinearMap.congr_fun hr s)

/-- A nondegenerate symmetric pairing has `r ↦ T (r ⊗ -)` injective. -/
theorem injective_curry {T : R ⊗[C] R →ₗ[C] C} (h : IsNondegenerateSymmetricPairing T) :
    Function.Injective (TensorProduct.curry T) :=
  (injective_curry_iff T).mpr h.2

/-- A nondegenerate symmetric pairing is nondegenerate in the second variable as well. -/
theorem exists_left_ne_zero {T : R ⊗[C] R →ₗ[C] C} (h : IsNondegenerateSymmetricPairing T)
    (s : R) (hs : s ≠ 0) : ∃ r : R, T (r ⊗ₜ[C] s) ≠ 0 := by
  obtain ⟨r, hr⟩ := h.2 s hs
  exact ⟨r, by rwa [h.1 r s]⟩

/-- Two elements with the same pairings against everything are equal. -/
theorem eq_of_forall_eq {T : R ⊗[C] R →ₗ[C] C} (h : IsNondegenerateSymmetricPairing T) {r r' : R}
    (hr : ∀ s : R, T (r ⊗ₜ[C] s) = T (r' ⊗ₜ[C] s)) : r = r' :=
  injective_curry h (LinearMap.ext fun s => by simpa using hr s)

/-- On the zero ring every pairing is nondegenerate and symmetric. -/
theorem of_subsingleton [Subsingleton R] (T : R ⊗[C] R →ₗ[C] C) :
    IsNondegenerateSymmetricPairing T :=
  ⟨fun r s => by rw [Subsingleton.elim r s], fun r hr => (hr (Subsingleton.elim r 0)).elim⟩

/-- The multiplication of a commutative ring `C`, as a pairing of `C` with itself over `C`, is
nondegenerate and symmetric. -/
theorem mul' (K : Type*) [CommRing K] : IsNondegenerateSymmetricPairing (LinearMap.mul' K K) :=
  ⟨fun r s => by simp [mul_comm], fun r hr => ⟨1, by simpa using hr⟩⟩

/-- The rational numbers with their multiplication: a nondegenerate symmetric pairing. -/
theorem mul'_rat : IsNondegenerateSymmetricPairing (LinearMap.mul' ℚ ℚ) :=
  mul' ℚ

/-- The pairing `z ⊗ w ↦ Re (z w)` of `ℂ` with itself over its central subring `ℝ`. -/
noncomputable def rePairing : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℝ :=
  Complex.reLm ∘ₗ LinearMap.mul' ℝ ℂ

/-- The value of `rePairing` on an elementary tensor. -/
theorem rePairing_tmul (z w : ℂ) : rePairing (z ⊗ₜ[ℝ] w) = (z * w).re :=
  rfl

/-- `Re (z w)` is a nondegenerate symmetric pairing on `ℂ` over `ℝ`: for `z ≠ 0` the pairing of
`z` with its conjugate is `|z|² ≠ 0`. -/
theorem rePairing_isNondegenerateSymmetricPairing : IsNondegenerateSymmetricPairing rePairing := by
  refine ⟨fun z w => by rw [rePairing_tmul, rePairing_tmul, mul_comm], fun z hz => ?_⟩
  refine ⟨(starRingEnd ℂ) z, ?_⟩
  rw [rePairing_tmul, Complex.mul_conj]
  simpa using hz

/-- The trace form `A ⊗ B ↦ tr (A B)` on the `2 × 2` matrices over `ℚ`, whose centre contains
the scalars `ℚ`. -/
def tracePairing : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mul' ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The value of `tracePairing` on an elementary tensor. -/
theorem tracePairing_tmul (A B : Matrix (Fin 2) (Fin 2) ℚ) :
    tracePairing (A ⊗ₜ[ℚ] B) = (A * B).trace :=
  rfl

/-- The trace form on `2 × 2` rational matrices is a nondegenerate symmetric pairing: if the
entry `A i j` is not zero, the pairing of `A` with the matrix unit `E j i` is `A i j`. -/
theorem tracePairing_isNondegenerateSymmetricPairing :
    IsNondegenerateSymmetricPairing tracePairing := by
  refine ⟨fun A B => by rw [tracePairing_tmul, tracePairing_tmul, Matrix.trace_mul_comm],
    fun A hA => ?_⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Matrix.ext h)
  refine ⟨Matrix.single j i 1, ?_⟩
  rw [tracePairing_tmul]
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using hij

/-- A value of the trace form: the pairing of the matrix units `E₀₁` and `E₁₀` is `1`, while
the pairing of `E₀₁` with itself is `0`. -/
theorem tracePairing_values :
    tracePairing (!![0, 1; 0, 0] ⊗ₜ[ℚ] !![0, 0; 1, 0]) = 1 ∧
      tracePairing (!![0, 1; 0, 0] ⊗ₜ[ℚ] !![0, 1; 0, 0]) = 0 := by
  constructor <;> simp [tracePairing_tmul, Matrix.trace, Fin.sum_univ_two]

/-- The zero pairing on `ℚ` is symmetric but degenerate. -/
theorem not_zero : ¬ IsNondegenerateSymmetricPairing (0 : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ) := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs⟩ := h 1 one_ne_zero
  exact hs rfl

/-- The pairing `(a, b) ⊗ (c, d) ↦ a c` on the ring `ℚ × ℚ` over `ℚ`. -/
def firstPairing : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ))

/-- `firstPairing` is symmetric but degenerate: `(0, 1)` pairs to zero with everything. -/
theorem not_firstPairing : ¬ IsNondegenerateSymmetricPairing firstPairing := by
  rintro ⟨-, h⟩
  obtain ⟨s, hs⟩ := h (0, 1) (by simp)
  exact hs (by simp [firstPairing])

/-- The pairing `(a, b) ⊗ (c, d) ↦ a c + a d + b d` on the ring `ℚ × ℚ` over `ℚ`. -/
def upperPairing : (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) +
      (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) +
      (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))

/-- The value of `upperPairing` on an elementary tensor. -/
theorem upperPairing_tmul (p q : ℚ × ℚ) :
    upperPairing (p ⊗ₜ[ℚ] q) = p.1 * q.1 + p.1 * q.2 + p.2 * q.2 := by
  simp [upperPairing]

/-- `upperPairing` is nondegenerate in the sense of the second clause, but it is not symmetric:
the pairing of `(1, 0)` with `(0, 1)` is `1` and the pairing of `(0, 1)` with `(1, 0)` is `0`.
So it is not a nondegenerate symmetric pairing. -/
theorem not_upperPairing : ¬ IsNondegenerateSymmetricPairing upperPairing := by
  rintro ⟨h, -⟩
  have := h (1, 0) (0, 1)
  rw [upperPairing_tmul, upperPairing_tmul] at this
  norm_num at this

/-- `upperPairing` does satisfy the nondegeneracy clause. -/
theorem upperPairing_nondegenerate :
    ∀ p : ℚ × ℚ, p ≠ 0 → ∃ q : ℚ × ℚ, upperPairing (p ⊗ₜ[ℚ] q) ≠ 0 := by
  intro p hp
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h1 h2)
    exact ⟨(0, 1), by rw [upperPairing_tmul]; simpa [h1] using h2⟩
  · exact ⟨(1, 0), by rw [upperPairing_tmul]; simpa using h1⟩

end TensorProduct.NondegenerateSymmetricPairingSanity
