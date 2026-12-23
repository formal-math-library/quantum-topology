import Canon.LinearAlgebra.QuadraticForm.Isometry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

open QuadraticMap

namespace QuadraticMap

/-- The orthogonal sum of diagonal forms is the diagonal form on the concatenated coefficients:
`⟨a₁, …, aₘ⟩ ⊥ ⟨b₁, …, bₙ⟩ = ⟨a₁, …, aₘ, b₁, …, bₙ⟩`. This holds over every commutative ring.
Catches a sum that drops a summand, changes the sign of one summand or mixes the two sets of
variables.
Catalogue: nt-def-equivalent-quadratic-forms. -/
theorem orthogonalSum_weightedSumSquares {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ]
    (a : ι → R) (b : κ → R) :
    (weightedSumSquares R a).orthogonalSum (weightedSumSquares R b) =
      weightedSumSquares R (Sum.elim a b) := by
  ext v
  simp [weightedSumSquares_apply, Fintype.sum_sum_type]

/-- Over `ℚ`, `X² ⊥ (-Y²) = X² - Y²` represents `0`: it takes the value `0` at the nonzero vector
`(1, 1)`. Catches the sign-flipped sum `q - q'`, which gives the anisotropic form `X² + Y²`, and a
sum that forgets `q'`.
Catalogue: nt-def-equivalent-quadratic-forms. -/
theorem orthogonalSum_one_neg_one_represents_zero :
    ((weightedSumSquares ℚ ![(1 : ℚ)]).orthogonalSum
      (weightedSumSquares ℚ ![(-1 : ℚ)])).Represents 0 :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Sum.inl 0)), by
    simp [weightedSumSquares_apply]⟩

/-- For `V = k` with `Q(x) = x²` and `y = 1`, `σ_y(x) = -x`. This holds over every
field, including characteristic `2`, where `-x = x`. Catches the reflection in the line `k·y`
(`x ↦ -σ_y(x)`, which is the identity here) and a formula that omits the factor `2` for Milne's
half-polar form, which gives `0`.
Catalogue: nt-def-reflection-in-a-quadratic-space. -/
theorem reflection_sq_one_apply {K : Type*} [Field K] (x : K) :
    (sq (R := K) (A := K)).reflection 1 (by simp) x = -x := by
  simp only [reflection_apply, polar, sq_apply, mul_one, inv_one, one_mul, smul_eq_mul]
  ring

/-- `σ_y` is an isometry: `Q(σ_y(x)) = Q(x)` for every `x`, over every field. Catches a
normalisation error in `B(x, y)/Q(y)`, such as dividing by `B(y, y)` in the wrong place or
dividing by `Q(y)²`, under which `σ_y` no longer preserves `Q`.
Catalogue: nt-def-reflection-in-a-quadratic-space. -/
theorem reflection_map_app {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (y : V) (hy : Q y ≠ 0) (x : V) :
    Q (Q.reflection y hy x) = Q x := by
  have h : (Q y)⁻¹ * Q y = 1 := inv_mul_cancel₀ hy
  rw [reflection_apply, sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add (⇑Q), QuadraticMap.map_smul,
    polar_smul_right, smul_eq_mul, smul_eq_mul]
  linear_combination ((Q y)⁻¹ * polar Q x y ^ 2) * h

/-- `σ_y` is the reflection in the hyperplane `(k·y)^⊥`: it reverses `y` and fixes every `x` with
`B(x, y) = 0`. Catches the reflection in the line `k·y` (fixing `y` and reversing the
hyperplane) and any map that moves vectors orthogonal to `y`.
Catalogue: nt-def-reflection-in-a-quadratic-space. -/
theorem reflection_apply_self_and_fixes_orthogonal {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V) (y : V) (hy : Q y ≠ 0) :
    Q.reflection y hy y = -y ∧ ∀ x, polar Q x y = 0 → Q.reflection y hy x = x := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [reflection_apply, polar_self, nsmul_eq_mul, Nat.cast_ofNat, mul_left_comm,
      inv_mul_cancel₀ hy, mul_one, two_smul]
    abel
  · rw [reflection_apply, hx, mul_zero, zero_smul, sub_zero]

end QuadraticMap
