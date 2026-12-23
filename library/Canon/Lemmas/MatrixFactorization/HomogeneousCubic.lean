import Canon.MatrixFactorization.Homogeneous
import Mathlib.Tactic

/-!
# A graded factorization of the cube of a variable

Over `ℚ[x]` with `x` of degree `2`, the multiplications by `x` and by `x²` form a graded
factorization `ℚ[x] --x--> ℚ[x]{1} --x²--> ℚ[x]` of the potential `x³`, of degree `6`, for
`n = 2`. Its two generators have the degrees `0` and `1`, and its two maps differ from each
other and from their negatives.
-/

namespace MatrixFactorization

open MvPolynomial

/-- The graded factorization `{x, x²}` of the potential `x³` over `ℚ[x]`, with `x` of degree
`2` and `n = 2`: the modules are `ℚ[x]`, with generator in degree `0`, and `ℚ[x]`, with
generator in degree `1`; the maps are the multiplications by `x` and by `x²`. -/
noncomputable def HomogeneousFactorization.cubic :
    HomogeneousFactorization ℚ Unit (fun _ => 2) 2 (X () * X () ^ 2) where
  potential_homogeneous := by
    have h := (isWeightedHomogeneous_X ℚ (fun _ : Unit => (2 : ℤ)) ()).mul
      ((isWeightedHomogeneous_X ℚ (fun _ : Unit => (2 : ℤ)) ()).pow 2)
    exact h
  M₀ := MvPolynomial Unit ℚ
  M₁ := MvPolynomial Unit ℚ
  G₀ := Unit
  G₁ := Unit
  basis₀ := Module.Basis.singleton Unit (MvPolynomial Unit ℚ)
  basis₁ := Module.Basis.singleton Unit (MvPolynomial Unit ℚ)
  deg₀ _ := 0
  deg₁ _ := 1
  d₀ := (X () : MvPolynomial Unit ℚ) • LinearMap.id
  d₁ := (X () ^ 2 : MvPolynomial Unit ℚ) • LinearMap.id
  d₀_homogeneous _ _ := by
    simp only [Module.Basis.singleton_repr, Module.Basis.singleton_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
    exact isWeightedHomogeneous_X ℚ (fun _ : Unit => (2 : ℤ)) ()
  d₁_homogeneous _ _ := by
    simp only [Module.Basis.singleton_repr, Module.Basis.singleton_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]
    exact (isWeightedHomogeneous_X ℚ (fun _ : Unit => (2 : ℤ)) ()).pow 2
  d₁_d₀ m := by
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    ring
  d₀_d₁ m := by
    simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    ring

/-- In `ℚ[x]` the variable is not its own negative. -/
theorem X_ne_neg_X : (X () : MvPolynomial Unit ℚ) ≠ -X () := by
  intro h
  have h2 : (2 : MvPolynomial Unit ℚ) * X () = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact two_ne_zero h0
  · exact X_ne_zero () h0

/-- In `ℚ[x]` the variable is not its square. -/
theorem X_ne_X_sq : (X () : MvPolynomial Unit ℚ) ≠ X () ^ 2 := by
  intro h
  have h1 := congrArg (MvPolynomial.totalDegree) h
  rw [totalDegree_X, totalDegree_X_pow] at h1
  omega

/-- In `ℚ[x]` the square of the variable is not its own negative. -/
theorem X_sq_ne_neg_X_sq : (X () ^ 2 : MvPolynomial Unit ℚ) ≠ -X () ^ 2 := by
  intro h
  have h2 : (2 : MvPolynomial Unit ℚ) * X () ^ 2 = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact two_ne_zero h0
  · exact pow_ne_zero 2 (X_ne_zero ()) h0

/-- In `ℚ[x]` the variable is not the negative of its square. -/
theorem X_ne_neg_X_sq : (X () : MvPolynomial Unit ℚ) ≠ -X () ^ 2 := by
  intro h
  have h1 := congrArg (MvPolynomial.totalDegree) h
  rw [totalDegree_X, totalDegree_neg, totalDegree_X_pow] at h1
  omega

end MatrixFactorization
