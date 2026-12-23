/-
The formal series of Stirling for the three gamma functions of the framed curve.
-/
import Canon.Lemmas.TopologicalRecursion.Local.GaussianTransform
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# The series of Stirling of a Beta function

`log Γ(λ + x)` has the expansion `∑ (-1)^(n+1) B_(n+1)(x) / (n (n+1)) λ^(-n)` beyond its
elementary terms.  For `z = 1/λ` the exponential of the sum for `Γ(λ + a + 1)`, `Γ(f λ + b + 1)`
and, with sign minus, `Γ((1 + f) λ + a + b + 2)` is a formal series in `z`.  Its behaviour under
`a ↦ a + 1`, `b ↦ b + 1` and `λ ↦ λ + 1` follows from the addition formulas for Bernoulli
polynomials.

## Main results

* `TopologicalRecursion.Local.framedStirling`: the series.
* `TopologicalRecursion.Local.framedStirling_succ_left`: `a ↦ a + 1`.
* `TopologicalRecursion.Local.subst_framedStirling`: `λ ↦ λ + 1`.
* `TopologicalRecursion.Local.framedStirling_mul_rescale_neg_one`: `R(z) R(-z) = 1`.
-/

noncomputable section

open Finset PowerSeries SymmetricFunction

namespace TopologicalRecursion.Local

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The value at `x` of the Bernoulli polynomial `B_n`. -/
def bernoulliValue (x : R) (n : ℕ) : R :=
  Polynomial.aeval x (Polynomial.bernoulli n)

/-- The addition formula of the Bernoulli polynomials. -/
theorem bernoulliValue_add (x e : R) (n : ℕ) :
    bernoulliValue (x + e) n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * bernoulliValue x j * e ^ (n - j) := by
  have hd : ∀ j, Polynomial.hasseDeriv j (Polynomial.bernoulli n) =
      (n.choose j : ℚ) • Polynomial.bernoulli (n - j) := fun j => by
    ext i
    rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_smul, Polynomial.coeff_bernoulli,
      Polynomial.coeff_bernoulli, smul_eq_mul]
    by_cases h : i + j ≤ n
    · rw [if_pos h, if_pos (by omega), show n - (i + j) = n - j - i by omega]
      have hc := Nat.choose_mul (n := n) (k := i + j) (s := j) (Nat.le_add_left j i)
      rw [Nat.add_sub_cancel] at hc
      have hc' : (n.choose (i + j) : ℚ) * ((i + j).choose j : ℚ) =
          (n.choose j : ℚ) * ((n - j).choose i : ℚ) := by exact_mod_cast hc
      linear_combination (bernoulli (n - j - i) : ℚ) * hc'
    · rw [if_neg h, mul_zero]
      rcases Nat.lt_or_ge n j with hj | hj
      · rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]
      · rw [if_neg (by omega), mul_zero]
  have hdeg : ((Polynomial.bernoulli n).map (algebraMap ℚ R)).natDegree ≤ n :=
    (Polynomial.natDegree_map_le).trans <|
      Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
      rw [Polynomial.coeff_bernoulli, if_neg (by omega)]
  calc bernoulliValue (x + e) n
      = (Polynomial.taylor x ((Polynomial.bernoulli n).map (algebraMap ℚ R))).eval e := by
        rw [Polynomial.taylor_eval, Polynomial.eval_map_algebraMap, add_comm e x, bernoulliValue]
    _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : R) * bernoulliValue x (n - j) * e ^ j := by
        rw [Polynomial.eval_eq_sum_range' (n := n + 1)
          (by rw [Polynomial.natDegree_taylor]; omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmap : Polynomial.hasseDeriv j ((Polynomial.bernoulli n).map (algebraMap ℚ R)) =
            (Polynomial.hasseDeriv j (Polynomial.bernoulli n)).map (algebraMap ℚ R) := by
          ext i
          simp [Polynomial.hasseDeriv_coeff]
        rw [Polynomial.taylor_coeff, hmap, hd, Polynomial.map_smul,
          Polynomial.eval_smul, Polynomial.eval_map_algebraMap, map_natCast, smul_eq_mul,
          bernoulliValue]
    _ = _ := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega,
          Nat.choose_symm (by omega)]

/-- The step formula of the Bernoulli polynomials. -/
theorem bernoulliValue_add_one (x : R) (n : ℕ) :
    bernoulliValue (x + 1) n = bernoulliValue x n + (n : R) * x ^ (n - 1) := by
  have h := congrArg (Polynomial.aeval x) (Polynomial.bernoulli_comp_one_add_X n)
  rw [Polynomial.aeval_comp, map_add, map_add, map_one, Polynomial.aeval_X, map_nsmul, map_pow,
    Polynomial.aeval_X, add_comm 1 x, nsmul_eq_mul] at h
  exact h

/-- The power sums of the series of Stirling of `log Γ(λ + x)`. -/
def stirlingPowerSum (x : R) (k : ℕ) : R :=
  ((k + 1 : ℕ) : ℚ)⁻¹ • ((-1) ^ (k + 1) * bernoulliValue x (k + 1))

/-- The step of the power sums. -/
theorem stirlingPowerSum_add_one (x : R) (k : ℕ) :
    stirlingPowerSum (x + 1) k = stirlingPowerSum x k + (-1) ^ (k + 1) * x ^ k := by
  rw [stirlingPowerSum, stirlingPowerSum, bernoulliValue_add_one, mul_add, smul_add,
    Nat.add_sub_cancel, mul_left_comm, ← map_natCast (algebraMap ℚ R), ← Algebra.smul_def,
    smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The power sums of the framed curve: three series of Stirling, `w₁ = 1/f` and
`w₂ = 1/(1+f)`. -/
def framedPowerSum (w₁ w₂ a b : R) (k : ℕ) : R :=
  stirlingPowerSum (a + 1) k + w₁ ^ k * stirlingPowerSum (b + 1) k -
    w₂ ^ k * stirlingPowerSum (a + b + 2) k

/-- The series of Stirling of the framed curve. -/
def framedStirling (w₁ w₂ a b : R) : R⟦X⟧ :=
  completeSeries (framedPowerSum w₁ w₂ a b)

/-- A series of complete functions times that of the opposite power sums. -/
theorem completeSeries_mul_neg (p : ℕ → R) : completeSeries p * completeSeries (-p) = 1 := by
  rw [← completeSeries_add, add_neg_cancel]
  refine (eq_completeSeries (by simp) ?_).symm
  ext n
  simp [powerSumSeries]

/-- The series depends on the values of the power sums in positive degrees alone. -/
theorem completeSeries_congr {p p' : ℕ → R} (h : ∀ k, 1 ≤ k → p k = p' k) :
    completeSeries p = completeSeries p' := by
  ext n
  rw [coeff_completeSeries, coeff_completeSeries, completeOfPowerSum_congr h]

/-- The series of `1 + x z`. -/
theorem completeSeries_one_add_mul (x : R) :
    completeSeries (fun k => (-1) ^ (k + 1) * x ^ k) = 1 + C x * X := by
  have h : (fun k => (-1) ^ (k + 1) * x ^ k) = fun k => -(-x) ^ k :=
    funext fun k => by rw [neg_pow x k, pow_succ]; ring
  rw [h, completeSeries_neg_pow, map_neg, neg_mul, sub_neg_eq_add]

/-- The recursion in `a`. -/
theorem framedStirling_succ_left (w₁ w₂ a b : R) :
    framedStirling w₁ w₂ (a + 1) b * (1 + C ((a + b + 2) * w₂) * X) =
      framedStirling w₁ w₂ a b * (1 + C (a + 1) * X) := by
  rw [← completeSeries_one_add_mul, ← completeSeries_one_add_mul, framedStirling, framedStirling,
    ← completeSeries_add, ← completeSeries_add]
  refine congrArg completeSeries (funext fun k => ?_)
  rw [Pi.add_apply, Pi.add_apply, framedPowerSum, framedPowerSum, stirlingPowerSum_add_one (a + 1),
    show a + 1 + b + 2 = a + b + 2 + 1 by ring, stirlingPowerSum_add_one (a + b + 2), mul_pow]
  ring

/-- The recursion in `b`. -/
theorem framedStirling_succ_right (w₁ w₂ a b : R) :
    framedStirling w₁ w₂ a (b + 1) * (1 + C ((a + b + 2) * w₂) * X) =
      framedStirling w₁ w₂ a b * (1 + C ((b + 1) * w₁) * X) := by
  rw [← completeSeries_one_add_mul, ← completeSeries_one_add_mul, framedStirling, framedStirling,
    ← completeSeries_add, ← completeSeries_add]
  refine congrArg completeSeries (funext fun k => ?_)
  rw [Pi.add_apply, Pi.add_apply, framedPowerSum, framedPowerSum, stirlingPowerSum_add_one (b + 1),
    show a + (b + 1) + 2 = a + b + 2 + 1 by ring, stirlingPowerSum_add_one (a + b + 2), mul_pow,
    mul_pow]
  ring

/-- `z ↦ z / (1 + z)` on a series given by its power sums. -/
theorem subst_shiftVar_completeSeries (p : ℕ → R) :
    (completeSeries p).subst (shiftVar : R⟦X⟧) =
      completeSeries (fun k => ∑ j ∈ Finset.range k,
        p (j + 1) * ((-1) ^ (k - 1 - j) * (k.choose (j + 1) : R))) := by
  have h0 : ∀ F : R⟦X⟧, constantCoeff (F.subst (shiftVar : R⟦X⟧)) = constantCoeff F := fun F => by
    have h := coeff_subst_shiftVar_mul 0 F 0
    simpa [onePlusPow_zero] using h
  refine eq_completeSeries (by rw [h0, constantCoeff_completeSeries]) ?_
  rw [derivative_subst hasSubst_shiftVar, derivative_completeSeries, subst_mul hasSubst_shiftVar,
    derivative_shiftVar, mul_right_comm]
  congr 1
  ext m
  rw [coeff_subst_shiftVar_mul, powerSumSeries, powerSumSeries, coeff_mk]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_mk, show (-2 : R) - j = -(((j + 1 : ℕ) : R) + 1) by push_cast; ring,
    coeff_onePlusPow_neg_succ, show j + 1 + (m - j) = m + 1 by omega, Nat.add_sub_cancel,
    ← Nat.choose_symm (show m - j ≤ m + 1 by omega), show m + 1 - (m - j) = j + 1 by omega]

/-- One series of Stirling under `z ↦ z / (1 + z)`, at scale `e = 1 / w`. -/
theorem sum_stirlingPowerSum_shift (x : R) {w e : R} (hwe : w * e = 1) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), w ^ (j + 1) * stirlingPowerSum x (j + 1) *
        ((-1) ^ (m + 1 - 1 - j) * ((m + 1).choose (j + 1) : R)) =
      w ^ (m + 1) * stirlingPowerSum (x + e) (m + 1) -
        (-1) ^ m * (((m + 2 : ℕ) : ℚ)⁻¹ • e + x - algebraMap ℚ R (1 / 2)) := by
  have hm : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hadd := bernoulliValue_add x e (m + 2)
  rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1)] at hadd
  simp only [bernoulliValue, Polynomial.bernoulli_zero, Polynomial.bernoulli_one, zero_add,
    Polynomial.aeval_X, map_sub, Polynomial.aeval_C, map_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one, one_mul, Nat.sub_zero] at hadd
  have hterm : ∀ j ∈ Finset.range (m + 1), w ^ (j + 1) * stirlingPowerSum x (j + 1) *
        ((-1) ^ (m + 1 - 1 - j) * ((m + 1).choose (j + 1) : R)) =
      (w ^ (m + 1) * (-1) ^ m) * algebraMap ℚ R ((m + 2 : ℕ) : ℚ)⁻¹ *
        (((m + 2).choose (j + 1 + 1) : R) * bernoulliValue x (j + 1 + 1) *
          e ^ (m + 2 - (j + 1 + 1))) := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have hc : ((j + 2 : ℕ) : ℚ)⁻¹ * ((j + i + 1).choose (j + 1) : ℚ) =
        ((j + i + 2 : ℕ) : ℚ)⁻¹ * ((j + i + 2).choose (j + 2) : ℚ) := by
      have h1 : ((j + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ((j + i + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
      have h3 := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (j + i + 1) (j + 1))
      push_cast [show j + i + 1 + 1 = j + i + 2 from rfl, show j + 1 + 1 = j + 2 from rfl] at h3 ⊢
      linear_combination h3
    have hc' := congrArg (algebraMap ℚ R) hc
    rw [map_mul, map_mul, map_natCast, map_natCast] at hc'
    have hw : w ^ i * e ^ i = 1 := by rw [← mul_pow, hwe, one_pow]
    have hs : ((-1 : R) ^ j) ^ 2 = 1 := by rw [← pow_mul, Even.neg_one_pow (by simp)]
    rw [show j + i + 1 - 1 - j = i by omega, show j + i + 2 - (j + 1 + 1) = i by omega,
      stirlingPowerSum, Algebra.smul_def, show j + 1 + 1 = j + 2 from rfl,
      show (-1 : R) ^ (j + 2) = (-1) ^ j by rw [pow_add]; ring,
      show w ^ (j + i + 1) = w ^ (j + 1) * w ^ i by rw [← pow_add]; congr 1; omega,
      pow_add (-1 : R) j i]
    linear_combination w ^ (j + 1) * (-1) ^ j * (-1) ^ i * bernoulliValue x (j + 2) * hc' -
      w ^ (j + 1) * (-1) ^ j * (-1) ^ i * algebraMap ℚ R ((j + i + 2 : ℕ) : ℚ)⁻¹ *
        ((j + i + 2).choose (j + 2) : R) * bernoulliValue x (j + 2) * hw
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hone : algebraMap ℚ R ((m + 2 : ℕ) : ℚ)⁻¹ * ((m + 2 : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hm, map_one]
  have hw : w ^ (m + 1) * e ^ (m + 1) = 1 := by rw [← mul_pow, hwe, one_pow]
  have he2 : e ^ (m + 2) = e ^ (m + 1) * e := pow_succ e (m + 1)
  have hhalf : algebraMap ℚ R (1 / 2) = algebraMap ℚ R (2⁻¹) := by norm_num
  rw [stirlingPowerSum, Algebra.smul_def, Algebra.smul_def, hhalf,
    show (-1 : R) ^ (m + 1 + 1) = (-1) ^ m by rw [pow_succ, pow_succ]; ring]
  simp only [bernoulliValue, show m + 2 - 1 = m + 1 by omega] at hadd ⊢
  rw [show m + 1 + 1 = m + 2 from rfl] at hadd ⊢
  set H : R := algebraMap ℚ R (2⁻¹)
  set D : R := algebraMap ℚ R ((m + 2 : ℕ) : ℚ)⁻¹
  set M : R := ((m + 2 : ℕ) : R)
  linear_combination -(w ^ (m + 1) * (-1) ^ m * D) * hadd -
    (-1) ^ m * w ^ (m + 1) * e ^ (m + 1) * (x - H) * hone -
    (-1) ^ m * D * w ^ (m + 1) * he2 - (-1) ^ m * (x - H) * hw - (-1) ^ m * D * e * hw

/-- **The shift of `λ` by one**: `z ↦ z / (1 + z)` and the factor `(1 + z) ^ (-1/2)` take
`(a, b)` to `(a + 1, b + f)`. -/
theorem subst_framedStirling {f w₁ w₂ : R} (h₁ : w₁ * f = 1) (h₂ : w₂ * (1 + f) = 1) (a b : R) :
    (framedStirling w₁ w₂ a b).subst (shiftVar : R⟦X⟧) * onePlusPow (algebraMap ℚ R (-1 / 2)) =
      framedStirling w₁ w₂ (a + 1) (b + f) := by
  rw [framedStirling, framedStirling, subst_shiftVar_completeSeries, onePlusPow,
    ← completeSeries_add]
  refine completeSeries_congr fun k hk => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have e₀ := sum_stirlingPowerSum_shift (a + 1) (one_mul (1 : R)) m
  have e₁ := sum_stirlingPowerSum_shift (b + 1) h₁ m
  have e₂ := sum_stirlingPowerSum_shift (a + b + 2) h₂ m
  simp only [one_pow, one_mul] at e₀
  simp only [Pi.add_apply, framedPowerSum, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [e₀, e₁, e₂, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
    show b + f + 1 = b + 1 + f by ring, show a + 1 + (b + f) + 2 = a + b + 2 + (1 + f) by ring,
    show (-1 : R) ^ (m + 1 + 1) = (-1) ^ m by rw [pow_succ, pow_succ]; ring,
    show (-1 : ℚ) / 2 = -(1 / 2) by norm_num, map_neg]
  have hH : algebraMap ℚ R (1 / 2) + algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_add]; norm_num
  ring

/-- The value at `x = 0`: the Bernoulli numbers. -/
theorem stirlingPowerSum_zero (k : ℕ) :
    stirlingPowerSum (0 : R) k =
      algebraMap ℚ R ((-1) ^ (k + 1) * bernoulli (k + 1) / (k + 1)) := by
  rw [stirlingPowerSum, bernoulliValue, ← map_zero (algebraMap ℚ R),
    Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
    Polynomial.bernoulli_eval_zero, Algebra.smul_def, show (-1 : R) = algebraMap ℚ R (-1) by simp,
    ← map_pow, ← map_mul, ← map_mul]
  congr 1
  push_cast
  ring

/-- The exponential of Bernoulli numbers at `a = b = -1`. -/
theorem framedStirling_neg_one_neg_one (w₁ w₂ : R) :
    framedStirling w₁ w₂ (-1) (-1) = completeSeries fun k =>
      algebraMap ℚ R ((-1) ^ (k + 1) * bernoulli (k + 1) / (k + 1)) *
        (1 + w₁ ^ k - w₂ ^ k) := by
  refine congrArg completeSeries (funext fun k => ?_)
  rw [framedPowerSum, neg_add_cancel, show (-1 : R) + -1 + 2 = 0 by ring, stirlingPowerSum_zero]
  ring

/-- The exponential at `a = 0`, `b = -1` is the same. -/
theorem framedStirling_zero_neg_one (w₁ w₂ : R) :
    framedStirling w₁ w₂ 0 (-1) = framedStirling w₁ w₂ (-1) (-1) := by
  refine completeSeries_congr fun k hk => ?_
  rw [framedPowerSum, framedPowerSum, neg_add_cancel, zero_add,
    show (0 : R) + -1 + 2 = 1 by ring, show (-1 : R) + -1 + 2 = 0 by ring]
  have h := stirlingPowerSum_add_one (0 : R) k
  rw [zero_add, zero_pow (by omega), mul_zero, add_zero] at h
  rw [h]

/-- The scaling of the variable on the power sums. -/
theorem rescale_completeSeries (c : R) (p : ℕ → R) :
    rescale c (completeSeries p) = completeSeries fun k => c ^ k * p k := by
  ext n
  rw [coeff_rescale, coeff_completeSeries, coeff_completeSeries, completeOfPowerSum_scale]

/-- **The symplectic condition** `R(z) R(-z) = 1`. -/
theorem framedStirling_mul_rescale_neg_one (w₁ w₂ : R) :
    framedStirling w₁ w₂ (-1) (-1) * rescale (-1) (framedStirling w₁ w₂ (-1) (-1)) = 1 := by
  rw [framedStirling_neg_one_neg_one, rescale_completeSeries, ← completeSeries_add]
  refine (completeSeries_congr (p' := fun _ => 0) fun k hk => ?_).trans ?_
  · rw [Pi.add_apply]
    rcases Nat.even_or_odd k with he | ho
    · rw [bernoulli_eq_zero_of_odd he.add_one (by omega)]
      simp
    · rw [ho.neg_one_pow]
      ring
  · ext n
    rw [coeff_completeSeries, completeOfPowerSum_zero_fun, coeff_one]

end TopologicalRecursion.Local
