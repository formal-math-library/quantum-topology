import Canon.NumberTheory.NumberField.Minkowski
import Mathlib.NumberTheory.Pell

open scoped NumberField ComplexConjugate
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace MinkowskiSanity

/-- `N(a + bi) = a² + b² = αᾱ ≥ 0`, `N(α) = 0 ↔ α = 0`, and `N(αα') = N(α)N(α')`.
Catalogue: nt-def-norm-of-a-complex-number. -/
theorem normSq_test (a b : ℝ) (α α' : ℂ) :
    Complex.normSq (a + b * Complex.I) = a ^ 2 + b ^ 2 ∧
      (Complex.normSq α : ℂ) = α * conj α ∧ 0 ≤ Complex.normSq α ∧
      (Complex.normSq α = 0 ↔ α = 0) ∧
      Complex.normSq (α * α') = Complex.normSq α * Complex.normSq α' :=
  ⟨Complex.normSq_add_mul_I a b, (Complex.mul_conj α).symm, Complex.normSq_nonneg α,
    Complex.normSq_eq_zero, map_mul _ α α'⟩

/-- For `K = ℚ` (`r = 1`, `s = 0`) the Minkowski embedding is `x ↦ x` into `ℝ`: the real
coordinate of `τ(x)` is `x` and there is no complex coordinate.
Catalogue: nt-con-minkowski-embedding. -/
theorem mixedEmbedding_rat (x : ℚ) :
    (∀ w : {w : InfinitePlace ℚ // IsReal w}, (mixedEmbedding ℚ x).1 w = x) ∧
      IsEmpty {w : InfinitePlace ℚ // IsComplex w} := by
  refine ⟨fun w => ?_, ⟨fun w => not_isReal_iff_isComplex.mpr w.2 ?_⟩⟩
  · rw [mixedEmbedding_apply_isReal]
    exact eq_ratCast _ x
  · rw [Subsingleton.elim w.1 Rat.infinitePlace]
    exact Rat.isReal_infinitePlace

/-- On `ℝ⁰ × ℂ` (`r = 0`, `s = 1`), `Nm(x) = x x̄ = |x|²`.
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
theorem signedNorm_r0_s1 (x : (Fin 0 → ℝ) × (Fin 1 → ℂ)) :
    signedNorm x = Complex.normSq (x.2 0) ∧ signedNorm x = ‖x.2 0‖ ^ 2 := by
  rw [signedNorm_apply, Fin.prod_univ_zero, Fin.prod_univ_one, one_mul, Complex.sq_norm]
  exact ⟨rfl, rfl⟩

/-- On `ℝ¹ × ℂ⁰`, `Nm(-1) = -1`: the norm is signed, not its absolute value.
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
theorem signedNorm_neg_one :
    signedNorm ((fun _ => -1, fun _ => 0) : (Fin 1 → ℝ) × (Fin 0 → ℂ)) = -1 := by
  simp only [signedNorm_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.prod_const, Finset.card_singleton, pow_one, Finset.univ_eq_empty, map_zero,
    Finset.card_empty, pow_zero, mul_one]

/-- Degenerate case `r = s = 0`: on the zero space `ℝ⁰ × ℂ⁰`, `Nm` is the empty product `1`
(so `signedNorm` is a `MonoidHom`, not a `MonoidWithZeroHom`).
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
theorem signedNorm_r0_s0 (x : (Fin 0 → ℝ) × (Fin 0 → ℂ)) : signedNorm x = 1 := by
  simp only [signedNorm_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- Degenerate case `r + s > 0`: on `ℝ¹ × ℂ⁰`, `Nm(0) = 0`.
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
theorem signedNorm_zero_r1_s0 : signedNorm (0 : (Fin 1 → ℝ) × (Fin 0 → ℂ)) = 0 := by
  simp only [signedNorm_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Prod.fst_zero, Pi.zero_apply, Finset.prod_const, Finset.card_singleton, pow_one,
    Finset.univ_eq_empty, Prod.snd_zero, map_zero, Finset.card_empty, pow_zero, mul_one]

/-- On `ℝ × ℂ`, `Nm(-2, 1 + i) = -2 · |1 + i|² = -4`.
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
theorem signedNorm_r1_s1 :
    signedNorm ((fun _ => -2, fun _ => 1 + Complex.I) : (Fin 1 → ℝ) × (Fin 1 → ℂ)) = -4 := by
  norm_num [Complex.normSq_apply]

open scoped Classical in
/-- On the mixed space of a number field, `|Nm(x)| = ∏ |x_i| · ∏ |z_j|²` is Mathlib's
`mixedEmbedding.norm`.
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
theorem abs_signedNorm_eq_norm {K : Type*} [Field K] [NumberField K] (x : mixedSpace K) :
    |signedNorm x| = mixedEmbedding.norm x := by
  rw [mixedEmbedding.norm_apply, prod_eq_prod_mul_prod, signedNorm_apply, abs_mul,
    Finset.abs_prod, abs_of_nonneg (Finset.prod_nonneg fun w _ => Complex.normSq_nonneg _)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [normAtPlace_apply_of_isReal w.2, mult_isReal, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [normAtPlace_apply_of_isComplex w.2, mult_isComplex, Complex.sq_norm]

/-- A field containing a square root of `-d`, `d ∈ ℚ` positive, is totally imaginary; in
particular every imaginary quadratic field `ℚ(√−d)` is.
Catalogue: nt-def-totally-imaginary-field. -/
theorem isTotallyComplex_of_sq_eq_neg {K : Type*} [Field K] (x : K) (d : ℚ) (hd : 0 < d)
    (hx : x ^ 2 = -(d : K)) : IsTotallyComplex K := by
  refine ⟨fun v => not_isReal_iff_isComplex.mp fun hv => ?_⟩
  have h := congrArg (embedding_of_isReal hv) hx
  rw [map_pow, map_neg, map_ratCast] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith [sq_nonneg (embedding_of_isReal hv x)]

/-- The unit `1 + √2` of `ℤ[√2]`, with inverse `-1 + √2`. -/
def onePlusSqrtTwo : (ℤ√2)ˣ where
  val := ⟨1, 1⟩
  inv := ⟨-1, 1⟩
  val_inv := by ext <;> norm_num
  inv_val := by ext <;> norm_num

/-- The fundamental solution `3 + 2√2 = (1 + √2)²` of `x² - 2y² = 1`. -/
def pellTwo : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)

/-- `3 + 2√2` is the fundamental solution of `x² - 2y² = 1` (no solution has `x = 2`). -/
theorem isFundamental_pellTwo : Pell.IsFundamental pellTwo := by
  refine ⟨by simp only [pellTwo, Pell.Solution₁.x_mk, Nat.one_lt_ofNat],
    by simp only [pellTwo, Pell.Solution₁.y_mk, Order.lt_two_iff, zero_le_one], fun {b} hb => ?_⟩
  have h := b.prop_x
  rw [show pellTwo.x = 3 by simp only [pellTwo, Pell.Solution₁.x_mk]]
  by_contra hlt
  have h2 : b.x = 2 := by omega
  rw [h2] at h
  generalize b.y ^ 2 = t at h
  omega

/-- The inclusion of the solutions of `x² - 2y² = 1` into the units of `ℤ[√2]`. -/
def solToUnits : Pell.Solution₁ 2 →* (ℤ√2)ˣ := Unitary.toUnits

/-- `3 + 2√2 = (1 + √2)²` in the units of `ℤ[√2]`. -/
theorem solToUnits_pellTwo : solToUnits pellTwo = onePlusSqrtTwo ^ 2 := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val]
  show (pellTwo : ℤ√2) = (⟨1, 1⟩ : ℤ√2) ^ 2
  ext
  · simp only [pellTwo, Pell.Solution₁.coe_mk, sq, Zsqrtd.re_mul, mul_one, Int.reduceAdd]
  · simp only [pellTwo, Pell.Solution₁.coe_mk, sq, Zsqrtd.im_mul, mul_one, Int.reduceAdd]

/-- A unit of `ℤ[√2]` of norm `1` is `±(1 + √2)^{2n}`, by Pell's equation. -/
theorem eq_zpow_of_norm_eq_one (y : (ℤ√2)ˣ) (hy : (y : ℤ√2).norm = 1) :
    ∃ n : ℤ, y = onePlusSqrtTwo ^ n ∨ y = -onePlusSqrtTwo ^ n := by
  obtain ⟨n, hn⟩ := isFundamental_pellTwo.eq_zpow_or_neg_zpow
    ⟨y, Zsqrtd.norm_eq_one_iff_mem_unitary.mp hy⟩
  have hy' : y = solToUnits ⟨y, Zsqrtd.norm_eq_one_iff_mem_unitary.mp hy⟩ := Units.ext rfl
  have hneg : ∀ a, solToUnits (-a) = -solToUnits a := fun _ => Units.ext rfl
  refine ⟨2 * n, ?_⟩
  rcases hn with hn | hn
  · left
    rw [hy', hn, map_zpow, solToUnits_pellTwo, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
  · right
    rw [hy', hn, hneg, map_zpow, solToUnits_pellTwo, ← zpow_natCast, ← zpow_mul,
      Nat.cast_ofNat]

/-- `1 + √2` is a fundamental unit of `ℤ[√2] = 𝓞_{ℚ(√2)}`: every unit is `±(1 + √2)ⁿ`.
Catalogue: nt-def-fundamental-unit. -/
theorem isFundamentalUnit_onePlusSqrtTwo : IsFundamentalUnit onePlusSqrtTwo := by
  intro x
  rcases Int.isUnit_iff.mp ((Zsqrtd.isUnit_iff_norm_isUnit _).mp x.isUnit) with h | h
  · exact eq_zpow_of_norm_eq_one x h
  · obtain ⟨n, hn | hn⟩ := eq_zpow_of_norm_eq_one (x * onePlusSqrtTwo) (by
      rw [Units.val_mul, Zsqrtd.norm_mul, h]
      simp only [Int.reduceNeg, onePlusSqrtTwo, Zsqrtd.norm_def, mul_one, Int.reduceSub, mul_neg,
        neg_neg])
    · exact ⟨n - 1, Or.inl (by rw [zpow_sub_one, ← hn, mul_inv_cancel_right])⟩
    · exact ⟨n - 1, Or.inr (by rw [zpow_sub_one, ← neg_mul, ← hn, mul_inv_cancel_right])⟩

/-- `3 + 2√2 = (1 + √2)²` is a unit of infinite order but not a fundamental unit: `1 + √2`
(norm `-1`) is not `±(3 + 2√2)ⁿ` (norm `1`).
Catalogue: nt-def-fundamental-unit. -/
theorem not_isFundamentalUnit_sq : ¬IsFundamentalUnit (onePlusSqrtTwo ^ 2) := by
  let f : (ℤ√2)ˣ →* ℤˣ := Units.map Zsqrtd.normMonoidHom
  have hneg : ∀ v, f (-v) = f v := fun v => Units.ext (Zsqrtd.norm_neg (v : ℤ√2))
  have hsq : ∀ n : ℤ, f ((onePlusSqrtTwo ^ 2) ^ n) = 1 := fun n => by
    rw [map_zpow, map_pow, Int.units_sq, one_zpow]
  have hu : f onePlusSqrtTwo ≠ 1 := fun h => by
    have h' : Zsqrtd.norm (⟨1, 1⟩ : ℤ√2) = 1 := congrArg Units.val h
    rw [Zsqrtd.norm_def] at h'
    norm_num at h'
  intro h
  obtain ⟨n, hn | hn⟩ := h onePlusSqrtTwo
  · exact hu (by rw [hn, hsq])
  · exact hu (by rw [hn, hneg, hsq])

/-- Degenerate case (unit rank `0`): `1` is a fundamental unit of `ℤ`, as `ℤˣ = ±1^ℤ`.
Catalogue: nt-def-fundamental-unit. -/
theorem isFundamentalUnit_one_int : IsFundamentalUnit (1 : ℤˣ) := fun x => by
  rcases Int.units_eq_one_or x with rfl | rfl
  · exact ⟨0, Or.inl (by simp only [zpow_ofNat, pow_zero])⟩
  · exact ⟨0, Or.inr (by simp only [zpow_ofNat, pow_zero])⟩

end MinkowskiSanity
