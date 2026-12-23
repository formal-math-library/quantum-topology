/-
The coefficients of the exponential series in the relations of the elliptic Hall algebra.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.DAHA.TypeA.StableSeries
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.Composition

/-!
# The terms `θ` under a map to a commutative algebra

A map of algebras into a commutative algebra sends the coefficient of `z ^ d` in
`exp (∑ α_r u_(r p) z ^ r)` to the complete function whose power sums are `r α_r a_r`, `a_r` the
value of `u_(r p)`.  At power sums of points the series is a product of ratios.

## Main results

* `SkeinStructure.Deformation.algHom_expCoeff`: the value of `expCoeff`.
* `SkeinStructure.Deformation.completeOfPowerSum_triangle`: the series at the power sums of
  points.
-/

noncomputable section

namespace SkeinStructure.Deformation

open PowerSeries Finset EllipticHall SymmetricFunction

variable {K : Type*} [CommRing K]

/-- The series `∑ f r X ^ r` over the positive `r`. -/
def posSeries (f : ℕ → K) : K⟦X⟧ := mk fun r => if r = 0 then 0 else f r

/-- The constant coefficient of the series vanishes. -/
theorem constantCoeff_posSeries (f : ℕ → K) : constantCoeff (posSeries f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, posSeries, coeff_mk, if_pos rfl]

/-- The powers of the series start in their own degree. -/
theorem coeff_posSeries_pow_eq_zero (f : ℕ → K) {d m : ℕ} (h : d < m) :
    coeff d (posSeries f ^ m) = 0 := by
  refine X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd ?_ m) d h
  exact X_dvd_iff.2 (constantCoeff_posSeries f)

/-- A coefficient of a power of the series is the sum over the compositions of that length. -/
theorem sum_composition_prod_eq_coeff_pow (f : ℕ → K) (m : ℕ) : ∀ d,
    ∑ c : Composition d with c.length = m, (c.blocks.map f).prod = coeff d (posSeries f ^ m) := by
  induction m with
  | zero =>
    intro d
    rw [pow_zero, coeff_one]
    split_ifs with hd
    · subst hd
      refine (sum_eq_single ⟨[], by simp, by simp⟩ (fun c _ hc => absurd ?_ hc)
        (fun h => absurd ?_ h)).trans (by simp)
      · exact Composition.ext (c.blocks_eq_nil.2 rfl)
      · simp [Composition.length]
    · refine sum_eq_zero fun c hc => absurd ?_ hd
      rw [mem_filter] at hc
      exact c.blocks_eq_nil.1 (List.length_eq_zero_iff.1 hc.2)
  | succ m ih =>
    intro d
    rw [pow_succ', coeff_mul]
    simp only [← ih, mul_sum]
    rw [sum_sigma']
    have hp : ∀ x : Σ p : ℕ × ℕ, Composition p.2, x ∈ (antidiagonal d).sigma
        (fun p => univ.filter fun c : Composition p.2 => c.length = m) →
        (coeff x.1.1 (posSeries f) : K) * (x.2.blocks.map f).prod ≠ 0 → 0 < x.1.1 := by
      intro x _ hx
      rcases Nat.eq_zero_or_pos x.1.1 with h | h
      · simp [posSeries, h] at hx
      · exact h
    symm
    rw [← sum_filter_of_ne hp]
    refine sum_bij'
      (fun x hx => ⟨x.1.1 :: x.2.blocks, ?_, ?_⟩)
      (fun c _ => ⟨(c.blocks.headI, c.blocks.tail.sum),
        ⟨c.blocks.tail, fun {i} hi => c.blocks_pos (List.mem_of_mem_tail hi), rfl⟩⟩)
      (fun x hx => ?_) (fun c hc => ?_) (fun x hx => ?_) (fun c hc => ?_) (fun x hx => ?_)
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact (mem_filter.1 hx).2
      · exact x.2.blocks_pos hi
    · simp only [mem_filter, mem_sigma, HasAntidiagonal.mem_antidiagonal] at hx
      rw [List.sum_cons, x.2.blocks_sum, hx.1.1]
    · simp only [mem_filter, mem_sigma, mem_univ, true_and] at hx ⊢
      simp [Composition.length, ← hx.1.2]
    · simp only [mem_filter, mem_univ, true_and] at hc
      obtain ⟨_ | ⟨a, l⟩, hpos, hsum⟩ := c
      · simp [Composition.length] at hc
      · simpa [Composition.length, hpos (List.mem_cons_self)] using And.intro hsum hc
    · obtain ⟨⟨a, b⟩, ⟨l, hpos, hl⟩⟩ := x
      cases hl
      rfl
    · simp only [mem_filter, mem_univ, true_and] at hc
      obtain ⟨_ | ⟨a, l⟩, hpos, hsum⟩ := c
      · simp [Composition.length] at hc
      · exact Composition.ext rfl
    · have h := (mem_filter.1 hx).2
      simp [posSeries, h.ne']

variable [Algebra ℚ K]

/-- The exponential of the series, through the truncations of the sum of powers. -/
def expPosSeries (f : ℕ → K) : K⟦X⟧ :=
  mk fun d => coeff d (∑ m ∈ range (d + 1),
    C (algebraMap ℚ K (m.factorial : ℚ)⁻¹) * posSeries f ^ m)

/-- The truncations agree with the exponential in their degrees. -/
theorem coeff_expPosSeries (f : ℕ → K) {d N : ℕ} (h : d < N) :
    coeff d (∑ m ∈ range N, C (algebraMap ℚ K (m.factorial : ℚ)⁻¹) * posSeries f ^ m) =
      coeff d (expPosSeries f) := by
  rw [expPosSeries, coeff_mk, map_sum, map_sum]
  refine (sum_subset (range_subset_range.2 h) fun m _ hm => ?_).symm
  rw [coeff_C_mul, coeff_posSeries_pow_eq_zero f (by simpa using hm), mul_zero]

/-- The exponential is the series of complete functions with the power sums `r f_r`. -/
theorem expPosSeries_eq_completeSeries (f : ℕ → K) :
    expPosSeries f = completeSeries fun i => (i : K) * f i := by
  have hsum : ∀ N, d⁄dX K
        (∑ m ∈ range (N + 1), C (algebraMap ℚ K (m.factorial : ℚ)⁻¹) * posSeries f ^ m) =
      d⁄dX K (posSeries f) *
        ∑ m ∈ range N, C (algebraMap ℚ K (m.factorial : ℚ)⁻¹) * posSeries f ^ m := fun N => by
    rw [map_sum, sum_range_succ', mul_sum]
    simp only [Derivation.leibniz, derivative_C, add_zero, smul_eq_mul, pow_zero,
      derivative_one, mul_zero]
    refine sum_congr rfl fun m _ => ?_
    rw [derivative_pow, Nat.add_sub_cancel, ← map_natCast (C (R := K)),
      ← map_natCast (algebraMap ℚ K)]
    have hm : ((m + 1).factorial : ℚ)⁻¹ * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), mul_one]
    rw [← hm, map_mul, map_mul]
    ring
  refine eq_completeSeries ?_ ?_
  · rw [← coeff_zero_eq_constantCoeff_apply, expPosSeries, coeff_mk]
    simp
  · have hP : d⁄dX K (posSeries f) = powerSumSeries fun i => (i : K) * f i := by
      ext d
      simp [posSeries, powerSumSeries, coeff_derivative, mul_comm]
    rw [← hP]
    ext d
    rw [coeff_derivative, ← coeff_expPosSeries f (Nat.lt_succ_self (d + 1)), ← coeff_derivative,
      hsum, coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [coeff_expPosSeries f (by rw [HasAntidiagonal.mem_antidiagonal] at hp; omega)]

/-- The sum over compositions is a complete function. -/
theorem sum_composition_eq_completeOfPowerSum (f : ℕ → K) (d : ℕ) :
    ∑ c : Composition d, algebraMap ℚ K (c.length.factorial : ℚ)⁻¹ * (c.blocks.map f).prod =
      completeOfPowerSum (fun i => (i : K) * f i) d := by
  rw [← coeff_completeSeries, ← expPosSeries_eq_completeSeries, expPosSeries, coeff_mk, map_sum,
    ← sum_fiberwise_of_maps_to (t := range (d + 1)) (g := fun c : Composition d => c.length)
      (fun c _ => mem_range.2 (Nat.lt_succ_of_le c.length_le))]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_C_mul, ← sum_composition_prod_eq_coeff_pow, mul_sum]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2]

variable {F A : Type*} [Field F] [CommRing A] [Algebra ℚ A] [Algebra F A]

/-- The value of the coefficient of `exp (∑ α_r u_(r p) z ^ r)` under an algebra map. -/
theorem algHom_expCoeff [CharZero F] (q t : F) (p : Index) (φ : FreeAlgebra F Index →ₐ[F] A)
    (a : ℕ → A)
    (ha : ∀ (i : ℕ) (hi : 0 < i), φ (gen (scale p i hi)) = a i) (d : ℕ) :
    φ (expCoeff q t p d) = completeOfPowerSum (fun i => (i : A) * (alpha q t i • a i)) d := by
  rw [← sum_composition_eq_completeOfPowerSum, expCoeff, map_sum]
  refine sum_congr rfl fun c _ => ?_
  have hQ : algebraMap F A (c.length.factorial : F)⁻¹ =
      algebraMap ℚ A (c.length.factorial : ℚ)⁻¹ := by
    rw [← Rat.cast_natCast, ← Rat.cast_inv]
    exact RingHom.congr_fun
      (Subsingleton.elim ((algebraMap F A).comp (Rat.castHom F)) (algebraMap ℚ A)) _
  rw [map_smul, map_list_prod, List.map_ofFn, ← c.ofFn_blocksFun, List.map_ofFn, Algebra.smul_def,
    hQ]
  congr 2
  exact congrArg List.ofFn (funext fun j => by
    simp [← ha _ (c.one_le_blocksFun j)])

/-- The series of a ratio through its power sums. -/
theorem completeSeries_ratio (s y : A) :
    completeSeries (fun k => y ^ k - (s * y) ^ k) = DAHA.TypeA.ratioSeries s y := by
  rw [show (fun k => y ^ k - (s * y) ^ k) = (fun k => y ^ k) + fun k => -(s * y) ^ k from
    funext fun k => sub_eq_add_neg _ _, completeSeries_add, completeSeries_pow,
    completeSeries_neg_pow, mul_comm]
  rfl

/-- At power sums of points the series of the commutation relation is a product of ratios. -/
theorem completeOfPowerSum_triangle (q t : F) (ht : t ≠ 0) {ι : Type*} [Fintype ι] (x : ι → A)
    (d : ℕ) :
    completeOfPowerSum
        (fun i => algebraMap F A ((1 - t⁻¹ ^ i) * (1 - (q⁻¹ * t) ^ i)) * ∑ j, x j ^ i) d =
      coeff d (∏ j, DAHA.TypeA.ratioSeries (algebraMap F A t⁻¹) (x j) *
        DAHA.TypeA.ratioSeries (algebraMap F A t) (algebraMap F A q⁻¹ * x j)) := by
  simp only [← completeSeries_ratio, ← completeSeries_add, ← completeSeries_sum,
    coeff_completeSeries]
  refine completeOfPowerSum_congr (fun i _ => ?_) d
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : algebraMap F A (t⁻¹ ^ i) * algebraMap F A ((q⁻¹ * t) ^ i) =
      algebraMap F A (q⁻¹ ^ i) := by
    rw [← map_mul, ← mul_pow, mul_comm q⁻¹, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  simp only [Pi.add_apply, map_mul, map_sub, map_one, map_pow, mul_pow] at h ⊢
  linear_combination (x j) ^ i * h

end SkeinStructure.Deformation

end
