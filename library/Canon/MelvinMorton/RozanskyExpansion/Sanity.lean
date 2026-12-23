import Canon.MelvinMorton.RozanskyExpansion
import Canon.Alexander.NormalizedPolynomial.Sanity
import Canon.Burau.Alexander.Sanity
import Canon.ColoredJones.OfLink.Sanity
import Canon.RingTheory.PowerSeries.ExpExpansion.Sanity
import Canon.Knot.ConnectedSum.Witnesses.AlexanderPolynomial
import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.HomogeneousBraid.Jets
import Canon.Lemmas.HomogeneousBraid.LargeColour
import Canon.Lemmas.HomogeneousBraid.Trefoil
import Canon.Lemmas.MelvinMorton.KnotExpansion
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Tests of the large colour expansion

The unknot, whose expansion is `P_0 = 1` alone, a sequence that is not its expansion, uniqueness of
the polynomials for every knot, the leading coefficients of the conjecture of Melvin and Morton,
from which `P_0 = 1` follows, the right-handed trefoil, which has an expansion with
`P_1 = Δ² - 1`, its first three orders, which fix the variable, and values of the series in which
the power of the Alexander polynomial shows.
-/

namespace MelvinMorton.RozanskyExpansionTests

open scoped Manifold LaurentPolynomial

open LaurentPolynomial

open PowerSeries (expUnitB)

/-- The coefficient of `h ^ i` in `D(e^{c h})`. -/
theorem coeff_eval₂_expUnitB (c : ℚ) (D : ℚ[T;T⁻¹]) (i : ℕ) :
    PowerSeries.coeff i (eval₂ PowerSeries.C (expUnitB c) D) =
      D.coeff.sum fun e a => a * ((e * c) ^ i / (i.factorial : ℚ)) := by
  induction D using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, AddMonoidAlgebra.coeff_add]
    symm
    exact Finsupp.sum_add_index' (by simp) (by intros; ring)
  | C_mul_T e a =>
    rw [eval₂_C_mul_T, PowerSeries.coeff_C_mul, LaurentPolynomial.expUnit_zpow,
      LaurentPolynomial.coeff_expUnit, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]

/-- The substitution `x = e^{c h}` is the substitution `x = e^h` followed by `h ↦ c h`. -/
theorem eval₂_expUnitB_eq_rescale (c : ℚ) (D : ℚ[T;T⁻¹]) :
    eval₂ PowerSeries.C (expUnitB c) D =
      PowerSeries.rescale c (eval₂ PowerSeries.C (expUnitB 1) D) := by
  ext i
  rw [PowerSeries.coeff_rescale, coeff_eval₂_expUnitB, coeff_eval₂_expUnitB, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun e _ => ?_
  rw [mul_pow, mul_one]
  ring

/-- No non-zero Laurent polynomial vanishes at `x = e^h`. -/
theorem eq_zero_of_eval₂_expUnitB_one_eq_zero {D : ℚ[T;T⁻¹]}
    (h : eval₂ PowerSeries.C (expUnitB 1) D = 0) : D = 0 := by
  classical
  set s := D.coeff.support
  have hs : ∀ i : ℕ, ∑ e ∈ s, D.coeff e * (e : ℚ) ^ i = 0 := by
    intro i
    have h1 := congrArg (PowerSeries.coeff i) h
    rw [coeff_eval₂_expUnitB, map_zero, Finsupp.sum] at h1
    have hi : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_pos.ne'
    have h2 : (∑ e ∈ s, D.coeff e * (e : ℚ) ^ i) / (i.factorial : ℚ) = 0 := by
      rw [Finset.sum_div, ← h1]
      exact Finset.sum_congr rfl fun e _ => by rw [mul_one]; ring
    exact (div_eq_zero_iff.1 h2).resolve_right hi
  let f : Fin s.card → ℚ := fun j => ((s.equivFin.symm j : ℤ) : ℚ)
  let v : Fin s.card → ℚ := fun j => D.coeff (s.equivFin.symm j)
  have hf : Function.Injective f := fun a b hab =>
    s.equivFin.symm.injective (Subtype.ext (Int.cast_injective hab))
  have hv : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf fun i => by
    have := hs i
    rw [← Finset.sum_coe_sort] at this
    exact (s.equivFin.symm.sum_comp fun e => D.coeff e * ((e : ℤ) : ℚ) ^ (i : ℕ)).trans this
  ext e
  by_contra he
  have hes : e ∈ s := Finsupp.mem_support_iff.2 he
  have := congrFun hv (s.equivFin ⟨e, hes⟩)
  simp [v] at this
  exact he this

/-- The constant term of `Δ(e^{c h})` is `Δ(1)`. -/
theorem constantCoeff_expExpansion_eq (c : ℚ) (Δ : ℤ[T;T⁻¹]) :
    PowerSeries.constantCoeff (expExpansion c Δ) =
      ((eval₂ (RingHom.id ℤ) 1 Δ : ℤ) : ℚ) := by
  induction Δ using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a =>
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentPolynomial.coeff_expExpansion_C_mul_T, eval₂_C_mul_T]
    simp

/-- The inverse of `Δ(e^{n h})` is the inverse of `Δ(e^h)` at `n h`, for `Δ(1) = 1`. -/
theorem inv_expExpansion_eq_rescale (c : ℚ) {Δ : ℤ[T;T⁻¹]}
    (hΔ : eval₂ (RingHom.id ℤ) 1 Δ = 1) :
    (expExpansion c Δ)⁻¹ = PowerSeries.rescale c (expExpansion 1 Δ)⁻¹ := by
  have hc : expExpansion c Δ = PowerSeries.rescale c (expExpansion 1 Δ) := by
    ext i
    rw [PowerSeries.coeff_rescale, LaurentPolynomial.coeff_expExpansion,
      LaurentPolynomial.coeff_expExpansion, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun e _ => ?_
    rw [mul_one, mul_pow]
    ring
  have h0 : PowerSeries.constantCoeff (expExpansion c Δ) ≠ 0 := by
    simp [constantCoeff_expExpansion_eq, hΔ]
  have h1 : PowerSeries.constantCoeff (expExpansion 1 Δ) ≠ 0 := by
    simp [constantCoeff_expExpansion_eq, hΔ]
  rw [eq_comm, PowerSeries.eq_inv_iff_mul_eq_one h0, hc, ← map_mul,
    PowerSeries.inv_mul_cancel _ h1, map_one]

/-- The coefficient of `h ^ i` in `D(x) Δ(x)^{-m}` at `x = e^h`. -/
noncomputable def moment (Δ : ℤ[T;T⁻¹]) (D : ℚ[T;T⁻¹]) (m i : ℕ) : ℚ :=
  PowerSeries.coeff i
    (eval₂ PowerSeries.C (expUnitB 1) D * ((expExpansion 1 Δ)⁻¹) ^ m)

/-- The coefficients of the series are polynomials in the colour: `h ^ k` has the coefficient
`∑_{j ≤ k} n ^ (k - j)` times the coefficient of `h ^ (k - j)` in `P_j Δ^{-(2j+1)}` at `x = e^h`. -/
theorem coeff_largeColourSeries {Δ : ℤ[T;T⁻¹]} (hΔ : eval₂ (RingHom.id ℤ) 1 Δ = 1)
    (P : ℕ → ℚ[T;T⁻¹]) (n k : ℕ) :
    PowerSeries.coeff k (largeColourSeries Δ P n) =
      ∑ j ∈ Finset.range (k + 1), (n : ℚ) ^ (k - j) * moment Δ (P j) (2 * j + 1) (k - j) := by
  rw [largeColourSeries, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval₂_expUnitB_eq_rescale, inv_expExpansion_eq_rescale _ hΔ, ← map_pow, ← map_mul,
    PowerSeries.coeff_rescale, moment]

/-- The polynomials are determined by the series at all colours `n ≥ 1`. -/
theorem eq_of_forall_largeColourSeries_eq {Δ : ℤ[T;T⁻¹]}
    (hΔ : eval₂ (RingHom.id ℤ) 1 Δ = 1) {P P' : ℕ → ℚ[T;T⁻¹]}
    (h : ∀ n, 1 ≤ n → largeColourSeries Δ P n = largeColourSeries Δ P' n) : P = P' := by
  funext J
  induction J using Nat.strong_induction_on with
  | _ J ih =>
    have hm : ∀ i, moment Δ (P J) (2 * J + 1) i - moment Δ (P' J) (2 * J + 1) i = 0 := by
      intro i
      let p : Polynomial ℚ := ∑ j ∈ Finset.range (J + i + 1),
        Polynomial.C (moment Δ (P j) (2 * j + 1) (J + i - j) -
          moment Δ (P' j) (2 * j + 1) (J + i - j)) * Polynomial.X ^ (J + i - j)
      have hp : p = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot p
          (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℚ))
            (fun a b hab => by simpa using hab) fun n => ?_)
        have := congrArg (PowerSeries.coeff (J + i)) (h (n + 1) n.succ_pos)
        rw [coeff_largeColourSeries hΔ, coeff_largeColourSeries hΔ, ← sub_eq_zero,
          ← Finset.sum_sub_distrib] at this
        simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, p, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hi := congrArg (fun q : Polynomial ℚ => q.coeff i) hp
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hi
      rwa [Finset.sum_eq_single J (fun j hj hne => if_neg (by
          simp only [Finset.mem_range] at hj; omega)) (fun hJ => by simp at hJ),
        if_pos (by omega), show J + i - J = i by omega] at hi
    have hne : (expExpansion 1 Δ)⁻¹ ^ (2 * J + 1) ≠ 0 := by
      refine pow_ne_zero _ fun h0 => ?_
      simpa [constantCoeff_expExpansion_eq, hΔ] using congrArg PowerSeries.constantCoeff h0
    rw [← sub_eq_zero]
    refine eq_zero_of_eval₂_expUnitB_one_eq_zero ((mul_eq_zero.1 ?_).resolve_right hne)
    ext i
    rw [map_sub, sub_mul, map_sub, map_zero]
    exact hm i

/-- A knot has at most one sequence of Melvin–Morton–Rozansky polynomials. -/
theorem eq_of_isRozanskyExpansion
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {Δ : ℤ[T;T⁻¹]} {P P' : ℕ → ℚ[T;T⁻¹]} (h : IsRozanskyExpansion K Δ P)
    (h' : IsRozanskyExpansion K Δ P') : P = P' :=
  eq_of_forall_largeColourSeries_eq h.1.2.2 fun n hn => (h.2.2 n hn).symm.trans (h'.2.2 n hn)

/-- The coefficient of `h ^ k` in the series is a polynomial in the colour `n`, of degree at most
`k`, and the coefficient of `n ^ k` in it is that of `h ^ k` in `P_0(e^h) / Δ(e^h)`. -/
theorem exists_polynomial_largeColourSeries {Δ : ℤ[T;T⁻¹]} (hΔ : eval₂ (RingHom.id ℤ) 1 Δ = 1)
    (P : ℕ → ℚ[T;T⁻¹]) (k : ℕ) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ k ∧ p.coeff k = moment Δ (P 0) 1 k ∧
      ∀ n : ℕ, p.eval (n : ℚ) = PowerSeries.coeff k (largeColourSeries Δ P n) := by
  refine ⟨∑ j ∈ Finset.range (k + 1), Polynomial.C (moment Δ (P j) (2 * j + 1) (k - j)) *
    Polynomial.X ^ (k - j), Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le k j), ?_, fun n => ?_⟩
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0 (fun j hj hj0 => ?_) (by simp)]
    · simp [Polynomial.coeff_C_mul]
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by simp at hj; omega)]
  · rw [coeff_largeColourSeries hΔ, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

/-- **The conjecture of Melvin and Morton.** For a knot with such an expansion the coefficient of
`h ^ k` in the coloured Jones polynomial at `q = e^h` is a polynomial of degree at most `k` in the
colour, and the coefficients of `n ^ k` there are those of the inverse of `Δ(e^h)`. -/
theorem exists_polynomial_coeff_ofLink
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {Δ : ℤ[T;T⁻¹]} {P : ℕ → ℚ[T;T⁻¹]} (h : IsRozanskyExpansion K Δ P) (k : ℕ) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ k ∧
      p.coeff k = PowerSeries.coeff k (expExpansion 1 Δ)⁻¹ ∧
      ∀ n : ℕ, 1 ≤ n → p.eval (n : ℚ) =
        PowerSeries.coeff k (expExpansion (1 / 4 : ℚ) (ColoredJones.ofLink K n)) := by
  obtain ⟨p, h1, h2, h3⟩ := exists_polynomial_largeColourSeries h.1.2.2 P k
  exact ⟨p, h1, by simpa [moment, h.2.1] using h2, fun n hn => (h3 n).trans (by rw [h.2.2 n hn])⟩

/-- The clause `P_0 = 1` follows from the others: the coloured Jones polynomials of every knot
have the leading coefficients of the conjecture of Melvin and Morton. -/
theorem apply_zero_eq_one
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {Δ : ℤ[T;T⁻¹]} {P : ℕ → ℚ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (h : ∀ n : ℕ, 1 ≤ n →
      expExpansion (1 / 4 : ℚ) (ColoredJones.ofLink K n) = largeColourSeries Δ P n) : P 0 = 1 := by
  obtain ⟨m, w, K₀, hw, hK, hJ⟩ := ColoredJones.exists_isClosure_invert_ofLink K
  obtain ⟨b, hb, hbΔ⟩ := exists_coeff_normalized_of_isClosure w K₀ hw
  rw [← (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hK hw Δ).1 hΔ] at hbΔ
  have hf0 : PowerSeries.constantCoeff (expExpansion 1 Δ) ≠ 0 := by
    simp [constantCoeff_expExpansion_eq, hΔ.2.2]
  have hf : PowerSeries.rescale (-1 : ℚ) (expExpansion 1 Δ) = expExpansion 1 Δ := by
    rw [rescale_expExpansion, mul_one, ← expExpansion_invert_eq, hΔ.2.1]
  have hbk : PowerSeries.mk (fun k => b k k) = PowerSeries.rescale (-1 : ℚ)
      (eval₂ PowerSeries.C (expUnitB 1) (P 0) * (expExpansion 1 Δ)⁻¹) := by
    ext k
    obtain ⟨p, -, hp, hpn⟩ := exists_polynomial_largeColourSeries hΔ.2.2 P k
    have hq : ∑ j ∈ Finset.range (k + 1), Polynomial.C (b k j) * Polynomial.X ^ j =
        Polynomial.C ((-1) ^ k) * p := by
      refine Polynomial.eq_of_infinite_eval_eq _ _
        (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℚ))
          (fun a c hac => by simpa using hac) fun n => ?_)
      have h1 := congrArg (PowerSeries.coeff k) (hb (n + 1) n.succ_pos)
      rw [← hJ, expExpansion_invert_eq, ← neg_one_mul, ← rescale_expExpansion, h _ n.succ_pos,
        PowerSeries.coeff_rescale, PowerSeries.coeff_mk, ← hpn] at h1
      simp only [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact h1.symm
    have hk := congrArg (fun q : Polynomial ℚ => q.coeff k) hq
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, if_true, hp] at hk
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, hk, moment, pow_one]
  have h1 : PowerSeries.rescale (-1 : ℚ) (eval₂ PowerSeries.C (expUnitB 1) (P 0)) = 1 := by
    rwa [← hf, hbk, ← map_mul, mul_assoc, PowerSeries.inv_mul_cancel _ hf0, mul_one] at hbΔ
  rw [← sub_eq_zero]
  refine eq_zero_of_eval₂_expUnitB_one_eq_zero ?_
  have h2 := congrArg (PowerSeries.rescale (-1 : ℚ)) h1
  rw [PowerSeries.rescale_rescale] at h2
  simpa [sub_eq_zero] using h2

/-- The unknot has the expansion `P_0 = 1`, `P_j = 0` for `j ≥ 1`, with `Δ = 1`. -/
theorem isRozanskyExpansion_unknot :
    IsRozanskyExpansion Knot.unknot.toSphere 1 (fun j => if j = 0 then 1 else 0) := by
  refine ⟨(Alexander.NormalizedPolynomialSanity.isNormalizedAlexanderPolynomial_unknot_iff 1).2
    rfl, rfl, fun n hn => ?_⟩
  have h1 : ((1 : PowerSeries ℚ))⁻¹ = 1 := by simp
  ext k
  rw [ColoredJones.OfLinkSanity.ofLink_unknot n hn, map_one, largeColourSeries, PowerSeries.coeff_mk,
    Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
  simp [h1]

/-- A non-example: `1, 1, 0, …` is not the expansion of the unknot. -/
theorem not_isRozanskyExpansion_unknot :
    ¬ IsRozanskyExpansion Knot.unknot.toSphere 1 (fun j => if j ≤ 1 then 1 else 0) := by
  intro h
  have := congrFun (eq_of_isRozanskyExpansion h isRozanskyExpansion_unknot) 1
  simp at this

/-- Value. The constant term is `P_0`, at `Δ = 1`. -/
theorem coeff_zero_largeColourSeries_one :
    PowerSeries.coeff 0 (largeColourSeries 1 (fun _ => 1) 1) = 1 := by
  simp [largeColourSeries]

/-- Value. With the constant `2` for `Δ` and `P_1 = 1` alone, the coefficient of `h` is `2⁻³`. -/
theorem coeff_one_largeColourSeries_two :
    PowerSeries.coeff 1 (largeColourSeries 2 (fun j => if j = 1 then 1 else 0) 1) = 1 / 8 := by
  simp [largeColourSeries, Finset.sum_range_succ, map_ofNat]
  norm_num

/-- Value. The Alexander polynomial is read at `x = q ^ n`: with `x` for `Δ` and `P_0 = 1` alone
the series is `e^{-n h}`, with the coefficient `-n` at `h`. -/
theorem coeff_one_largeColourSeries_T (n : ℕ) :
    PowerSeries.coeff 1 (largeColourSeries (T 1) (fun j => if j = 0 then 1 else 0) n) = -n := by
  have h := PowerSeries.inv_mul_cancel (expExpansion (n : ℚ) (T 1)) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentPolynomial.coeff_expExpansion_T]
    simp)
  have h0 := congrArg (PowerSeries.coeff 0) h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, -PowerSeries.constantCoeff_inv,
    LaurentPolynomial.coeff_expExpansion_T] at h0 h1
  simp [largeColourSeries, Finset.sum_range_succ, -PowerSeries.constantCoeff_inv]
  rw [h0] at h1
  linarith

/-- Value. The polynomials `P_j` are read at `x = q ^ n`: with `P_0 = x` alone over the constant `1`
the series is `e^{n h}`, with the coefficient `n` at `h`. -/
theorem coeff_one_largeColourSeries_num (n : ℕ) :
    PowerSeries.coeff 1 (largeColourSeries 1 (fun j => if j = 0 then T 1 else 0) n) = n := by
  have h1 : ((1 : PowerSeries ℚ))⁻¹ = 1 := by simp
  rw [largeColourSeries, PowerSeries.coeff_mk, map_one, h1,
    Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp), if_pos rfl, one_pow, mul_one,
    coeff_eval₂_expUnitB, T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp

/-- Value. The polynomial `P_2` is the coefficient of `h²`, with no factorial: alone over the
constant `1` it gives `1` there. -/
theorem coeff_two_largeColourSeries_one :
    PowerSeries.coeff 2 (largeColourSeries 1 (fun j => if j = 2 then 1 else 0) 1) = 1 := by
  simp [largeColourSeries, Finset.sum_range_succ]

/-- **The right-handed trefoil** has an expansion: with `Δ = x - 1 + x⁻¹` it begins with
`1 / Δ + (Δ² - 1) / Δ³ h`. -/
theorem exists_isRozanskyExpansion_rightTrefoil :
    ∃ P : ℕ → ℚ[T;T⁻¹], IsRozanskyExpansion Knot.rightTrefoil.toSphere (T 1 - 1 + T (-1)) P ∧
      P 1 = (T 1 - 1 + T (-1)) ^ 2 - 1 := by
  set w : List (Fin (1 + 1 - 1) × Bool) := [(0, true), (0, true), (0, true)] with hw
  have hcl := ColoredJones.isClosure_mk_cube_rightTrefoil
  have hcyc := (ColoredJones.isCycleOn_of_isClosure w _ hcl).2
  have hsgn : ∀ x ∈ w, x.2 = true := by simp [hw]
  have huse : ∀ i : Fin 1, ∃ b, (i, b) ∈ w := fun i => ⟨true, by simp [hw, Subsingleton.elim i 0]⟩
  obtain ⟨ε, hnum⟩ := HomogeneousBraid.exists_hasCommonNumerators w hcyc (fun _ => true) hsgn huse
  obtain ⟨P, W, g, b, hP0, -, hW, -, hJW, -⟩ :=
    HomogeneousBraid.exists_largeColour_expansion w hcyc (fun _ => true) hsgn huse ε hnum
  have hB : Burau.alexander (Braid.BraidGroup.mk (1 + 1) (FreeGroup.mk w)) =
      T 1 - 1 + T (-1) := by
    have h : FreeGroup.mk w = FreeGroup.of 0 ^ 3 := rfl
    rw [h, map_pow, Braid.BraidGroup.mk_of, Burau.alexander_trefoil]
    ring
  have hΔ := (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure
    (Knot.Link.IsotopicB.refl _) hcl _).2 hB.symm
  rw [hB] at hW
  have hT : ∀ k : ℤ, AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T k) = T k := fun k => by
    rw [T, AddMonoidAlgebra.mapRingHom_single, map_one]
    rfl
  have hD : HomogeneousBraid.expandColour (T 1 - 1 + T (-1)) =
      expExpansion 1 (T 1 - 1 + T (-1)) := by
    have h : ∀ k : ℤ, HomogeneousBraid.expandColour (T k) = expExpansion 1 (T k) := fun k => by
      rw [HomogeneousBraid.expandColour, eval₂_T, expExpansion, eval₂_T]
    simp only [map_add, map_sub, map_one, h]
  simp only [map_add, map_sub, map_one, hT] at hW
  simp only [← map_one HomogeneousBraid.expandColour, ← map_sub, ← map_add, hD] at hW
  have hf0 : PowerSeries.constantCoeff (expExpansion 1 (T 1 - 1 + T (-1))) ≠ 0 := by
    rw [constantCoeff_expExpansion_eq, hΔ.2.2]
    simp
  have hJ : ∀ n : ℕ, 1 ≤ n → expExpansion (-1 / 4) (ColoredJones.normalized n 2 w) =
      HomogeneousBraid.evalColour n W := fun n hn => by rw [← hJW n hn, rescale_expSubst]
  refine ⟨P, ⟨hΔ, hP0, fun n hn => ?_⟩, ?_⟩
  · rw [ColoredJones.OfLinkSanity.ofLink_toSphere w hcl, expExpansion_invert_eq,
      show -(1 / 4 : ℚ) = -1 / 4 by norm_num, hJ n hn]
    ext k
    rw [coeff_largeColourSeries hΔ.2.2, HomogeneousBraid.coeff_evalColour]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [moment, ← HomogeneousBraid.expandColour, ← hW, mul_assoc, ← mul_pow,
      PowerSeries.mul_inv_cancel _ hf0, one_pow, mul_one]
  · have h0 := hW 0
    rw [hP0, map_one, mul_zero, zero_add, pow_one] at h0
    have h1 := HomogeneousBraid.coeff_one_mul_pow_of_trefoil (by
      rw [map_add, map_sub, map_one, expExpansion_T_eq_expUnit, expExpansion_T_eq_expUnit]
      norm_num) h0 hJ
    rw [hW 1] at h1
    refine sub_eq_zero.1 (eq_zero_of_eval₂_expUnitB_one_eq_zero ?_)
    rw [← HomogeneousBraid.expandColour, map_sub, h1, map_sub, map_pow, hD, map_one, sub_self]

/-- The first two orders at the right-handed trefoil, for `q` oriented with
`J_2 = q⁻¹ + q⁻³ - q⁻⁴`: `P_1` vanishes at `x = 1` with its derivative, and `P_2(1) = 1`. -/
theorem rightTrefoil_low_orders (P : ℕ → ℚ[T;T⁻¹]) (Δ : ℤ[T;T⁻¹])
    (h : IsRozanskyExpansion Knot.rightTrefoil.toSphere Δ P) :
    moment Δ (P 1) 3 0 = 0 ∧ moment Δ (P 1) 3 1 + moment Δ (P 0) 1 2 + moment Δ (P 2) 5 0 = 0 ∧
      2 * moment Δ (P 1) 3 1 + 4 * moment Δ (P 0) 1 2 + moment Δ (P 2) 5 0 = -3 := by
  obtain ⟨hΔ, -, hJ⟩ := h
  have e : ∀ n k : ℕ, 1 ≤ n →
      PowerSeries.coeff k (expExpansion (1 / 4 : ℚ) (ColoredJones.ofLink Knot.rightTrefoil.toSphere n))
        = ∑ j ∈ Finset.range (k + 1), (n : ℚ) ^ (k - j) * moment Δ (P j) (2 * j + 1) (k - j) :=
    fun n k hn => by rw [hJ n hn, coeff_largeColourSeries hΔ.2.2]
  have e11 := e 1 1 le_rfl
  have e21 := e 2 1 (by norm_num)
  have e12 := e 1 2 le_rfl
  have e22 := e 2 2 (by norm_num)
  rw [ColoredJones.OfLinkSanity.ofLink_one, map_one] at e11 e12
  rw [ColoredJones.OfLinkSanity.ofLink_rightTrefoil_two, map_sub, map_add] at e21 e22
  simp only [map_sub, map_add, LaurentPolynomial.coeff_expExpansion_T] at e21 e22
  simp [Finset.sum_range_succ, Nat.factorial] at e11 e12 e21 e22
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The third order at the right-handed trefoil: the coefficient of `h³` in
`J_2 = q⁻¹ + q⁻³ - q⁻⁴` is `6`, and it would be `-6` with `q = e^{-h}`. -/
theorem rightTrefoil_third_order (P : ℕ → ℚ[T;T⁻¹]) (Δ : ℤ[T;T⁻¹])
    (h : IsRozanskyExpansion Knot.rightTrefoil.toSphere Δ P) :
    moment Δ (P 0) 1 3 + moment Δ (P 1) 3 2 + moment Δ (P 2) 5 1 + moment Δ (P 3) 7 0 = 0 ∧
      8 * moment Δ (P 0) 1 3 + 4 * moment Δ (P 1) 3 2 + 2 * moment Δ (P 2) 5 1 +
        moment Δ (P 3) 7 0 = 6 := by
  obtain ⟨hΔ, -, hJ⟩ := h
  have e : ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff 3
          (expExpansion (1 / 4 : ℚ) (ColoredJones.ofLink Knot.rightTrefoil.toSphere n))
        = ∑ j ∈ Finset.range 4, (n : ℚ) ^ (3 - j) * moment Δ (P j) (2 * j + 1) (3 - j) :=
    fun n hn => by rw [hJ n hn, coeff_largeColourSeries hΔ.2.2]
  have e1 := e 1 le_rfl
  have e2 := e 2 (by norm_num)
  rw [ColoredJones.OfLinkSanity.ofLink_one, map_one] at e1
  rw [ColoredJones.OfLinkSanity.ofLink_rightTrefoil_two, map_sub, map_add] at e2
  simp only [map_sub, map_add, LaurentPolynomial.coeff_expExpansion_T] at e2
  simp [Finset.sum_range_succ, Nat.factorial] at e1 e2
  exact ⟨by linarith, by linarith⟩

/-- Value. With `Δ = x - 1 + x⁻¹` and `P_1 = 1` alone after `P_0 = 0`, the coefficient of `h³` is
that of `h²` in `Δ(e^{n h})⁻³`, namely `-3 n²`: the power of the Alexander polynomial is `2j + 1`. -/
theorem coeff_largeColourSeries_trefoil (n : ℕ) :
    PowerSeries.coeff 3 (largeColourSeries (T 1 - 1 + T (-1)) (fun j => if j = 1 then 1 else 0) n) =
      -3 * (n : ℚ) ^ 2 := by
  have hΔ : eval₂ (RingHom.id ℤ) 1 (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = 1 := by
    simp [eval₂_T]
  have hc : ∀ i : ℕ, PowerSeries.coeff i (expExpansion 1 (T 1 - 1 + T (-1) : ℤ[T;T⁻¹])) =
      (1 : ℚ) / i.factorial - (if i = 0 then 1 else 0) + (-1) ^ i / i.factorial := by
    intro i
    rw [map_add, map_sub, map_one, map_add, map_sub, LaurentPolynomial.coeff_expExpansion_T,
      LaurentPolynomial.coeff_expExpansion_T, PowerSeries.coeff_one]
    simp
  set f := expExpansion 1 (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) with hf
  have hf0 : PowerSeries.constantCoeff f ≠ 0 := by
    simp [hf, constantCoeff_expExpansion_eq]
  have h0 := congrArg (PowerSeries.coeff 0) (PowerSeries.inv_mul_cancel f hf0)
  have h1 := congrArg (PowerSeries.coeff 1) (PowerSeries.inv_mul_cancel f hf0)
  have h2 := congrArg (PowerSeries.coeff 2) (PowerSeries.inv_mul_cancel f hf0)
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, hc, Nat.factorial,
    -PowerSeries.constantCoeff_inv] at h0 h1 h2
  rw [coeff_largeColourSeries hΔ, Finset.sum_eq_single 1 (fun j _ hj => by simp [moment, hj])
    (by simp)]
  rw [if_pos rfl, moment, ← hf, map_one, one_mul, show 2 * 1 + 1 = 3 from rfl, pow_three,
    show 3 - 1 = 2 from rfl]
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, -PowerSeries.constantCoeff_inv]
  simp [h0] at h1 h2 ⊢
  simp [h1] at h2 ⊢
  linear_combination (3 * (n : ℚ) ^ 2) * h2

end MelvinMorton.RozanskyExpansionTests
