import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Limit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ReducedColoredJonesExists
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.MortonFormula
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics.Growth

/-!
# Growth of the coloured Jones values of torus knots

Where Morton's formula holds, the reduced coloured Jones value in colour `N` at `exp (2 π i / N)`
is eventually nonzero and its modulus grows at most polynomially in `N`.

## Main results

* `Canon.TorusKnotAsymptotics.eventually_ne_zero_and_tendsto_log`
* `Canon.TorusKnotAsymptotics.eventually_ne_zero_and_tendsto_log_of_isTorusKnot`
-/

noncomputable section

open Filter Topology Finset LaurentPolynomial Canon.TorusKnotJones

namespace Canon.TorusKnotAsymptotics

open Canon.MelvinMorton (expC)

/-- The value of a Laurent polynomial in `A` at `A = exp t`. -/
def valueAt (t : ℂ) (P : ℤ[T;T⁻¹]) : ℂ := eval₂ (Int.castRingHom ℂ) (expC t) P

/-- The value of a power of `A`. -/
theorem valueAt_T (t : ℂ) (k : ℤ) : valueAt t (T k) = Complex.exp (k * t) := by
  rw [valueAt, eval₂_T, MelvinMorton.expC_zpow, MelvinMorton.val_expC]

/-- The value of a product. -/
theorem valueAt_mul (t : ℂ) (P Q : ℤ[T;T⁻¹]) :
    valueAt t (P * Q) = valueAt t P * valueAt t Q := map_mul _ P Q

/-- The value of a difference. -/
theorem valueAt_sub (t : ℂ) (P Q : ℤ[T;T⁻¹]) :
    valueAt t (P - Q) = valueAt t P - valueAt t Q := map_sub _ P Q

/-- The value of a sum. -/
theorem valueAt_sum (t : ℂ) {ι : Type*} (s : Finset ι) (P : ι → ℤ[T;T⁻¹]) :
    valueAt t (∑ i ∈ s, P i) = ∑ i ∈ s, valueAt t (P i) := map_sum _ P s

/-- The value of a Laurent polynomial is differentiable in the logarithm of the variable. -/
theorem differentiable_valueAt (P : ℤ[T;T⁻¹]) : Differentiable ℂ fun t => valueAt t P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [valueAt, map_add]
    exact hP.add hQ
  | C_mul_T n a =>
    simp only [valueAt, map_mul, eval₂_C]
    refine (differentiable_const _).mul ?_
    simp only [eval₂_T, MelvinMorton.expC_zpow, MelvinMorton.val_expC]
    fun_prop

/-- The values at opposite arguments on the imaginary axis are complex conjugates. -/
theorem valueAt_invert (x : ℝ) (P : ℤ[T;T⁻¹]) :
    valueAt (x * Complex.I) (invert P) = starRingEnd ℂ (valueAt (x * Complex.I) P) := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp only [valueAt, map_add] at hP hQ ⊢; rw [hP, hQ]
  | C_mul_T n a =>
    have h : ∀ k : ℤ, valueAt (x * Complex.I) (C a * T k) =
        (a : ℂ) * Complex.exp (k * (x * Complex.I)) := fun k => by
      rw [← valueAt_T, valueAt, map_mul, eval₂_C]; rfl
    rw [map_mul, invert_C, invert_T, h, h, map_mul, ← Complex.exp_conj]
    simp

/-- The point `i π / (2 N)`, a quarter of `2 π i / N`. -/
def rootArg (N : ℕ) : ℂ := ((Real.pi / (2 * N) : ℝ) : ℂ) * Complex.I

/-- The point is a quarter of `2 π i / N`. -/
theorem rootArg_eq (N : ℕ) : rootArg N = 2 * Real.pi * Complex.I / N / 4 := by
  rw [rootArg]
  push_cast
  ring

/-- The two differences of powers do not vanish. -/
theorem T_sub_T_ne_zero {m : ℤ} (hm : 0 < m) : (T m - T (-m) : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
  have h' := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h)
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T, WithBot.coe_inj] at h'
  omega

/-- At the root of unity the unweighted Gauss sum vanishes and the weighted one is, up to sign and
phase, `4 N p q` times the quotient of Morton's sum by `A^(2N) - A^(-2N)`. -/
theorem balanceSum_eq_zero_and_norm_gaussSum {p q : ℕ} (hp : 0 < p) (hq : 2 ≤ q) {R : ℤ[T;T⁻¹]}
    {N : ℕ} (hN : 0 < N)
    (hR : (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R = mortonSum p q N) :
    balanceSum p q N = 0 ∧
      4 * N * ((p * q : ℕ) : ℝ) * ‖valueAt (rootArg N) R‖ = ‖gaussSum p q N‖ := by
  set M := p * q with hMdef
  set t₀ := rootArg N with ht₀
  set u : ℕ → ℝ := fun i => point p q N (p + q) i
  set v : ℕ → ℝ := fun i => point p q N (p - q) i
  set K : ℂ := (M : ℂ) * (1 - (N : ℂ) ^ 2) - ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) / M with hK
  set e : ℝ → ℂ := fun x => (x : ℂ) ^ 2 / M + K
  have hsum : ∀ t, valueAt t (mortonSum p q N) =
      ∑ i ∈ range N, (Complex.exp (e (u i) * t) - Complex.exp (e (v i) * t)) := by
    intro t
    have hs : ∀ i, (weightAt N i : ℂ) = 2 * (i : ℂ) + 1 - N := fun i => by simp [weightAt]
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hf : ∀ (c b : ℤ), valueAt t (T c * T b) = Complex.exp (((c + b : ℤ) : ℂ) * t) := fun c b =>
        by
      rw [← T_add, valueAt_T]
    simp only [mortonSum, mul_sum, mul_sub, sum_sub_distrib]
    rw [valueAt, map_sub, map_sum, map_sum]
    have hv : ∀ P, eval₂ (Int.castRingHom ℂ) (expC t) P = valueAt t P := fun _ => rfl
    simp only [hv, hf]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      congr 2
      simp only [e, u, point, hK, hMdef]
      push_cast [hs]
      field_simp
      ring
    · rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      rw [weightAt_reflect (mem_range.1 hi)]
      congr 2
      simp only [e, v, point, hK, hMdef]
      push_cast [hs]
      field_simp
      ring
  set φ := Complex.exp (K * t₀)
  have hexp : ∀ x : ℝ, Complex.exp (e x * t₀) = φ * phase (width p q N) x := fun x => by
    rw [phase, ← Complex.exp_add]
    congr 1
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [e, t₀, rootArg, width, hMdef]
    push_cast
    field_simp
    ring
  have hφ : ‖φ‖ = 1 := by
    have hK' : K * t₀ = (((((M : ℝ) * (1 - (N : ℝ) ^ 2) - ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / M) *
        (Real.pi / (2 * N))) : ℝ) : ℂ) * Complex.I := by
      rw [hK, ht₀, rootArg]; push_cast; ring
    rw [show φ = Complex.exp (K * t₀) from rfl, hK', Complex.norm_exp_ofReal_mul_I]
  have hzero : ∀ t, (Complex.exp (2 * (N : ℂ) * t) - Complex.exp (-(2 * (N : ℂ)) * t)) *
      valueAt t R = ∑ i ∈ range N, (Complex.exp (e (u i) * t) - Complex.exp (e (v i) * t)) :=
    fun t => by
      rw [← hsum, ← hR]
      simp only [valueAt, map_mul, map_sub]
      rw [show ∀ k, eval₂ (Int.castRingHom ℂ) (expC t) (T k) = _ from valueAt_T t,
        show ∀ k, eval₂ (Int.castRingHom ℂ) (expC t) (T k) = _ from valueAt_T t]
      push_cast
      rfl
  have hpos : Complex.exp (2 * (N : ℂ) * t₀) = -1 ∧ Complex.exp (-(2 * (N : ℂ)) * t₀) = -1 := by
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have h : 2 * (N : ℂ) * t₀ = Real.pi * Complex.I := by
      rw [ht₀, rootArg]; push_cast; field_simp
    rw [neg_mul, h, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hbal : balanceSum p q N = 0 := by
    have h := hzero t₀
    rw [hpos.1, hpos.2, sub_self, zero_mul] at h
    simp only [hexp, ← mul_sub, ← mul_sum] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (Complex.exp_ne_zero _)
  refine ⟨hbal, ?_⟩
  have hd1 : HasDerivAt (fun t => Complex.exp (2 * (N : ℂ) * t) -
      Complex.exp (-(2 * (N : ℂ)) * t)) (-(4 * (N : ℂ))) t₀ := by
    refine ((((hasDerivAt_id t₀).const_mul (2 * (N : ℂ))).cexp).sub
      (((hasDerivAt_id t₀).const_mul (-(2 * (N : ℂ)))).cexp)).congr_deriv ?_
    simp only [id, mul_one, hpos.1, hpos.2]
    ring
  have hl := hd1.mul (differentiable_valueAt R t₀).hasDerivAt
  have hr : HasDerivAt
      (fun t => ∑ i ∈ range N, (Complex.exp (e (u i) * t) - Complex.exp (e (v i) * t)))
      (∑ i ∈ range N, (Complex.exp (e (u i) * t₀) * e (u i) -
        Complex.exp (e (v i) * t₀) * e (v i))) t₀ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    simpa using (((hasDerivAt_id t₀).const_mul (e (u i))).cexp).fun_sub
      (((hasDerivAt_id t₀).const_mul (e (v i))).cexp)
  rw [← funext hzero] at hr
  have h := hl.unique hr
  rw [hpos.1, hpos.2, sub_self, zero_mul, add_zero] at h
  have hG : ∑ i ∈ range N, (Complex.exp (e (u i) * t₀) * e (u i) -
      Complex.exp (e (v i) * t₀) * e (v i)) = φ * (gaussSum p q N / M + K * balanceSum p q N) := by
    rw [gaussSum, balanceSum, sum_div, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hexp, e, u, v]
    ring
  rw [hG, hbal, mul_zero, add_zero] at h
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, hφ, norm_neg, norm_mul, norm_div, one_mul, Complex.norm_natCast,
    Complex.norm_natCast] at hn
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by positivity)
  rw [eq_div_iff hMR.ne'] at hn
  norm_num at hn
  linarith

/-- The quotient of Morton's sum by the denominator `A^(2N) - A^(-2N)` has, at the root of unity,
modulus between a positive constant and a multiple of `N²`. -/
theorem exists_valueAt_bounds {p q : ℕ} (hp : 0 < p) (hq : 2 ≤ q) (hpq : p.Coprime q)
    {R : ℕ → ℤ[T;T⁻¹]}
    (hR : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum p q N) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ ≤ ‖valueAt (rootArg N) (R N)‖ ∧ ‖valueAt (rootArg N) (R N)‖ ≤ C * (N : ℝ) ^ 2 := by
  set M := p * q with hMdef
  have main : ∀ N : ℕ, 0 < N → balanceSum p q N = 0 ∧
      4 * N * (M : ℝ) * ‖valueAt (rootArg N) (R N)‖ = ‖gaussSum p q N‖ := fun N hN =>
    balanceSum_eq_zero_and_norm_gaussSum hp hq hN (hR N hN)
  obtain ⟨κ, C, hκ, hev⟩ := exists_gaussSum_bounds hp hq hpq fun N hN => (main N hN).1
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by positivity)
  refine ⟨κ / (4 * M), C / (4 * M), by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with N h hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [← (main N hN).2] at h
  constructor
  · rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (le_trans h.1 (le_of_eq ?_)) hN'
    ring
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h.2.trans (le_of_eq ?_))) hN' <;> ring

/-- The bounds for coprime integers of either sign. -/
theorem exists_valueAt_bounds_int {p q : ℤ} (hpq : IsCoprime p q) {R : ℕ → ℤ[T;T⁻¹]}
    (hR : ∀ N : ℕ, 0 < N → (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum p q N) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
      κ ≤ ‖valueAt (rootArg N) (R N)‖ ∧ ‖valueAt (rootArg N) (R N)‖ ≤ C * (N : ℝ) ^ 2 := by
  have hunit : ∀ {a b : ℤ}, (b = 1 ∨ b = -1) → (∀ N : ℕ, 0 < N →
      (T (2 * (N : ℤ)) - T (-(2 * (N : ℤ)))) * R N = mortonSum a b N) →
      ∃ κ C : ℝ, 0 < κ ∧ ∀ᶠ N : ℕ in atTop,
        κ ≤ ‖valueAt (rootArg N) (R N)‖ ∧ ‖valueAt (rootArg N) (R N)‖ ≤ C * (N : ℝ) ^ 2 := by
    intro a b hb h
    refine ⟨1, 1, one_pos, (eventually_gt_atTop 0).mono fun N hN => ?_⟩
    have hone : R N = 1 := by
      refine mul_left_cancel₀ (T_sub_T_ne_zero (show (0 : ℤ) < 2 * N by omega)) ?_
      rw [h N hN, mul_one]
      rcases hb with rfl | rfl
      · exact mortonSum_one a N
      · rw [← mortonSum_neg_neg, neg_neg, mortonSum_one]
    simp only [hone, valueAt, map_one, norm_one, one_mul, le_refl, true_and]
    exact one_le_pow₀ (Nat.one_le_cast.2 hN)
  by_cases hq : q = 1 ∨ q = -1
  · exact hunit hq hR
  by_cases hp : p = 1 ∨ p = -1
  · exact hunit hp fun N hN => (hR N hN).trans (mortonSum_comm q p N)
  have hp0 : p ≠ 0 := fun h =>
    hq (Int.isUnit_iff.1 (isCoprime_zero_left.1 (h ▸ hpq)))
  have hq0 : q ≠ 0 := fun h =>
    hp (Int.isUnit_iff.1 (isCoprime_zero_right.1 (h ▸ hpq)))
  have hcop : p.natAbs.Coprime q.natAbs := Int.isCoprime_iff_nat_coprime.1 hpq
  rcases le_or_gt 0 (p * q) with hs | hs
  · refine exists_valueAt_bounds (by omega) (by omega) hcop fun N hN => (hR N hN).trans ?_
    rcases mul_nonneg_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg h2]
    · rw [Int.ofNat_natAbs_of_nonpos h1, Int.ofNat_natAbs_of_nonpos h2, mortonSum_neg_neg]
  obtain ⟨κ, C, hκ, h⟩ := exists_valueAt_bounds (R := fun N => invert (R N)) (p := p.natAbs)
    (q := q.natAbs) (by omega) (by omega) hcop fun N hN => by
      have h := congrArg invert (hR N hN)
      simp only [map_mul, map_sub, invert_T, neg_neg] at h
      rw [← neg_sub, neg_mul, h]
      rcases mul_neg_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Int.natAbs_of_nonneg h1.le, Int.ofNat_natAbs_of_nonpos h2.le, mortonSum_neg_right]
      · rw [Int.ofNat_natAbs_of_nonpos h1.le, Int.natAbs_of_nonneg h2.le,
          ← mortonSum_neg_right, ← mortonSum_neg_neg p (-q), neg_neg]
  refine ⟨κ, C, hκ, h.mono fun N hN => ?_⟩
  simpa only [rootArg, valueAt_invert, RCLike.norm_conj] using hN

/-- The reduced coloured Jones values at `exp (2 π i / N)` of a knot diagram that satisfies
Morton's formula are eventually nonzero, and the logarithm of their modulus is `o(N)`. -/
theorem eventually_ne_zero_and_tendsto_log {D : LinkDiagram} (hK : D.IsKnotDiagram)
    (hP : D.IsPlanar) {p q : ℤ} (hpq : IsCoprime p q)
    (hM : ∀ n : ℕ, (T 2 - T (-2)) * D.coloredJones n = mortonSum p q n) :
    (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ =>
          Real.log ‖D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)‖ / N)
        atTop (𝓝 0) := by
  choose j hj using fun n : ℕ => fun hn : 1 ≤ n => D.bracketQInt_dvd_coloredJones hK hP hn
  set R : ℕ → ℤ[T;T⁻¹] := fun n => if hn : 1 ≤ n then j n hn else 0
  have hq : ∀ n : ℕ, (T 2 - T (-2)) * bracketQInt (n : ℤ) =
      (T (2 * (n : ℤ)) - T (-(2 * (n : ℤ))) : ℤ[T;T⁻¹]) := fun n => by
    have hu : (isUnit_T (R := ℤ) 2).unit = laurentVariable ^ (2 : ℤ) :=
      Units.ext (QHolonomicity.val_laurentVariable_zpow 2).symm
    have h := sub_inv_mul_qNat (laurentVariable ^ (2 : ℤ)) n
    rw [← zpow_mul, ← zpow_mul, ← zpow_neg] at h
    simp only [QHolonomicity.val_laurentVariable_zpow] at h
    rw [bracketQInt, qInt_natCast, hu]
    convert h using 3; ring_nf
  have hcj : ∀ n : ℕ, 0 < n → D.coloredJones n = bracketQInt (n : ℤ) * R n := fun n hn => by
    simp only [R, dif_pos (show 1 ≤ n from hn)]
    exact hj n hn
  obtain ⟨κ, C, hκ, hev⟩ := exists_valueAt_bounds_int hpq (R := R) fun N hN => by
    rw [← hq, mul_assoc, ← hcj N hN, hM]
  have hval : ∀ N : ℕ, 0 < N →
      ‖D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)‖ =
        ‖valueAt (rootArg N) (R N)‖ := fun N hN => by
    have h0 : intLaurentToRatFunc (bracketQInt (N : ℤ)) ≠ 0 :=
      (map_ne_zero_iff _ QHolonomicity.intLaurentToRatFunc_injective).2 fun h =>
        T_sub_T_ne_zero (show (0 : ℤ) < 2 * N by omega) (by rw [← hq, h, mul_zero])
    rw [LinkDiagram.reducedColoredJonesValue, LinkDiagram.reducedColoredJones,
      show D.numComponents = 1 from hK, hcj N hN, map_mul, mul_div_cancel_left₀ _ h0, ← rootArg_eq,
      valueAt, ← MelvinMorton.val_expC, ← MelvinMorton.eval_intLaurentToRatFunc]
    simp
  refine ⟨?_, ?_⟩
  · filter_upwards [hev, eventually_gt_atTop 0] with N h hN
    rw [← norm_pos_iff, hval N hN]
    exact hκ.trans_le h.1
  have hlog : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h1
  have hlo : Tendsto (fun N : ℕ => Real.log κ / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hhi : Tendsto (fun N : ℕ => Real.log C / N + 2 * (Real.log N / N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (hlog.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
    filter_upwards [hev, eventually_gt_atTop 0] with N h hN <;> rw [hval N hN]
  · exact div_le_div_of_nonneg_right (Real.log_le_log hκ h.1) N.cast_nonneg
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hv : 0 < ‖valueAt (rootArg N) (R N)‖ := hκ.trans_le h.1
    have hC : 0 < C := pos_of_mul_pos_left (hv.trans_le h.2) (by positivity)
    rw [← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ((Real.log_le_log hv h.2).trans (le_of_eq ?_)) hN'.le
    rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]
    push_cast
    ring

/-- For every diagram of a torus knot the reduced coloured Jones values at `exp (2 π i / N)` are
eventually nonzero and the logarithm of their modulus is `o(N)`. -/
theorem eventually_ne_zero_and_tendsto_log_of_isTorusKnot {K : Knot} (hK : K.1.IsTorusKnot)
    {D : LinkDiagram} (hD : D.Represents K.1) :
    (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ =>
          Real.log ‖D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)‖ / N)
        atTop (𝓝 0) := by
  obtain ⟨p, q, hpq, hM⟩ := exists_coloredJones_eq_mortonSum hK hD
  exact eventually_ne_zero_and_tendsto_log (hD.isKnotDiagram_iff.2 K.2) hD.isPlanar hpq hM

end Canon.TorusKnotAsymptotics

end
