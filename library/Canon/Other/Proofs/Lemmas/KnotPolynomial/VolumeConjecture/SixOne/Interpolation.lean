import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Growth
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Sum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Lines

/-!
# Interpolation of the summand of `6₁`

By the quantum dilogarithm the summand is the exponential of a holomorphic function at the points
`x = (2 n + 1) / 2N`, `y = (2 k + 1) / 2N`, and that function is `N` times the potential up to a
bounded term.

## Main results

* `Canon.SixOne.summand_eq`
* `Canon.SixOne.exists_norm_levelExponent_sub_le`, `Canon.SixOne.tendsto_levelExponent_sub`
-/

noncomputable section

open Complex Set Filter Topology

namespace Canon.SixOne

open QuantumDilog
open FiveTwo (logTerm hasDerivAt_dilog hasDerivAt_logTerm strip isOpen_strip one_sub_mem_strip
  hasDerivAt_qdilog differentiableOn_qdilog)

/-- The exponent of the interpolated summand of level `N`. -/
def levelExponent (N : ℕ) (x y : ℂ) : ℂ :=
  -2 * (qdilog N x - N * dilog (1 / 2)) + (qdilog N (1 - x) - N * dilog (1 / 2)) +
    (qdilog N y - N * dilog (1 / 2)) + (qdilog N (x - y + 1 / (2 * N)) - N * dilog (1 / 2)) -
      2 * Real.pi * I * N * y * (x - 1) - Real.pi * I * (y - x)

/-- The derivative of `levelExponent` in the first variable. -/
def levelExponentFst (N : ℕ) (x y : ℂ) : ℂ :=
  -2 * deriv (qdilog N) x - deriv (qdilog N) (1 - x) + deriv (qdilog N) (x - y + 1 / (2 * N)) -
    2 * Real.pi * I * N * y + Real.pi * I

/-- The derivative of `levelExponent` in the second variable. -/
def levelExponentSnd (N : ℕ) (x y : ℂ) : ℂ :=
  deriv (qdilog N) y - deriv (qdilog N) (x - y + 1 / (2 * N)) - 2 * Real.pi * I * N * (x - 1) -
    Real.pi * I

/-- The open set on which the interpolation of level `N` is holomorphic. -/
def levelDomain (N : ℕ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ strip ∧ p.2 ∈ strip ∧ p.1 - p.2 + 1 / (2 * N) ∈ strip}

/-- The domain of the interpolation is open. -/
theorem isOpen_levelDomain (N : ℕ) : IsOpen (levelDomain N) :=
  (isOpen_strip.preimage continuous_fst).inter ((isOpen_strip.preimage continuous_snd).inter
    (isOpen_strip.preimage (f := fun p : ℂ × ℂ => p.1 - p.2 + 1 / (2 * N)) (by fun_prop)))

variable {N : ℕ}

/-- A point with real parts well inside the triangle is in the domain of every large level. -/
theorem mem_levelDomain (hN : 1000 ≤ N) {x y : ℂ} (hx : x.re < 1) (hy : 0 < y.re)
    (hyx : y.re < x.re) (hyx' : x.re - y.re ≤ 9 / 10) : (x, y) ∈ levelDomain N := by
  have h0 : (0 : ℝ) < 1 / (2 * (N : ℝ)) := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    positivity
  have h1 : 1 / (2 * (N : ℝ)) ≤ 1 / 2000 := by
    have : (1000 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e : (1 / (2 * (N : ℂ))).re = 1 / (2 * (N : ℝ)) := by
    rw [show (1 : ℂ) / (2 * (N : ℂ)) = ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  simp only [levelDomain, strip, mem_ofPred_eq, add_re, sub_re, e]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The derivative of `levelExponent` along a complex line. -/
theorem hasDerivAt_levelExponent (hN : 0 < N) {p q : ℂ} (h k : ℂ) {z : ℂ}
    (hd : (p + z * h, q + z * k) ∈ levelDomain N) :
    HasDerivAt (fun z : ℂ => levelExponent N (p + z * h) (q + z * k))
      (levelExponentFst N (p + z * h) (q + z * k) * h +
        levelExponentSnd N (p + z * h) (q + z * k) * k) z := by
  obtain ⟨hX, hY, hZ⟩ : p + z * h ∈ strip ∧ q + z * k ∈ strip ∧
    p + z * h - (q + z * k) + 1 / (2 * N) ∈ strip := hd
  have hP : HasDerivAt (fun z : ℂ => p + z * h) h z := by
    simpa using ((hasDerivAt_id z).mul_const h).const_add p
  have hQ : HasDerivAt (fun z : ℂ => q + z * k) k z := by
    simpa using ((hasDerivAt_id z).mul_const k).const_add q
  have h1 := HasDerivAt.comp (h₂ := qdilog N) z (hasDerivAt_qdilog hN hX) hP
  have h2 : HasDerivAt (fun z : ℂ => qdilog N (1 - (p + z * h)))
      (deriv (qdilog N) (1 - (p + z * h)) * -h) z :=
    (hasDerivAt_qdilog hN (one_sub_mem_strip hX)).comp z (hP.const_sub 1)
  have h3 := HasDerivAt.comp (h₂ := qdilog N) z (hasDerivAt_qdilog hN hY) hQ
  have h4 : HasDerivAt (fun z : ℂ => qdilog N (p + z * h - (q + z * k) + 1 / (2 * (N : ℂ))))
      (deriv (qdilog N) (p + z * h - (q + z * k) + 1 / (2 * (N : ℂ))) * (h - k)) z :=
    HasDerivAt.comp (h₂ := qdilog N) z (hasDerivAt_qdilog hN hZ)
      ((hP.sub hQ).add_const (1 / (2 * (N : ℂ))))
  have := ((((((h1.sub_const (N * dilog (1 / 2))).const_mul (-2 : ℂ)).add
    (h2.sub_const (N * dilog (1 / 2)))).add (h3.sub_const (N * dilog (1 / 2)))).add
      (h4.sub_const (N * dilog (1 / 2)))).sub
        ((hQ.const_mul (2 * Real.pi * I * N)).mul (hP.sub_const 1))).sub
    ((hQ.sub hP).const_mul (Real.pi * I))
  refine this.congr_deriv ?_
  simp only [levelExponentFst, levelExponentSnd]
  ring

/-- `levelExponent` and its derivatives are jointly continuous. -/
theorem continuousOn_levelExponent (hN : 0 < N) :
    ContinuousOn (fun p : ℂ × ℂ => levelExponent N p.1 p.2) (levelDomain N) ∧
      ContinuousOn (fun p : ℂ × ℂ => levelExponentFst N p.1 p.2) (levelDomain N) ∧
      ContinuousOn (fun p : ℂ × ℂ => levelExponentSnd N p.1 p.2) (levelDomain N) := by
  have h0 := (differentiableOn_qdilog hN).continuousOn
  have h1 := ((differentiableOn_qdilog hN).deriv isOpen_strip).continuousOn
  have a1 := h0.comp (f := fun p : ℂ × ℂ => p.1) (by fun_prop) fun p (hp : p ∈ levelDomain N) =>
      hp.1
  have a2 := h0.comp (f := fun p : ℂ × ℂ => 1 - p.1) (by fun_prop)
    fun p (hp : p ∈ levelDomain N) => one_sub_mem_strip hp.1
  have a3 := h0.comp (f := fun p : ℂ × ℂ => p.2) (by fun_prop)
    fun p (hp : p ∈ levelDomain N) => hp.2.1
  have a4 := h0.comp (f := fun p : ℂ × ℂ => p.1 - p.2 + 1 / (2 * (N : ℂ))) (by fun_prop)
    fun p (hp : p ∈ levelDomain N) => hp.2.2
  have b1 := h1.comp (f := fun p : ℂ × ℂ => p.1) (by fun_prop) fun p (hp : p ∈ levelDomain N) =>
      hp.1
  have b2 := h1.comp (f := fun p : ℂ × ℂ => 1 - p.1) (by fun_prop)
    fun p (hp : p ∈ levelDomain N) => one_sub_mem_strip hp.1
  have b3 := h1.comp (f := fun p : ℂ × ℂ => p.2) (by fun_prop)
    fun p (hp : p ∈ levelDomain N) => hp.2.1
  have b4 := h1.comp (f := fun p : ℂ × ℂ => p.1 - p.2 + 1 / (2 * (N : ℂ))) (by fun_prop)
    fun p (hp : p ∈ levelDomain N) => hp.2.2
  simp only [Function.comp_def] at a1 a2 a3 a4 b1 b2 b3 b4
  refine ⟨?_, ?_, ?_⟩ <;> simp only [levelExponent, levelExponentFst, levelExponentSnd] <;> fun_prop

/-- The factor between the summand and the interpolation. -/
def prefactor (N : ℕ) : ℂ :=
  -(N * exp (Real.pi * I / (2 * N))) * exp (-(qdilog N (1 / (2 * N)) - N * dilog (1 / 2)))

/-- The summand is the interpolation at half-integral points. -/
theorem summand_eq {n k : ℕ} (hk : k ≤ n) (hn : n < N) :
    summand N n k =
      prefactor N * exp (levelExponent N ((2 * n + 1) / (2 * N)) ((2 * k + 1) / (2 * N))) := by
  have : NeZero N := ⟨by omega⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hp : ∀ m, m < N → qPochhammer (root N) m =
      exp (qdilog N (1 / (2 * N)) - qdilog N ((2 * m + 1) / (2 * N))) :=
    fun m hm => prod_one_sub_eq hm
  have hbar : qPochhammer (root N)⁻¹ n = N / qPochhammer (root N) (N - 1 - n) := by
    rw [eq_div_iff (by rw [hp _ (by omega)]; exact exp_ne_zero _), mul_comm]
    exact Kashaev.qPochhammer_mul_inv hq hn
  have harg : (2 * ((N - 1 - n : ℕ) : ℂ) + 1) / (2 * N) = 1 - (2 * n + 1) / (2 * N) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    ring
  have harg' : (2 * ((n - k : ℕ) : ℂ) + 1) / (2 * N) =
      (2 * n + 1) / (2 * N) - (2 * k + 1) / (2 * N) + 1 / (2 * N) := by
    rw [Nat.cast_sub hk]
    field_simp
    ring
  have hpi : exp ((-(2 * (k : ℤ) + 1) : ℤ) * (Real.pi * I)) = -1 := by
    rw [show ((-(2 * (k : ℤ) + 1) : ℤ) : ℂ) * (Real.pi * I) =
      ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) + -(Real.pi * I) by push_cast; ring, exp_add,
      exp_int_mul_two_pi_mul_I, exp_neg, exp_pi_mul_I]
    norm_num
  rw [summand, hbar, hp n hn, hp k (by omega), hp (n - k) (by omega), hp (N - 1 - n) (by omega),
    harg, harg', root, ← exp_nat_mul, ← exp_neg, prefactor, levelExponent]
  have key : ∀ a b c d e f g h m u : ℂ, exp g = -1 →
      exp a * exp c * exp f = exp g * (exp h * exp m * exp u) * exp b * exp d * exp e →
      exp a * (N / exp b) * (exp c / (exp d * exp e)) * exp f = -(N * exp h) * exp m * exp u := by
    intro a b c d e f g h m u hg hh
    rw [hg] at hh
    field_simp
    linear_combination hh
  refine key _ _ _ _ _ _ _ _ _ _ hpi ?_
  simp only [← exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- Near the box the exponent is `N` times the potential up to a bounded term. -/
theorem exists_norm_levelExponent_sub_le : ∃ C : ℝ, ∀ N : ℕ, 1000 ≤ N → ∀ x y : ℂ,
    InBox x.re y.re → |x.im| ≤ 1 / 10 → |y.im| ≤ 1 / 10 →
      ‖levelExponent N x y - N * potential x y‖ ≤ C := by
  obtain ⟨C, hC⟩ := norm_qdilog_sub_le (show (0 : ℝ) < 1 / 1000 by norm_num) (1 / 5)
  set K : Set ℂ := Icc (1 / 1000 : ℝ) (999 / 1000) ×ℂ Icc (-1 / 5 : ℝ) (1 / 5) with hK
  have hstrip : ∀ z ∈ K, z ∈ strip := fun z hz => by
    obtain ⟨h1, -⟩ := mem_reProdIm.1 hz
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact
      K).exists_bound_of_continuousOn
    (f := logTerm) fun z hz =>
      (hasDerivAt_logTerm (hstrip z hz).1 (hstrip z hz).2).continuousAt.continuousWithinAt
  refine ⟨5 * |C| + M / 2 + 5, fun N hN x y hb hx hy => ?_⟩
  obtain ⟨hy0, hz0, hy1, hz1⟩ := hb.bounds
  obtain ⟨hx0, hx1⟩ := hb.1
  obtain ⟨hxi, hxi'⟩ := abs_le.1 hx
  obtain ⟨hyi, hyi'⟩ := abs_le.1 hy
  have hN' : (1000 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
  set h : ℂ := 1 / (2 * (N : ℂ)) with hh
  have he : h = ((1 / (2 * (N : ℝ)) : ℝ) : ℂ) := by rw [hh]; push_cast; rfl
  have h0 : (0 : ℝ) ≤ 1 / (2 * (N : ℝ)) := by positivity
  have h1 : 1 / (2 * (N : ℝ)) ≤ 1 / 2000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hre : h.re = 1 / (2 * (N : ℝ)) := by rw [he, ofReal_re]
  have him : h.im = 0 := by rw [he, ofReal_im]
  have hz : x - y ∈ K := mem_reProdIm.2 ⟨⟨by simp; linarith, by simp; linarith⟩,
    by simp; linarith, by simp; linarith⟩
  have hz' : x - y + h ∈ K := by
    rw [hK, mem_reProdIm, add_re, sub_re, hre, add_im, sub_im, him]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hq : ∀ t : ℂ, 1 / 1000 ≤ t.re → t.re ≤ 999 / 1000 → -(1 / 5) ≤ t.im →
      ‖qdilog N t - N * dilog t‖ ≤ |C| := fun t a b c =>
    (hC N (by omega) t a (by linarith) c).trans ((div_le_div_of_nonneg_right (le_abs_self C)
      (Nat.cast_nonneg N)).trans (div_le_self (abs_nonneg C) (by linarith)))
  have hshift : ‖(N : ℂ) * (dilog (x - y + h) - dilog (x - y))‖ ≤ M / 2 := by
    have := (((convex_Icc (1 / 1000 : ℝ) (999 / 1000)).linear_preimage reLm).inter
      ((convex_Icc (-1 / 5 : ℝ) (1 / 5)).linear_preimage
          imLm)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := dilog) (f' := fun z =>
              -logTerm z)
      (fun z hz => (hasDerivAt_dilog (hstrip z hz).1 (hstrip z hz).2).hasDerivWithinAt)
      (fun z hz => (norm_neg (logTerm z)).trans_le (hM z hz)) hz hz'
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg N)).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, he, norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    field_simp
  have e : levelExponent N x y - N * potential x y =
      -2 * (qdilog N x - N * dilog x) + (qdilog N (1 - x) - N * dilog (1 - x)) +
        (qdilog N y - N * dilog y) + (qdilog N (x - y + h) - N * dilog (x - y + h)) +
          (N : ℂ) * (dilog (x - y + h) - dilog (x - y)) - Real.pi * I * (y - x) := by
    simp only [levelExponent, potential, hh]
    ring
  have b1 := hq x (by linarith) (by linarith) (by linarith)
  have b2 := hq (1 - x) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have b3 := hq y (by linarith) (by linarith) (by linarith)
  have b4 := hq (x - y + h) (by rw [add_re, sub_re, hre]; linarith)
    (by rw [add_re, sub_re, hre]; linarith) (by rw [add_im, sub_im, him]; linarith)
  have b5 : ‖(Real.pi : ℂ) * I * (y - x)‖ ≤ 5 := by
    rw [norm_mul, norm_mul, norm_real, norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    have : ‖y - x‖ ≤ 1 := (norm_le_abs_re_add_abs_im _).trans (by
      rw [sub_re, sub_im]
      linarith [abs_le.2 (⟨by linarith, by linarith⟩ :
        -(767 / 1000 : ℝ) ≤ y.re - x.re ∧ y.re - x.re ≤ 767 / 1000),
        abs_le.2 (⟨by linarith, by linarith⟩ : -(1 / 5 : ℝ) ≤ y.im - x.im ∧ y.im - x.im ≤ 1 / 5)])
    nlinarith [Real.pi_lt_four, Real.pi_pos, norm_nonneg (y - x)]
  rw [e]
  have b1' : ‖-2 * (qdilog N x - N * dilog x)‖ ≤ 2 * |C| := by
    rw [norm_mul, norm_neg, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left b1 zero_le_two
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (norm_add_le_of_le b1' b2) b3) b4) hshift) b5).trans_eq ?_)
  ring

/-- The bounded term converges along a converging sequence of points. -/
theorem tendsto_levelExponent_sub {x y : ℂ} {X Y : ℕ → ℂ} (hX : Tendsto X atTop (𝓝 x))
    (hY : Tendsto Y atTop (𝓝 y)) (hb : InBox x.re y.re) :
    Tendsto (fun N : ℕ => levelExponent N (X N) (Y N) - N * potential (X N) (Y N)) atTop
      (𝓝 (-(logTerm (x - y) / 2) - Real.pi * I * (y - x))) := by
  obtain ⟨hy0, hz0, hy1, hz1⟩ := hb.bounds
  obtain ⟨hx0, hx1⟩ := hb.1
  have hh : Tendsto (fun N : ℕ => 1 / (2 * (N : ℂ))) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℂ)).congr fun N => by ring
  have hq : ∀ {T : ℕ → ℂ} {t : ℂ}, Tendsto T atTop (𝓝 t) → 1 / 1000 < t.re → t.re < 999 / 1000 →
      Tendsto (fun N : ℕ => qdilog N (T N) - N * dilog (T N)) atTop (𝓝 0) := by
    intro T t hT a b
    obtain ⟨C, hC⟩ := norm_qdilog_sub_le (show (0 : ℝ) < 1 / 1000 by norm_num) (|t.im| + 1)
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_ge_atTop 2,
      ((continuous_re.tendsto t).comp hT).eventually (eventually_gt_nhds a),
      ((continuous_re.tendsto t).comp hT).eventually (eventually_lt_nhds b),
      ((continuous_im.tendsto t).comp hT).eventually
        (eventually_gt_nhds (show -(|t.im| + 1) < t.im by linarith [neg_abs_le t.im]))] with
        N hN a' b' c'
    exact hC N hN _ a'.le (by simp only [Function.comp_apply] at b'; linarith) c'.le
  have hz : (x - y) ∈ strip := ⟨by simp; linarith, by simp; linarith⟩
  have hZ := hX.sub hY
  have hstrict : HasStrictDerivAt dilog (-logTerm (x - y)) (x - y) := by
    have := (DifferentiableOn.analyticAt (s := strip) (f := dilog) (fun z hz =>
      (hasDerivAt_dilog hz.1 hz.2).differentiableAt.differentiableWithinAt)
      (isOpen_strip.mem_nhds hz)).hasStrictDerivAt
    rwa [(hasDerivAt_dilog hz.1 hz.2).deriv] at this
  have hshift : Tendsto (fun N : ℕ => (N : ℂ) *
      (dilog (X N - Y N + 1 / (2 * N)) - dilog (X N - Y N))) atTop (𝓝 (-(logTerm (x - y) / 2))) :=
          by
    have h1 := (hasStrictDerivAt_iff_hasStrictFDerivAt.1 hstrict).isLittleO.comp_tendsto
      (show Tendsto (fun N : ℕ => (X N - Y N + 1 / (2 * (N : ℂ)), X N - Y N)) atTop
          (𝓝 (x - y, x - y)) from
        ((by simpa using hZ.add hh :
          Tendsto (fun N : ℕ => X N - Y N + 1 / (2 * (N : ℂ))) atTop (𝓝 (x - y)))).prodMk_nhds hZ)
    have h2 : (fun N : ℕ => (N : ℂ) * (dilog (X N - Y N + 1 / (2 * N)) - dilog (X N - Y N) -
        1 / (2 * N) * -logTerm (x - y))) =o[atTop] fun _ => (1 : ℂ) := by
      refine (((Asymptotics.isBigO_refl (fun N : ℕ => (N : ℂ)) atTop).mul_isLittleO h1).congr_left
        fun N => by simp).trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      simp only [Function.comp_apply, add_sub_cancel_left]
      field_simp
      norm_num
    have := ((Asymptotics.isLittleO_one_iff ℂ).1 h2).add_const (-(logTerm (x - y) / 2))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  have h := (((((hq hX (by linarith) (by linarith)).const_mul (-2 : ℂ)).add
    (hq (hX.const_sub 1) (by simp; linarith) (by simp; linarith))).add
    (hq hY (by linarith) (by linarith))).add
    (hq (hZ.add hh) (by simp; linarith) (by simp; linarith))).add hshift |>.sub
      ((hY.sub hX).const_mul (Real.pi * I))
  simp only [mul_zero, zero_add] at h
  refine h.congr fun N => ?_
  simp only [levelExponent, potential]
  ring

end Canon.SixOne

end
