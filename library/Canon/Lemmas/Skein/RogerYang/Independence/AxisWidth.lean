/-
The axis of a simple closed curve is no wider than a translation of the group.
-/
import Canon.Lemmas.FockGoncharov.Transition.CircleModel
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm
import Mathlib.Topology.Order.ExtendFrom

/-!
# Axes of simple closed curves

A curve of the upper half-plane that a hyperbolic matrix `N` moves to itself runs between the two
fixed points of `N`, which are `√(tr² - 4) / |c|` apart, `c` the lower left entry.  Moved by a
translation through less than this distance it meets itself, as its ends are then linked.  So if
the curve lies over a simple loop of a surface and the translation is a symmetry, the distance is
at most the translation.

## Main statements

* `Skein.RogerYang.exists_eq_trans_smul_of_periodic`: the two curves meet.
* `Skein.RogerYang.sq_trace_sub_four_le`: the bound for a simple loop.
-/

open UpperHalfPlane Set Filter Topology Teichmuller
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang

/-- The point of the unit disc of a point of the upper half-plane, by the Cayley transform. -/
def cayleyPoint (z : ℂ) : ℝ × ℝ :=
  (((z - Complex.I) / (z + Complex.I)).re, ((z - Complex.I) / (z + Complex.I)).im)

/-- The Cayley transform is continuous on the closed half-plane. -/
theorem continuousAt_cayleyPoint {z : ℂ} (hz : 0 ≤ z.im) : ContinuousAt cayleyPoint z := by
  have h : z + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
    linarith
  have hc : ContinuousAt (fun w : ℂ => (w - Complex.I) / (w + Complex.I)) z :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const) h
  exact (Complex.continuous_re.continuousAt.comp hc).prodMk
    (Complex.continuous_im.continuousAt.comp hc)

/-- The points of the half-plane go inside the disc. -/
theorem cayleyPoint_sq_lt_one (z : ℍ) :
    (cayleyPoint z).1 ^ 2 + (cayleyPoint z).2 ^ 2 < 1 := by
  have h : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = Complex.normSq w := fun w => by
    rw [Complex.normSq_apply]
    ring
  simp only [cayleyPoint]
  have hz := z.im_pos
  rw [h, map_div₀, div_lt_one (Complex.normSq_pos.2 fun e => by
    have := congrArg Complex.im e
    simp at this
    linarith)]
  simp [Complex.normSq_apply]
  nlinarith

/-- A real point goes to the point of the circle of the vector `(x, -1)`. -/
theorem cayleyPoint_ofReal (x : ℝ) :
    cayleyPoint (x : ℂ) = FockGoncharov.doubleAngle (x, -1) := by
  simp only [cayleyPoint, FockGoncharov.doubleAngle, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]
  simp
  constructor <;> ring

/-- The Cayley transform is injective on the half-plane. -/
theorem cayleyPoint_injective {z w : ℍ} (h : cayleyPoint z = cayleyPoint w) : z = w := by
  have hne : ∀ u : ℍ, (u : ℂ) + Complex.I ≠ 0 := fun u e => by
    have := congrArg Complex.im e
    simp at this
    linarith [u.im_pos]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have e : ((z : ℂ) - Complex.I) / (z + Complex.I) = ((w : ℂ) - Complex.I) / (w + Complex.I) :=
    Complex.ext h1 h2
  rw [div_eq_div_iff (hne z) (hne w)] at e
  exact UpperHalfPlane.ext (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination e / 2))

/-- A curve of the half-plane with real limits at both ends gives a path in the disc. -/
theorem exists_disc_path {z : ℝ → ℍ} (hz : Continuous z) {a b : ℝ}
    (ha : Tendsto (fun t => (z t : ℂ)) atBot (𝓝 (a : ℂ)))
    (hb : Tendsto (fun t => (z t : ℂ)) atTop (𝓝 (b : ℂ))) :
    ∃ q : ℝ → ℝ × ℝ, ContinuousOn q (Icc 0 1) ∧ q 0 = cayleyPoint (a : ℂ) ∧
      q 1 = cayleyPoint (b : ℂ) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, q s = cayleyPoint (z (Real.log s - Real.log (1 - s))) := by
  set τ : ℝ → ℝ := fun s => Real.log s - Real.log (1 - s)
  set f : ℝ → ℝ × ℝ := fun s => cayleyPoint (z (τ s))
  have hf : ContinuousOn f (Ioo 0 1) := fun s hs => by
    have hτ : ContinuousAt τ s := (Real.continuousAt_log hs.1.ne').sub
      ((Real.continuousAt_log (sub_ne_zero.2 hs.2.ne')).comp
        (continuousAt_const.sub continuousAt_id))
    have h1 : ContinuousAt (fun r => (z (τ r) : ℂ)) s :=
      (UpperHalfPlane.continuous_coe.comp hz).continuousAt.comp hτ
    exact (ContinuousAt.comp (f := fun r => (z (τ r) : ℂ)) (g := cayleyPoint) (x := s)
      (continuousAt_cayleyPoint (z (τ s)).im_pos.le) h1).continuousWithinAt
  have h0 : Tendsto τ (𝓝[>] 0) atBot := by
    have h := (Real.tendsto_log_nhdsGT_zero.atBot_add
      (((Real.continuousAt_log (by norm_num : (1 - 0 : ℝ) ≠ 0)).comp
        (continuousAt_const.sub continuousAt_id)).neg.tendsto.mono_left nhdsWithin_le_nhds))
    simpa [τ, sub_eq_add_neg] using h
  have h1 : Tendsto τ (𝓝[<] 1) atTop := by
    have hsub : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs =>
        sub_pos.2 (mem_Iio.1 hs)⟩
      have h : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine (tendsto_neg_atBot_atTop.comp (h0.comp hsub)).congr fun s => ?_
    simp [τ]
  have hlim : ∀ {l : Filter ℝ} {F : Filter ℝ} {r : ℝ}, Tendsto τ l F →
      Tendsto (fun t => (z t : ℂ)) F (𝓝 (r : ℂ)) → Tendsto f l (𝓝 (cayleyPoint (r : ℂ))) :=
    fun hl hF => ((continuousAt_cayleyPoint (by simp)).tendsto.comp hF).comp hl
  refine ⟨extendFrom (Ioo 0 1) f, continuousOn_Icc_extendFrom_Ioo hf (hlim h0 ha) (hlim h1 hb),
    ?_, ?_, fun s hs => ?_⟩
  · exact extendFrom_eq (by rw [closure_Ioo zero_ne_one]; simp)
      (by rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; exact hlim h0 ha)
  · exact extendFrom_eq (by rw [closure_Ioo zero_ne_one]; simp)
      (by rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]; exact hlim h1 hb)
  · exact extendFrom_eq (subset_closure hs) (hf s hs)

/-- A curve that a matrix with `tr² > 4` moves to itself runs between two fixed points, which are
`√(tr² - 4) / |c|` apart. -/
theorem exists_limits_of_periodic {N : SL(2, ℝ)} {z : ℝ → ℍ} (hz : Continuous z)
    (hper : ∀ t, z (t + 1) = N • z t) (hc : N 1 0 ≠ 0) (htr : 4 < (N 0 0 + N 1 1) ^ 2) :
    ∃ a b : ℝ, ((b - a) * N 1 0) ^ 2 = (N 0 0 + N 1 1) ^ 2 - 4 ∧
      Tendsto (fun t => (z t : ℂ)) atBot (𝓝 (a : ℂ)) ∧
      Tendsto (fun t => (z t : ℂ)) atTop (𝓝 (b : ℂ)) := by
  set τ := N 0 0 + N 1 1 with hτ
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, s ^ 2 = τ ^ 2 - 4 ∧ 0 < τ * s := by
    have h := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ τ ^ 2 - 4)
    have h' := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < τ ^ 2 - 4)
    rcases lt_or_gt_of_ne (show τ ≠ 0 by rintro h0; rw [h0] at htr; norm_num at htr) with hneg | hpos
    · exact ⟨-√(τ ^ 2 - 4), by rw [neg_sq, h], mul_pos_of_neg_of_neg hneg (neg_neg_of_pos h')⟩
    · exact ⟨√(τ ^ 2 - 4), h, mul_pos hpos h'⟩
  set r₁ : ℝ := (N 0 0 - N 1 1 + s) / (2 * N 1 0) with hr₁
  set r₂ : ℝ := (N 0 0 - N 1 1 - s) / (2 * N 1 0) with hr₂
  have hdet := sl2_det N
  have hfix₁ : N 0 1 - N 1 1 * r₁ = -(N 0 0 - N 1 0 * r₁) * r₁ := by
    rw [hr₁]; field_simp; rw [hτ] at hs; linear_combination -hs - 4 * hdet
  have hfix₂ : N 0 1 - N 1 1 * r₂ = -(N 0 0 - N 1 0 * r₂) * r₂ := by
    rw [hr₂]; field_simp; rw [hτ] at hs; linear_combination -hs - 4 * hdet
  have hl₁ : N 0 0 - N 1 0 * r₁ = (τ - s) / 2 := by rw [hr₁, hτ]; field_simp; ring
  have hl₂ : N 0 0 - N 1 0 * r₂ = (τ + s) / 2 := by rw [hr₂, hτ]; field_simp; ring
  have hprod : (τ - s) * (τ + s) = 4 := by linear_combination -hs
  have hne : ∀ (r : ℝ) (t : ℝ), (z t : ℂ) - r ≠ 0 := fun r t e => by
    have := congrArg Complex.im e
    simp at this
    linarith [(z t).im_pos]
  set u : ℝ → ℂ := fun t => ((z t : ℂ) - r₁) / ((z t : ℂ) - r₂)
  set k : ℝ := (τ - s) / (τ + s) with hk
  have hts : τ + s ≠ 0 := fun h => by rw [h, mul_zero] at hprod; norm_num at hprod
  have hk0 : 0 < k := by
    have : k = 4 / (τ + s) ^ 2 := by rw [hk]; field_simp; linear_combination hprod
    rw [this]; positivity
  have hk1 : k < 1 := by
    have : k = 4 / (τ + s) ^ 2 := by rw [hk]; field_simp; linear_combination hprod
    rw [this, div_lt_one (by positivity)]
    nlinarith [sq_nonneg s]
  have hu : ∀ t, u (t + 1) = (k : ℂ) * u t := fun t => by
    have hd := sl2_denom_ne_zero N (z t)
    have e : ∀ r : ℝ, N 0 1 - N 1 1 * r = -(N 0 0 - N 1 0 * r) * r →
        ((N • z t : ℍ) : ℂ) - r = ((N 0 0 - N 1 0 * r : ℝ) : ℂ) * ((z t : ℂ) - r) /
          (((N 1 0 : ℝ) : ℂ) * (z t : ℂ) + ((N 1 1 : ℝ) : ℂ)) := fun r hr => by
      have hr' : ((N 0 1 : ℝ) : ℂ) - (N 1 1 : ℝ) * r = -(((N 0 0 : ℝ) : ℂ) - (N 1 0 : ℝ) * r) * r := by
        exact_mod_cast hr
      rw [sl2_smul_coe, div_sub' hd]
      congr 1
      push_cast
      linear_combination hr'
    have hl0 : ((N 0 0 - N 1 0 * r₂ : ℝ) : ℂ) ≠ 0 := by
      rw [hl₂]; exact_mod_cast div_ne_zero hts two_ne_zero
    simp only [u, hper, e r₁ hfix₁, e r₂ hfix₂]
    rw [div_div_div_cancel_right₀ hd, mul_div_mul_comm]
    congr 1
    rw [hl₁, hl₂, hk]
    push_cast
    field_simp
  have huc : Continuous fun t => ‖u t‖ := by
    have hzc : Continuous fun t => (z t : ℂ) := UpperHalfPlane.continuous_coe.comp hz
    exact ((hzc.sub continuous_const).div (hzc.sub continuous_const) (hne r₂)).norm
  set φ : ℝ → ℝ := fun t => ‖u t‖ * Real.exp (-(t * Real.log k))
  have hφ : Function.Periodic φ 1 := fun t => by
    simp only [φ, hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
    rw [show -((t + 1) * Real.log k) = -(t * Real.log k) + -Real.log k by ring, Real.exp_add,
      Real.exp_neg (Real.log k), Real.exp_log hk0]
    field_simp
  have hφc : Continuous φ := huc.mul (by fun_prop)
  have hφ0 : ∀ t, 0 < φ t := fun t =>
    mul_pos (norm_pos_iff.2 (div_ne_zero (hne r₁ t) (hne r₂ t))) (Real.exp_pos _)
  obtain ⟨tA, -, hA⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hφc.continuousOn
  obtain ⟨tB, -, hB⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hφc.continuousOn
  have hbd : ∀ t, φ tA ≤ φ t ∧ φ t ≤ φ tB := fun t => by
    obtain ⟨y, hy, e⟩ := hφ.exists_mem_Ico₀ one_pos t
    rw [e]
    exact ⟨hA (Ico_subset_Icc_self hy), hB (Ico_subset_Icc_self hy)⟩
  have hnorm : ∀ t, ‖u t‖ = φ t * Real.exp (t * Real.log k) := fun t => by
    simp only [φ]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hL := Real.log_neg hk0 hk1
  have hzu : ∀ t, (z t : ℂ) = (r₂ : ℂ) + ((r₂ : ℂ) - r₁) * (u t - 1)⁻¹ := fun t => by
    have hd : ((r₂ : ℂ) - r₁) ≠ 0 := by
      have h12 : r₁ ≠ r₂ := fun h => by
        have := hl₁.symm.trans (h ▸ hl₂)
        nlinarith
      exact_mod_cast sub_ne_zero.2 (Ne.symm h12)
    simp only [u]
    rw [div_sub_one (hne r₂ t), inv_div, sub_sub_sub_cancel_left, mul_div_cancel₀ _ hd]
    ring
  refine ⟨r₂, r₁, ?_, ?_, ?_⟩
  · rw [hr₁, hr₂]; field_simp; linear_combination 4 * hs
  · have hinf : Tendsto (fun t => ‖u t - 1‖) atBot atTop := by
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-1)
        ((Real.tendsto_exp_atTop.comp ((tendsto_id (x := atBot)).atBot_mul_const_of_neg hL)
          ).const_mul_atTop (hφ0 tA)))
      have := norm_sub_norm_le (u t) 1
      have h1 := mul_le_mul_of_nonneg_right (hbd t).1 (Real.exp_pos (t * Real.log k)).le
      rw [← hnorm] at h1
      simp only [Function.comp_def, id, norm_one] at *
      linarith
    rw [funext hzu]
    have h0 : Tendsto (fun t => (u t - 1)⁻¹) atBot (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hinf.inv_tendsto_atTop.congr fun t => (norm_inv _).symm)
    simpa using (h0.const_mul ((r₂ : ℂ) - r₁)).const_add (r₂ : ℂ)
  · have h0 : Tendsto u atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t => φ tB * Real.exp (t * Real.log k)) (fun t => ?_) ?_
      · rw [hnorm]
        exact mul_le_mul_of_nonneg_right (hbd t).2 (Real.exp_pos _).le
      · simpa using (Real.tendsto_exp_atBot.comp
          ((tendsto_id (x := atTop)).atTop_mul_const_of_neg hL)).const_mul (φ tB)
    rw [funext hzu]
    have h1 := (((h0.sub_const 1).inv₀ (by norm_num)).const_mul ((r₂ : ℂ) - r₁)).const_add (r₂ : ℂ)
    convert h1 using 2
    norm_num

/-- **A periodic curve meets its short translate.** -/
theorem exists_eq_trans_smul_of_periodic {N : SL(2, ℝ)} {z : ℝ → ℍ} (hz : Continuous z)
    (hper : ∀ t, z (t + 1) = N • z t) {e : ℝ} (he : e ≠ 0) (hc : N 1 0 ≠ 0)
    (h : (e * N 1 0) ^ 2 < (N 0 0 + N 1 1) ^ 2 - 4) : ∃ s t, z s = trans e • z t := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_limits_of_periodic hz hper hc
    (by nlinarith [sq_nonneg (e * N 1 0)])
  have hcoe : ∀ t, ((trans e • z t : ℍ) : ℂ) = (z t : ℂ) + e := fun t => trans_smul_coe e (z t)
  obtain ⟨p, hp, p0, p1, hpz⟩ := exists_disc_path hz ha hb
  obtain ⟨q, hq, q0, q1, hqz⟩ := exists_disc_path (z := fun t => trans e • z t)
    ((continuous_const_smul _).comp hz) (a := a + e) (b := b + e)
    (by simpa only [hcoe, Complex.ofReal_add] using ha.add_const (e : ℂ))
    (by simpa only [hcoe, Complex.ofReal_add] using hb.add_const (e : ℂ))
  have hv : ∀ x : ℝ, ((x, -1) : ℝ × ℝ) ≠ 0 := fun x h => by simp [Prod.ext_iff] at h
  have hon : ∀ x : ℝ, (cayleyPoint (x : ℂ)).1 ^ 2 + (cayleyPoint (x : ℂ)).2 ^ 2 = 1 := fun x => by
    rw [cayleyPoint_ofReal]
    exact FockGoncharov.sq_add_sq_doubleAngle (hv x)
  obtain ⟨s, hs, t, ht, est⟩ := FockGoncharov.exists_eq_of_linked hp hq
    (fun x hx => by rw [hpz x hx]; exact cayleyPoint_sq_lt_one _)
    (fun x hx => by rw [hqz x hx]; exact cayleyPoint_sq_lt_one _)
    (by rw [p0]; exact hon a) (by rw [p1]; exact hon b) (by rw [q0]; exact hon _)
    (by rw [q1]; exact hon _) (by
      simp only [p0, p1, q0, q1, cayleyPoint_ofReal,
        FockGoncharov.orient_doubleAngle (hv _) (hv _) (hv _)]
      have hlt : e ^ 2 < (b - a) ^ 2 := by
        have : e ^ 2 * N 1 0 ^ 2 < (b - a) ^ 2 * N 1 0 ^ 2 := by
          rw [← mul_pow, ← mul_pow, hab]; exact h
        exact lt_of_mul_lt_mul_right this (sq_nonneg _)
      have hba : 0 < (b - a) ^ 2 := lt_of_le_of_lt (sq_nonneg e) hlt
      rw [div_mul_div_comm]
      refine div_neg_of_neg_of_pos ?_ (by positivity)
      have hneg : (b - a) ^ 2 * e ^ 2 * (e ^ 2 - (b - a) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      nlinarith)
  refine ⟨Real.log s - Real.log (1 - s), Real.log t - Real.log (1 - t), cayleyPoint_injective ?_⟩
  rw [← hpz s hs, est, hqz t ht]

/-- **The axis of a simple loop is no wider than a translation of the group.**  Let `l` lie over
a loop without double points and be moved one period forward by `M`, and let `T` be an element
of the group that is the translation by `e ≠ 0` in the coordinate `g`.  If the fixed points of
`M` are finite there, their distance is at most `|e|`. -/
theorem sq_trace_sub_four_le {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}
    (hp : IsUniformization Δ p) {l : ℝ → ℍ} (hl : Continuous l) {M : SL(2, ℝ)} (hM : M ∈ Δ)
    (hper : ∀ t, l (t + 1) = M • l t) (hsimple : ∀ s t, p (l s) = p (l t) → ∃ m : ℤ, t = s + m)
    {g T : SL(2, ℝ)} (hT : T ∈ Δ) {e : ℝ} (hTg : ∀ w : ℍ, T • g • w = g • trans e • w)
    (he : e ≠ 0) (hc : (g⁻¹ * M * g) 1 0 ≠ 0) :
    (M 0 0 + M 1 1) ^ 2 - 4 ≤ (e * (g⁻¹ * M * g) 1 0) ^ 2 := by
  set N := g⁻¹ * M * g with hN
  have htr : N 0 0 + N 1 1 = M 0 0 + M 1 1 := by
    rw [← Matrix.trace_fin_two, hN, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
      ← Matrix.SpecialLinearGroup.coe_mul g, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      one_mul, Matrix.trace_fin_two]
  by_contra hlt
  rw [← htr, not_le] at hlt
  obtain ⟨s, t, hst⟩ := exists_eq_trans_smul_of_periodic (z := fun t => g⁻¹ • l t)
    ((continuous_const_smul _).comp hl) (fun t => by
      simp only [hN, hper, mul_smul, smul_inv_smul]) he hc hlt
  have hls : l s = T • l t := by
    have := congrArg (g • ·) hst
    simp only [smul_inv_smul, ← hTg] at this
    exact this
  obtain ⟨m, rfl⟩ := hsimple t s (by rw [hls, hp.apply_smul hT])
  have hpow : ∀ (k : ℤ) (x : ℝ), l (x + k) = (M ^ k) • l x := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro x
      rw [zpow_add_one, mul_smul, ← hper, ← ih]
      push_cast
      ring_nf
    | pred i ih =>
      intro x
      have h := hper (x - 1)
      rw [sub_add_cancel] at h
      rw [zpow_sub_one, mul_smul, h, inv_smul_smul, ← ih]
      push_cast
      ring_nf
  rw [hpow] at hls
  have hall : ∀ w : ℍ, (g⁻¹ * M ^ m * g) • w = trans e • w := fun w => by
    rw [mul_smul, mul_smul, hp.smul_eq_smul (Δ.zpow_mem hM m) hT hls, hTg, inv_smul_smul]
  have hfix : ∀ w : ℍ, ((trans e)⁻¹ * (g⁻¹ * M ^ m * g)) • w = w := fun w => by
    rw [mul_smul, hall, inv_smul_smul]
  have hcomm : trans e * N = N * trans e := by
    have h1 : Commute (g⁻¹ * M ^ m * g) N := by
      simp only [Commute, SemiconjBy, hN, mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc (M ^ m), ← mul_assoc M (M ^ m), (Commute.zpow_self M m).eq]
    rcases sl2_eq_one_or_neg_one_of_eventually_fix _ UpperHalfPlane.I
      (Eventually.of_forall hfix) with e' | e'
    · rw [inv_mul_eq_one.1 e']; exact h1.eq
    · rw [inv_mul_eq_iff_eq_mul, mul_neg, mul_one] at e'
      rw [e'] at h1
      simpa using h1.eq
  have := congrArg (fun A : SL(2, ℝ) => A 0 0) hcomm
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, trans_apply, Fin.sum_univ_two] at this
  exact hc (this.resolve_left he)

end Skein.RogerYang
