import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs

/-!
# Moving an arc in one half of a band

An arc in the half `[-2, 2] × (0, 2]` of a band that joins the two points at height two over `±1`,
and is continued beyond them by two graphs over the height which are the sides `re = ±1` up to
height two, is carried onto any arc in the open half with the same ends that follows the sides
near them. The motion moves points only inside the half band and near the parts of its boundary
that a given closed set misses.

## Main results

* `Canon.PlaneCurves.exists_motion_endShear`: a shear below height two that makes an arc follow
  its side near an end;
* `Canon.PlaneCurves.exists_motion_halfBandArc`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- A smooth family of diffeomorphisms along the horizontal lines below height two makes an arc
follow the vertical line through one of its ends at height two, if beyond the end the arc is a
graph over the height that is this line up to height two. -/
theorem exists_motion_endShear {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) {t₀ e : ℝ}
    (hw₀ : w t₀ = e + 2 * I) (hd : (deriv w t₀).im ≠ 0) {S : Set ℝ}
    (hS : ∀ᶠ t in 𝓝 t₀, t ∈ S → (w t).im ≤ 2) {g₀ : ℝ → ℝ}
    (hg₀ : ∀ᶠ y in 𝓝 (2 : ℝ), ContDiffAt ℝ ∞ g₀ y) (hg₀' : ∀ y ≤ 2, g₀ y = e)
    (hout : ∀ᶠ t in 𝓝 t₀, t ∉ S → w t = g₀ (w t).im + (w t).im * I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ), IsCompact K ∧
      (∀ z ∈ K, |z.re - e| ≤ ε ∧ 0 < z.im ∧ z.im ≤ 2) ∧
      (∀ τ, ∀ z ∉ K, T.toFun τ z = z) ∧ (∀ τ z, (T.toFun τ z).im = z.im) ∧
      ∀ᶠ t in 𝓝 t₀, t ∈ S → (T.toFun 1 (w t)).re = e := by
  -- the arc is a graph near its end
  obtain ⟨g, W, hW, hW0, hg, hg0, hev⟩ := exists_graph_of_transverse (u := fun t => w t - 2 * I)
    isOpen_univ (mem_univ t₀) (hw.sub contDiff_const).contDiffOn (by simp [hw₀])
    (by rwa [deriv_sub_const])
  simp only [hw₀, add_sub_cancel_right, ofReal_re] at hg0
  have him : HasStrictDerivAt (fun t => (w t).im) (deriv w t₀).im t₀ :=
    ((imCLM.contDiff.comp hw).contDiffAt (x := t₀)).hasStrictDerivAt'
      (imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hw.differentiable (by simp) t₀).hasDerivAt) (by simp)
  have hmap := him.map_nhds_eq hd
  simp only [hw₀, add_im, ofReal_im, mul_im, I_im, I_re, re_ofNat, im_ofNat,
    zero_add, mul_one, mul_zero, add_zero] at hmap
  -- above height two it is the given graph
  have hgraph : ∀ᶠ y in 𝓝 (2 : ℝ), 2 ≤ y → g (y - 2) = g₀ y := by
    have h : ∀ᶠ t in 𝓝 t₀, 2 ≤ (w t).im → g ((w t).im - 2) = g₀ (w t).im := by
      filter_upwards [hS, hout, hev] with t h₁ h₂ h₃ hy
      have e₃ : (w t).re = g ((w t).im - 2) := by simpa using congrArg Complex.re h₃
      by_cases ht : t ∈ S
      · have h2 : (w t).im = 2 := le_antisymm (h₁ ht) hy
        rw [h2, sub_self, hg0, hg₀' 2 le_rfl]
      · have e₂ : (w t).re = g₀ (w t).im := by simpa using congrArg Complex.re (h₂ ht)
        rw [← e₃, e₂]
    rw [← hmap, eventually_map]
    exact h
  -- the amount of the shear
  let χ : ContDiffBump e := ⟨ε / 2, ε, by positivity, by linarith⟩
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.deriv).exists_bound_of_continuous
    ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC e)
  set δ : ℝ → ℝ := fun y => g₀ y - g (y - 2)
  obtain ⟨r₀, hr₀, hball⟩ : ∃ r > (0 : ℝ), ∀ y ∈ ball (2 : ℝ) r,
      ContDiffAt ℝ ∞ δ y ∧ (2 ≤ y → δ y = 0) ∧ C * |δ y| ≤ 1 / 2 := by
    have hWev : ∀ᶠ y in 𝓝 (2 : ℝ), y - 2 ∈ W :=
      (continuous_id.sub continuous_const).continuousAt.eventually
        (hW.mem_nhds (by simpa using hW0))
    have hδs : ∀ᶠ y in 𝓝 (2 : ℝ), ContDiffAt ℝ ∞ δ y := by
      filter_upwards [hg₀, hWev] with y h₁ h₂
      exact h₁.sub ((hg.contDiffAt (hW.mem_nhds h₂)).comp y
        (contDiffAt_id.sub contDiffAt_const))
    have hδ0 : δ 2 = 0 := by simp [δ, hg0, hg₀' 2 le_rfl]
    have hsmall : ∀ᶠ y in 𝓝 (2 : ℝ), C * |δ y| ≤ 1 / 2 :=
      (continuousAt_const.mul hδs.self_of_nhds.continuousAt.abs).eventually
        (ge_mem_nhds (by simp [hδ0]))
    refine Metric.eventually_nhds_iff_ball.1 ?_
    filter_upwards [hδs, hgraph, hsmall] with y h₁ h₂ h₃
    exact ⟨h₁, fun hy => by simp [δ, h₂ hy], h₃⟩
  set r := min (r₀ / 4) (1 / 2)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr2 : 2 * r < r₀ := by linarith [min_le_left (r₀ / 4) (1 / 2)]
  have hr3 : 2 * r ≤ 1 := by linarith [min_le_right (r₀ / 4) (1 / 2)]
  let η : ContDiffBump (2 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  set d : ℝ → ℝ := fun y => η y • δ y
  have hd' : ContDiff ℝ ∞ d := contDiff_bump_smul η.contDiff (isOpen_ball (x := (2 : ℝ)) (ε := r₀))
    (fun y hy => (hball y hy).1.contDiffWithinAt)
    (by rw [η.tsupport_eq]; exact closedBall_subset_ball hr2)
  have hd0 : ∀ y, 2 ≤ y ∨ 2 * r ≤ dist y 2 → d y = 0 := fun y hy => by
    by_cases h : 2 * r ≤ dist y 2
    · simp [d, η.zero_of_le_dist h]
    · have hy2 := hy.resolve_right h
      simp [d, (hball y (lt_trans (not_le.1 h) hr2)).2.1 hy2]
  have hdC : ∀ y, C * |d y| ≤ 1 / 2 := fun y => by
    by_cases h : 2 * r ≤ dist y 2
    · simp [hd0 y (.inr h)]
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC0)
        (hball y (lt_trans (not_le.1 h) hr2)).2.2
      rw [show |d y| = |η y| * |δ y| from abs_mul _ _, abs_of_nonneg η.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) η.le_one
  -- the family of shears
  set c : ℝ × ℝ → ℝ := fun q => Real.smoothTransition q.1 * d q.2
  have hc : ContDiff ℝ ∞ c :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul (hd'.comp contDiff_snd)
  have hcC : ∀ q, C * |c q| ≤ 1 / 2 := fun q => by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hC0) (hdC q.2)
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
  set v : (ℝ × ℝ) × ℝ → ℝ := fun p => c p.1 * χ p.2
  have hv : ContDiff ℝ ∞ v := (hc.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_fibre hv fun p x => by
    have h1 : HasFDerivAt v (c p.1 • (deriv χ p.2 • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) +
        χ p.2 • ((fderiv ℝ c p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) p :=
      ((hc.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul
        (((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
          hasFDerivAt_snd)
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, map_zero, smul_eq_mul,
      mul_zero, add_zero, Real.norm_eq_abs, abs_mul]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |c p.1| * |deriv χ p.2| ≤ |c p.1| * C :=
          mul_le_mul_of_nonneg_left (by simpa using hC p.2) (abs_nonneg _)
      _ ≤ 1 / 2 := by rw [mul_comm]; exact hcC _
  have hΦi : ∀ q, (Φ.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← Φ.apply_symm_apply q, hΦ]
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℂ => ((q.1, q.2.im), q.2.re) :=
    (contDiff_fst.prodMk (imCLM.contDiff.comp contDiff_snd)).prodMk
      (reCLM.contDiff.comp contDiff_snd)
  have hsm : ∀ f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, ContDiff ℝ ∞ f →
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun q : ℝ × ℂ => ((f ((q.1, q.2.im), q.2.re)).2 : ℂ) + q.2.im * I := fun f hf => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((ofRealCLM.contDiff.comp (contDiff_snd.comp (hf.comp hin))).add
      ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul contDiff_const)).contMDiff
  have hzero : ∀ z : ℂ, v ((0, z.im), z.re) = 0 := fun z => by
    simp [v, c, Real.smoothTransition.zero]
  let T : LinkMotion 𝓘(ℝ, ℂ) ℂ :=
    { toFun := fun τ z => ((Φ ((τ, z.im), z.re)).2 : ℂ) + z.im * I
      invFun := fun τ z => ((Φ.symm ((τ, z.im), z.re)).2 : ℂ) + z.im * I
      contMDiff_toFun := hsm _ Φ.contMDiff.contDiff
      contMDiff_invFun := hsm _ Φ.symm.contMDiff.contDiff
      left_inv := fun τ z => by
        refine Complex.ext ?_ (by simp)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, add_im, mul_im,
          sub_zero, add_zero, zero_add, mul_one]
        rw [show ((τ, z.im), (Φ ((τ, z.im), z.re)).2) = Φ ((τ, z.im), z.re) from
          Prod.ext (by rw [hΦ]) rfl, Φ.symm_apply_apply]
      right_inv := fun τ z => by
        refine Complex.ext ?_ (by simp)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, add_im, mul_im,
          sub_zero, add_zero, zero_add, mul_one]
        rw [show ((τ, z.im), (Φ.symm ((τ, z.im), z.re)).2) = Φ.symm ((τ, z.im), z.re) from
          Prod.ext (hΦi ((τ, z.im), z.re)).symm rfl, Φ.apply_symm_apply]
      zero := fun z => by simp [hΦ, hzero, re_add_im]
      boundary := fun τ z hz => absurd hz (𝓘(ℝ, ℂ).isInteriorPoint_iff_not_isBoundaryPoint z |>.1
        BoundarylessManifold.isInteriorPoint) }
  refine ⟨T, Icc (e - ε) (e + ε) ×ℂ Icc (2 - 2 * r) 2, isCompact_Icc.reProdIm isCompact_Icc,
    fun z hz => ?_, fun τ z hz => ?_, fun τ z => by simp [T], ?_⟩
  · obtain ⟨h1, h2⟩ := hz
    exact ⟨abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], h2.2⟩
  · suffices h : v ((τ, z.im), z.re) = 0 by simp [T, hΦ, h, re_add_im]
    rw [mem_reProdIm, not_and_or] at hz
    rcases hz with hz | hz
    · refine mul_eq_zero_of_right _ (χ.zero_of_le_dist ?_)
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      show ε ≤ dist z.re e
      rw [Real.dist_eq, le_abs]
      rcases hz with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (hd0 _ ?_)) _
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with h | h
      · exact .inr (by rw [Real.dist_eq, le_abs]; exact .inr (by linarith))
      · exact .inl h.le
  · have hlim : Tendsto (fun t => (w t).im) (𝓝 t₀) (𝓝 2) := hmap.le
    have hre : Tendsto (fun t => (w t).re) (𝓝 t₀) (𝓝 e) := by
      have := (continuous_re.comp hw.continuous).tendsto t₀
      simpa [hw₀, comp_def] using this
    filter_upwards [hS, hev, hlim.eventually η.eventuallyEq_one,
      hre.eventually χ.eventuallyEq_one] with t h1 h2 h3 h4 ht
    have e2 : (w t).re = g ((w t).im - 2) := by simpa using congrArg Complex.re h2
    simp [T, hΦ, v, c, d, δ, h3, h4, ← e2, hg₀' _ (h1 ht)]

/-- The height of the top of the enlarged half band over `x`. -/
def bulge (η r x : ℝ) : ℝ := 2 + η * Real.smoothTransition ((x ^ 2 - 1) ^ 2 - r)

/-- The top of the enlarged half band is smooth. -/
lemma contDiff_bulge {η r : ℝ} : ContDiff ℝ ∞ (bulge η r) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((((contDiff_id.pow 2).sub contDiff_const)).pow 2).sub contDiff_const)))

/-- The top is at height at least two. -/
lemma two_le_bulge {η r : ℝ} (hη : 0 ≤ η) (x : ℝ) : 2 ≤ bulge η r x :=
  le_add_of_nonneg_right (mul_nonneg hη (Real.smoothTransition.nonneg _))

/-- The top is at height at most `2 + η`. -/
lemma bulge_le {η r : ℝ} (hη : 0 ≤ η) (x : ℝ) : bulge η r x ≤ 2 + η :=
  add_le_add_right (mul_le_of_le_one_right hη (Real.smoothTransition.le_one _)) _

/-- Near the abscissae `±1` the top is at height two. -/
lemma bulge_eq_two {η r x : ℝ} (h : (x ^ 2 - 1) ^ 2 ≤ r) : bulge η r x = 2 := by
  simp [bulge, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- Away from `±1` the top is above height two. -/
lemma two_lt_bulge {η r x : ℝ} (hη : 0 < η) (h : r < (x ^ 2 - 1) ^ 2) : 2 < bulge η r x :=
  lt_add_of_pos_right _ (mul_pos hη (Real.smoothTransition.pos_of_pos (sub_pos.2 h)))

/-- Where the top is above height two the abscissa is away from `±1`. -/
lemma lt_bulge {η r x : ℝ} (h : 2 < bulge η r x) : r ≤ (x ^ 2 - 1) ^ 2 := by
  by_contra hn
  rw [bulge_eq_two (not_le.1 hn).le] at h
  exact lt_irrefl _ h

/-- Coordinates of the half plane in the enlarged half band of width `2 * L` above height `a`. -/
def bandCoords (L η r a : ℝ) (x : ℂ) : ℂ :=
  ⟨L * x.re / √(1 + x.re ^ 2),
    (bulge η r (L * x.re / √(1 + x.re ^ 2)) + x.im * a) / (1 + x.im)⟩

/-- The inverse of `bandCoords`. -/
def bandCoordsInv (L η r a : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re / √(L ^ 2 - z.re ^ 2), (bulge η r z.re - z.im) / (z.im - a)⟩

section Coordinates

variable {L η r a : ℝ}

/-- The coordinates are smooth above height `-1`. -/
lemma contDiffAt_bandCoords {x : ℂ} (hx : -1 < x.im) :
    ContDiffAt ℝ ∞ (bandCoords L η r a) x := by
  have hX : ContDiffAt ℝ ∞ (fun x : ℂ => L * x.re / √(1 + x.re ^ 2)) x :=
    (contDiffAt_const.mul reCLM.contDiff.contDiffAt).div
      ((contDiffAt_const.add (reCLM.contDiff.contDiffAt.pow 2)).sqrt
        (by simp only [reCLM_apply]; positivity))
      (Real.sqrt_pos.2 (by positivity)).ne'
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hX.prodMk
    (((contDiff_bulge.contDiffAt.comp x hX).add
      (imCLM.contDiff.contDiffAt.mul contDiffAt_const)).div
      (contDiffAt_const.add imCLM.contDiff.contDiffAt)
      (by simp only [imCLM_apply]; linarith)))

/-- The inverse coordinates are smooth on the strip above height `a`. -/
lemma contDiffAt_bandCoordsInv {z : ℂ} (hz : |z.re| < L) (ha : a < z.im) :
    ContDiffAt ℝ ∞ (bandCoordsInv L η r a) z := by
  have hpos : 0 < L ^ 2 - z.re ^ 2 := sub_pos.2
    (sq_lt_sq' (abs_lt.1 hz).1 (abs_lt.1 hz).2)
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    ((reCLM.contDiff.contDiffAt.div
      ((contDiffAt_const.sub (reCLM.contDiff.contDiffAt.pow 2)).sqrt (by simpa using hpos.ne'))
      (by simpa using (Real.sqrt_pos.2 hpos).ne')).prodMk
      (((contDiff_bulge.comp reCLM.contDiff).contDiffAt.sub imCLM.contDiff.contDiffAt).div
        (imCLM.contDiff.contDiffAt.sub contDiffAt_const)
        (by simp only [imCLM_apply]; linarith)))

/-- The two components of the coordinates. -/
lemma bandCoords_re_im (x : ℂ) : (bandCoords L η r a x).re = L * x.re / √(1 + x.re ^ 2) ∧
    (bandCoords L η r a x).im =
      (bulge η r (bandCoords L η r a x).re + x.im * a) / (1 + x.im) :=
  ⟨rfl, rfl⟩

/-- The inverse coordinates undo the coordinates. -/
lemma bandCoordsInv_bandCoords (hL : 0 < L) {x : ℂ} (hx : -1 < x.im)
    (ha : ∀ y, a < bulge η r y) : bandCoordsInv L η r a (bandCoords L η r a x) = x := by
  obtain ⟨hre, him⟩ := bandCoords_re_im (L := L) (η := η) (r := r) (a := a) x
  set X := (bandCoords L η r a x).re
  have hs : 0 < √(1 + x.re ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(L ^ 2 - X ^ 2) = L / √(1 + x.re ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq, hre, div_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    · field_simp; ring
    · rw [hre, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg L]
    · positivity
  have h1 : 1 + x.im ≠ 0 := by linarith
  have h2 : bulge η r X - a ≠ 0 := (sub_pos.2 (ha X)).ne'
  apply Complex.ext
  · show X / √(L ^ 2 - X ^ 2) = x.re
    rw [hsq, hre]
    field_simp
  · show (bulge η r X - (bandCoords L η r a x).im) / ((bandCoords L η r a x).im - a) = x.im
    rw [him]
    show (bulge η r X - (bulge η r X + x.im * a) / (1 + x.im)) /
      ((bulge η r X + x.im * a) / (1 + x.im) - a) = x.im
    rw [show (bulge η r X + x.im * a) / (1 + x.im) - a = (bulge η r X - a) / (1 + x.im) by
      field_simp; ring]
    field_simp
    ring

/-- The coordinates undo the inverse coordinates. -/
lemma bandCoords_bandCoordsInv {z : ℂ} (hz : |z.re| < L) (ha : a < z.im)
    (hb : a < bulge η r z.re) : bandCoords L η r a (bandCoordsInv L η r a z) = z := by
  have hL : 0 < L := (abs_nonneg _).trans_lt hz
  have hpos : 0 < L ^ 2 - z.re ^ 2 := sub_pos.2 (sq_lt_sq' (abs_lt.1 hz).1 (abs_lt.1 hz).2)
  obtain ⟨hre, him⟩ := bandCoords_re_im (L := L) (η := η) (r := r) (a := a)
    (bandCoordsInv L η r a z)
  have hp : (bandCoordsInv L η r a z).re = z.re / √(L ^ 2 - z.re ^ 2) := rfl
  have hq : (bandCoordsInv L η r a z).im = (bulge η r z.re - z.im) / (z.im - a) := rfl
  have hX : (bandCoords L η r a (bandCoordsInv L η r a z)).re = z.re := by
    have hsp := Real.sqrt_pos.2 hpos
    have h : √(1 + (z.re / √(L ^ 2 - z.re ^ 2)) ^ 2) = L / √(L ^ 2 - z.re ^ 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow,
        Real.sq_sqrt hpos.le]
      field_simp
      ring
    rw [hre, hp, h]
    field_simp
  refine Complex.ext hX ?_
  rw [him, hX, hq]
  have h1 : z.im - a ≠ 0 := by linarith
  have h2 : bulge η r z.re - a ≠ 0 := by linarith
  rw [show 1 + (bulge η r z.re - z.im) / (z.im - a) = (bulge η r z.re - a) / (z.im - a) by
    field_simp; ring]
  field_simp
  ring

/-- Points below the top are in the open half plane. -/
lemma im_bandCoordsInv_pos {z : ℂ} (ha : a < z.im) (hz : z.im < bulge η r z.re) :
    0 < (bandCoordsInv L η r a z).im := by
  exact div_pos (sub_pos.2 hz) (sub_pos.2 ha)

/-- An arc between the points at height two over `±1` in the enlarged half band is an arc of the
half plane in the coordinates. -/
lemma isHalfPlaneArc_bandCoordsInv {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv w t ≠ 0) (hinj : InjOn w (Icc 0 1))
    (hr : 0 < r) (ha2 : a < 2) (hη : 0 ≤ η)
    (h0 : w 0 = -1 + 2 * I) (h1 : w 1 = 1 + 2 * I)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, |(w t).re| < L ∧ a < (w t).im)
    (hlt : ∀ t ∈ Ioo (0 : ℝ) 1, (w t).im < bulge η r (w t).re)
    (ht0 : (deriv w 0).im ≠ 0) (ht1 : (deriv w 1).im ≠ 0) :
    IsHalfPlaneArc fun t => bandCoordsInv L η r a (w t) := by
  have hab : ∀ y, a < bulge η r y := fun y => ha2.trans_le (two_le_bulge hη y)
  have hL : 0 < L := (abs_nonneg _).trans_lt (hmem 0 (left_mem_Icc.2 zero_le_one)).1
  set U := w ⁻¹' {z : ℂ | |z.re| < L ∧ a < z.im}
  have hU : IsOpen U := ((isOpen_lt continuous_re.abs continuous_const).inter
    (isOpen_lt continuous_const continuous_im)).preimage hw.continuous
  have hsm : ∀ t ∈ U, ContDiffAt ℝ ∞ (fun t => bandCoordsInv L η r a (w t)) t := fun t ht =>
    (contDiffAt_bandCoordsInv ht.1 ht.2).comp t hw.contDiffAt
  have hback : ∀ t ∈ U, bandCoords L η r a (bandCoordsInv L η r a (w t)) = w t := fun t ht =>
    bandCoords_bandCoordsInv ht.1 ht.2 (hab _)
  have hend : ∀ t₀ : ℝ, t₀ ∈ Icc (0 : ℝ) 1 → ((w t₀).re ^ 2 - 1) ^ 2 = 0 → (w t₀).im = 2 →
      (deriv w t₀).im ≠ 0 → (bandCoordsInv L η r a (w t₀)).im = 0 ∧
        (deriv (fun t => bandCoordsInv L η r a (w t)) t₀).im ≠ 0 := by
    intro t₀ ht hx hy hd₀
    refine ⟨by simp [bandCoordsInv, bulge_eq_two (hx.le.trans hr.le), hy], ?_⟩
    have hev : (fun t => (bandCoordsInv L η r a (w t)).im) =ᶠ[𝓝 t₀]
        fun t => (2 - (w t).im) / ((w t).im - a) := by
      filter_upwards [((continuous_re.comp hw.continuous).pow 2 |>.sub continuous_const |>.pow 2
        ).continuousAt.eventually (gt_mem_nhds (show ((w t₀).re ^ 2 - 1) ^ 2 < r by linarith))]
        with t ht'
      have h : ((w t).re ^ 2 - 1) ^ 2 ≤ r := ht'.le
      simp only [bandCoordsInv, bulge_eq_two h]
    have hwd : HasDerivAt (fun t => (w t).im) (deriv w t₀).im t₀ :=
      imCLM.hasFDerivAt.comp_hasDerivAt t₀ (hw.differentiable (by simp) t₀).hasDerivAt
    have h := ((hwd.const_sub 2).div (hwd.sub_const a)
      (by rw [hy]; linarith)).congr_of_eventuallyEq hev
    rw [hy] at h
    have h' := imCLM.hasFDerivAt.comp_hasDerivAt t₀
      ((hsm t₀ (hmem t₀ ht)).differentiableAt (by simp)).hasDerivAt
    have e := h'.unique h
    simp only [imCLM_apply] at e
    rw [e]
    simp only [sub_self, zero_mul, sub_zero, div_ne_zero_iff, neg_mul, neg_ne_zero]
    exact ⟨mul_ne_zero hd₀ (by linarith), pow_ne_zero 2 (by linarith)⟩
  have hz0 := hend 0 (left_mem_Icc.2 zero_le_one) (by simp [h0]) (by simp [h0]) ht0
  have hz1 := hend 1 (right_mem_Icc.2 zero_le_one) (by simp [h1]) (by simp [h1]) ht1
  refine ⟨⟨U, hU, hmem, fun t ht => (hsm t ht).contDiffWithinAt⟩, fun t ht e => hd t ht ?_,
    fun s hs t ht e => hinj hs ht ?_, fun t ht => im_bandCoordsInv_pos
      (hmem t (Ioo_subset_Icc_self ht)).2 (hlt t ht), hz0.1, hz1.1, hz0.2, hz1.2⟩
  · have h := ((hsm t (hmem t ht)).differentiableAt (by simp)).hasDerivAt
    rw [e] at h
    have hgt : -1 < (bandCoordsInv L η r a (w t)).im := by
      have h2 := (hmem t ht).2
      show -1 < (bulge η r (w t).re - (w t).im) / ((w t).im - a)
      rw [lt_div_iff₀ (sub_pos.2 h2)]
      linarith [hab (w t).re]
    have hc := ((contDiffAt_bandCoords (L := L) (η := η) (r := r) (a := a) hgt).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t h
    rw [map_zero] at hc
    exact (hw.differentiable (by simp) t).hasDerivAt.unique (hc.congr_of_eventuallyEq (by
      filter_upwards [hU.mem_nhds (hmem t ht)] with s hs
      exact (hback s hs).symm))
  · rw [← hback s (hmem s hs), ← hback t (hmem t ht)]
    exact congrArg _ e

end Coordinates

/-- An arc in half of a band that is continued beyond its two ends at height two by graphs which
are the sides up to that height is carried onto an arc in the open half with the same ends, which
follows the sides near them, by a motion supported in the half band and in a compact set away
from a closed set that misses the top, except at the ends, and the two outer sides. -/
theorem exists_motion_halfBandArc {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hud : ∀ t ∈ Icc (0 : ℝ) 1, deriv u t ≠ 0) (hvd : ∀ t ∈ Icc (0 : ℝ) 1, deriv v t ≠ 0)
    (hui : InjOn u (Icc 0 1)) (hvi : InjOn v (Icc 0 1))
    (hu0 : u 0 = -1 + 2 * I) (hu1 : u 1 = 1 + 2 * I)
    (hv0 : v 0 = -1 + 2 * I) (hv1 : v 1 = 1 + 2 * I)
    (humem : ∀ t ∈ Icc (0 : ℝ) 1, |(u t).re| ≤ 2 ∧ 0 < (u t).im ∧ (u t).im ≤ 2)
    (hvmem : ∀ t ∈ Ioo (0 : ℝ) 1, |(v t).re| ≤ 2 ∧ 0 < (v t).im ∧ (v t).im < 2)
    (hut0 : (deriv u 0).im ≠ 0) (hut1 : (deriv u 1).im ≠ 0)
    (hvt0 : (deriv v 0).im ≠ 0) (hvt1 : (deriv v 1).im ≠ 0)
    (hvs0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), (v t).re = -1) (hvs1 : ∀ᶠ t in 𝓝[≤] (1 : ℝ), (v t).re = 1)
    {g0 g1 : ℝ → ℝ} (hg0 : ∀ᶠ y in 𝓝 (2 : ℝ), ContDiffAt ℝ ∞ g0 y)
    (hg1 : ∀ᶠ y in 𝓝 (2 : ℝ), ContDiffAt ℝ ∞ g1 y)
    (hg0' : ∀ y ≤ 2, g0 y = -1) (hg1' : ∀ y ≤ 2, g1 y = 1)
    (hug0 : ∀ᶠ t in 𝓝[<] (0 : ℝ), u t = g0 (u t).im + (u t).im * I)
    (hug1 : ∀ᶠ t in 𝓝[>] (1 : ℝ), u t = g1 (u t).im + (u t).im * I)
    {F : Set ℂ} (hF : IsClosed F)
    (hFtop : ∀ z ∈ F, z.im = 2 → |z.re| ≤ 2 → z.re = -1 ∨ z.re = 1)
    (hFside : ∀ z ∈ F, 0 < z.im → z.im ≤ 2 → |z.re| ≠ 2) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K C' : Set ℂ), IsCompact K ∧
      (∀ τ, ∀ z ∉ K, T.toFun τ z = z) ∧ (∀ z ∈ K, 0 < z.im) ∧ IsCompact C' ∧ Disjoint C' F ∧
      K ⊆ {z | |z.re| ≤ 2 ∧ 0 ≤ z.im ∧ z.im ≤ 2} ∪ C' ∧
      T.toFun 1 '' (u '' Icc 0 1) = v '' Icc 0 1 := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- straighten the arc near both ends
  obtain ⟨T₀, K₀, hK₀, hK₀b, hT₀, him₀, hs₀⟩ := exists_motion_endShear hu (t₀ := 0) (e := -1)
    (S := Ici 0) (by simpa using hu0) hut0 (by
      filter_upwards [gt_mem_nhds (zero_lt_one' ℝ)] with t ht h0
      exact (humem t ⟨h0, ht.le⟩).2.2)
    hg0 hg0' (by
      filter_upwards [eventually_nhdsWithin_iff.1 hug0] with t ht hn
      exact ht (show t < 0 from not_le.1 hn)) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨T₁, K₁, hK₁, hK₁b, hT₁, him₁, hs₁⟩ := exists_motion_endShear hu (t₀ := 1) (e := 1)
    (S := Iic 1) (by simpa using hu1) hut1 (by
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht h1
      exact (humem t ⟨ht.le, h1⟩).2.2)
    hg1 hg1' (by
      filter_upwards [eventually_nhdsWithin_iff.1 hug1] with t ht hn
      exact ht (show 1 < t from not_le.1 hn)) (show (0 : ℝ) < 1 / 2 by norm_num)
  set A : LinkMotion 𝓘(ℝ, ℂ) ℂ := T₀.trans T₁
  have hA : ∀ τ, ∀ z ∉ K₀ ∪ K₁, A.toFun τ z = z := fun τ z hz => by
    show T₁.toFun τ (T₀.toFun τ z) = z
    rw [hT₀ τ z fun h => hz (.inl h), hT₁ τ z fun h => hz (.inr h)]
  have himA : ∀ z, (A.toFun 1 z).im = z.im := fun z => (him₁ 1 _).trans (him₀ 1 z)
  have hbox : ∀ z ∈ K₀ ∪ K₁, |z.re| ≤ 2 ∧ 0 < z.im ∧ z.im ≤ 2 := by
    rintro z (h | h)
    · obtain ⟨h1, h2, h3⟩ := hK₀b z h
      exact ⟨by rw [abs_le] at h1 ⊢; constructor <;> linarith, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := hK₁b z h
      exact ⟨by rw [abs_le] at h1 ⊢; constructor <;> linarith, h2, h3⟩
  set u₁ : ℝ → ℂ := fun t => A.toFun 1 (u t)
  have hu₁ : ContDiff ℝ ∞ u₁ := (A.contMDiff_toFun_apply 1).contDiff.comp hu
  have hu₁i : InjOn u₁ (Icc 0 1) := fun s hs t ht e =>
    hui hs ht (LeftInverse.injective (A.left_inv 1) e)
  have hu₁d : ∀ t ∈ Icc (0 : ℝ) 1, deriv u₁ t ≠ 0 := fun t ht e => by
    have h := ((A.contMDiff_invFun_apply 1).contDiff.differentiable (by simp) (u₁ t)
      ).hasFDerivAt.comp_hasDerivAt t (hu₁.differentiable (by simp) t).hasDerivAt
    rw [e, map_zero] at h
    exact hud t ht ((hu.differentiable (by simp) t).hasDerivAt.unique
      (h.congr_of_eventuallyEq (Eventually.of_forall fun s => (A.left_inv 1 (u s)).symm)))
  have hu₁t : ∀ t, (deriv u₁ t).im = (deriv u t).im := fun t => by
    refine (imCLM.hasFDerivAt.comp_hasDerivAt t
      (hu₁.differentiable (by simp) t).hasDerivAt).unique ?_
    exact (imCLM.hasFDerivAt.comp_hasDerivAt t
      (hu.differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun s => himA (u s))
  have hu₁m : ∀ t ∈ Icc (0 : ℝ) 1, |(u₁ t).re| ≤ 2 ∧ 0 < (u₁ t).im ∧ (u₁ t).im ≤ 2 := by
    intro t ht
    obtain ⟨hx, hy⟩ := humem t ht
    refine ⟨?_, by rwa [himA]⟩
    by_cases h : u₁ t ∈ K₀ ∪ K₁
    · exact (hbox _ h).1
    · rwa [show u₁ t = u t from LeftInverse.injective (A.left_inv 1) (hA 1 _ h)]
  have hu₁0 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ici 0 → (u₁ t).re = -1 := by
    filter_upwards [hs₀] with t ht h0
    have h : T₀.toFun 1 (u t) ∉ K₁ := fun h => by
      have := (hK₁b _ h).1
      rw [ht h0, abs_le] at this
      linarith
    show (T₁.toFun 1 (T₀.toFun 1 (u t))).re = -1
    rw [hT₁ 1 _ h, ht h0]
  have hu₁1 : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Iic 1 → (u₁ t).re = 1 := by
    filter_upwards [hs₁, ((continuous_re.comp hu.continuous).tendsto 1).eventually
      (lt_mem_nhds (show (0 : ℝ) < (u 1).re by simp [hu1]))] with t ht hre h1
    have h : u t ∉ K₀ := fun h => by
      have := (hK₀b _ h).1
      rw [abs_le] at this
      simp only [comp_apply] at hre
      linarith
    show (T₁.toFun 1 (T₀.toFun 1 (u t))).re = 1
    rw [hT₀ 1 _ h, ht h1]
  have hu₁e0 : u₁ 0 = -1 + 2 * I := Complex.ext
    (by simpa using hu₁0.self_of_nhds self_mem_Ici) (by simp [u₁, himA, hu0])
  have hu₁e1 : u₁ 1 = 1 + 2 * I := Complex.ext
    (by simpa using hu₁1.self_of_nhds self_mem_Iic) (by simp [u₁, himA, hu1])
  -- below a height and off the feet of the bulge
  obtain ⟨a, ha0, ha2, hau, hav⟩ : ∃ a, 0 < a ∧ a < 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, a < (u₁ t).im) ∧ ∀ t ∈ Icc (0 : ℝ) 1, a < (v t).im := by
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (v t).im := fun t ht => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      exacts [by simp [hv0], by simp [hv1], (hvmem t h).2.1]
    obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, I0⟩
      (((continuous_im.comp hu₁.continuous).min
        (continuous_im.comp hv.continuous)).continuousOn (s := Icc 0 1))
    have hm : 0 < min (u₁ s).im (v s).im := lt_min (hu₁m s hs).2.1 (hpos s hs)
    refine ⟨min (u₁ s).im (v s).im / 2, half_pos hm, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := (min_le_left (u₁ s).im (v s).im).trans (hu₁m s hs).2.2
      linarith
    all_goals
      have h : min (u₁ s).im (v s).im ≤ min (u₁ t).im (v t).im := hmin ht
      have := min_le_left (u₁ t).im (v t).im
      have := min_le_right (u₁ t).im (v t).im
      linarith
  obtain ⟨r, hr, htouch⟩ : ∃ r > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1, (u₁ t).im = 2 →
      r < ((u₁ t).re ^ 2 - 1) ^ 2 := by
    have hwd : ∀ t : ℝ, HasDerivAt (fun t => (u₁ t).im) (deriv u₁ t).im t := fun t =>
      imCLM.hasFDerivAt.comp_hasDerivAt t (hu₁.differentiable (by simp) t).hasDerivAt
    have hn0 := eventually_nhdsWithin_iff.1
      ((hwd 0).eventually_ne (c := (2 : ℝ)) (by rw [hu₁t]; exact hut0))
    have hn1 := eventually_nhdsWithin_iff.1
      ((hwd 1).eventually_ne (c := (2 : ℝ)) (by rw [hu₁t]; exact hut1))
    obtain ⟨δ₀, hδ₀, hb0⟩ := Metric.eventually_nhds_iff.1 hn0
    obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.eventually_nhds_iff.1 hn1
    set B := Icc δ₀ (1 - δ₁) ∩ {t | (u₁ t).im = 2} ∩ Icc 0 1
    have hB : IsCompact B := (isCompact_Icc.inter_right
      (isClosed_eq (continuous_im.comp hu₁.continuous) continuous_const)).inter_right isClosed_Icc
    have hfar : ∀ t ∈ Ioo (0 : ℝ) 1, (u₁ t).im = 2 → t ∈ B := fun t ht h2 =>
      ⟨⟨⟨not_lt.1 fun h => hb0 (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht.1]) ht.1.ne' h2,
        not_lt.1 fun h => hb1 (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
                                  linarith) ht.2.ne h2⟩, h2⟩, Ioo_subset_Icc_self ht⟩
    have hpos : ∀ t ∈ B, 0 < ((u₁ t).re ^ 2 - 1) ^ 2 := by
      rintro t ⟨⟨⟨h0, h1⟩, h2 : (u₁ t).im = 2⟩, ht⟩
      refine lt_of_le_of_ne (sq_nonneg _) fun e => ?_
      rcases sq_eq_one_iff.1 (sub_eq_zero.1 (sq_eq_zero_iff.1 e.symm)) with hx | hx
      · have := hu₁i ht I1 (Complex.ext (by simp [hx, hu₁e1]) (by simp [h2, hu₁e1]))
        linarith
      · have := hu₁i ht I0 (Complex.ext (by simp [hx, hu₁e0]) (by simp [h2, hu₁e0]))
        linarith
    rcases B.eq_empty_or_nonempty with hBe | hBn
    · exact ⟨1, one_pos, fun t ht h2 => absurd (hfar t ht h2) (by simp [hBe])⟩
    · obtain ⟨s, hs, hmin⟩ := hB.exists_isMinOn hBn
        ((((continuous_re.comp hu₁.continuous).pow 2).sub continuous_const).pow 2).continuousOn
      exact ⟨_, half_pos (hpos s hs), fun t ht h2 =>
        lt_of_lt_of_le (half_lt_self (hpos s hs)) (hmin (hfar t ht h2))⟩
  -- room next to the boundary
  set P : Set ℂ := ({-2, 2} : Set ℝ) ×ℂ Icc a 2 ∪
    ((Icc (-2) 2 ∩ {x : ℝ | r ≤ (x ^ 2 - 1) ^ 2}) ×ℂ {2})
  have hP : IsCompact P := (((toFinite ({-2, 2} : Set ℝ)).isCompact).reProdIm isCompact_Icc).union
    ((isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).reProdIm
      isCompact_singleton)
  have hPF : P ⊆ Fᶜ := by
    rintro z (⟨hx, hy⟩ | ⟨⟨hx, hxr⟩, hy⟩) hz
    · refine hFside z hz (ha0.trans_le hy.1) hy.2 ?_
      rcases hx with hx | hx <;> simp [show z.re = _ from hx]
    · have hxr' : r ≤ (z.re ^ 2 - 1) ^ 2 := hxr
      rcases hFtop z hz hy (abs_le.2 hx) with h | h <;>
        · rw [h] at hxr'; norm_num at hxr'; linarith
  obtain ⟨δ, hδ, hδF⟩ := hP.exists_cthickening_subset_open hF.isOpen_compl hPF
  set η := δ / 2
  have hη : 0 < η := half_pos hδ
  set L := 2 + η
  have hL : 0 < L := by positivity
  have hab : ∀ y, a < bulge η r y := fun y => ha2.trans_le (two_le_bulge hη.le y)
  -- both arcs in the coordinates
  set f := bandCoords L η r a
  set f' := bandCoordsInv L η r a
  have hmemu : ∀ t ∈ Icc (0 : ℝ) 1, |(u₁ t).re| < L ∧ a < (u₁ t).im := fun t ht =>
    ⟨(hu₁m t ht).1.trans_lt (lt_add_of_pos_right 2 hη), hau t ht⟩
  have hmemv : ∀ t ∈ Icc (0 : ℝ) 1, |(v t).re| < L ∧ a < (v t).im := fun t ht => by
    refine ⟨lt_of_le_of_lt ?_ (lt_add_of_pos_right 2 hη), hav t ht⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    exacts [by simp [hv0], by simp [hv1], (hvmem t h).1]
  have hUarc : IsHalfPlaneArc fun t => f' (u₁ t) := isHalfPlaneArc_bandCoordsInv hu₁ hu₁d hu₁i hr
    ha2 hη.le hu₁e0 hu₁e1 hmemu (fun t ht => by
      rcases (hu₁m t (Ioo_subset_Icc_self ht)).2.2.lt_or_eq with h | h
      · exact h.trans_le (two_le_bulge hη.le _)
      · exact h.trans_lt (two_lt_bulge hη (htouch t ht h)))
    (by rw [hu₁t]; exact hut0) (by rw [hu₁t]; exact hut1)
  have hVarc : IsHalfPlaneArc fun t => f' (v t) := isHalfPlaneArc_bandCoordsInv hv hvd hvi hr
    ha2 hη.le hv0 hv1 hmemv (fun t ht => (hvmem t ht).2.2.trans_le (two_le_bulge hη.le _))
    hvt0 hvt1
  -- near the ends both follow the sides
  have hnear0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), v t ∈ u₁ '' Icc 0 1 := by
    obtain ⟨d, hd, hd'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (eventually_nhdsWithin_iff.2 hu₁0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), (u₁ t).re = -1)
    set b := min d (1 / 2)
    have hb : b ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min hd (by norm_num), (min_le_right d (1 / 2)).trans_lt (by norm_num)⟩
    have hlow : (u₁ b).im < 2 := by
      refine lt_of_le_of_ne (hu₁m b (Ioo_subset_Icc_self hb)).2.2 fun e => ?_
      have h := htouch b hb e
      rw [hd' ⟨hb.1.le, min_le_left _ _⟩] at h
      norm_num at h
      linarith
    filter_upwards [hvs0, nhdsWithin_le_nhds (((continuous_im.comp hv.continuous).tendsto 0
      ).eventually (lt_mem_nhds (show (u₁ b).im < (v 0).im by simpa [hv0] using hlow))),
      Ico_mem_nhdsGE (zero_lt_one' ℝ)] with t h1 h2 h3
    have hle : (v t).im ≤ (u₁ 0).im := by
      rcases h3.1.eq_or_lt with rfl | h
      · simp [hv0, hu₁e0]
      · simpa [hu₁e0] using (hvmem t ⟨h, h3.2⟩).2.2.le
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc' hb.1.le
      (continuous_im.comp hu₁.continuous).continuousOn
      (show (v t).im ∈ Icc (u₁ b).im (u₁ 0).im from ⟨h2.le, hle⟩)
    exact ⟨s, ⟨hs.1, hs.2.trans hb.2.le⟩,
      Complex.ext ((hd' ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).trans h1.symm) hst⟩
  have hnear1 : ∀ᶠ t in 𝓝[≤] (1 : ℝ), v t ∈ u₁ '' Icc 0 1 := by
    obtain ⟨d, hd, hd'⟩ := mem_nhdsLE_iff_exists_Icc_subset.1
      (eventually_nhdsWithin_iff.2 hu₁1 : ∀ᶠ t in 𝓝[≤] (1 : ℝ), (u₁ t).re = 1)
    set b := max d (1 / 2)
    have hb : b ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right d (1 / 2)), max_lt hd (by norm_num)⟩
    have hlow : (u₁ b).im < 2 := by
      refine lt_of_le_of_ne (hu₁m b (Ioo_subset_Icc_self hb)).2.2 fun e => ?_
      have h := htouch b hb e
      rw [hd' ⟨le_max_left _ _, hb.2.le⟩] at h
      norm_num at h
      linarith
    filter_upwards [hvs1, nhdsWithin_le_nhds (((continuous_im.comp hv.continuous).tendsto 1
      ).eventually (lt_mem_nhds (show (u₁ b).im < (v 1).im by simpa [hv1] using hlow))),
      Ioc_mem_nhdsLE (zero_lt_one' ℝ)] with t h1 h2 h3
    have hle : (v t).im ≤ (u₁ 1).im := by
      rcases h3.2.eq_or_lt with rfl | h
      · simp [hv1, hu₁e1]
      · simpa [hu₁e1] using (hvmem t ⟨h3.1, h⟩).2.2.le
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hb.2.le
      (continuous_im.comp hu₁.continuous).continuousOn
      (show (v t).im ∈ Icc (u₁ b).im (u₁ 1).im from ⟨h2.le, hle⟩)
    exact ⟨s, ⟨hb.1.le.trans hs.1, hs.2⟩,
      Complex.ext ((hd' ⟨(le_max_left _ _).trans hs.1, hs.2⟩).trans h1.symm) hst⟩
  -- the motion in the coordinates
  obtain ⟨T, K, hK, hKH, hfix, hT⟩ := exists_motion_halfPlaneArcs 1
    (fun _ t => f' (u₁ t)) (fun _ t => f' (v t)) (fun _ => hUarc) (fun _ => hVarc)
    Subsingleton.pairwise Subsingleton.pairwise
    (fun _ => by simp only [hv0, hu₁e0]) (fun _ => by simp only [hv1, hu₁e1])
    (fun _ => hnear0.mono fun t ⟨s, hs, e⟩ => ⟨s, hs, congrArg f' e⟩)
    (fun _ => hnear1.mono fun t ⟨s, hs, e⟩ => ⟨s, hs, congrArg f' e⟩)
  set V : Set ℂ := {z | |z.re| < L ∧ a < z.im ∧ z.im < bulge η r z.re}
  have hV : IsOpen V := (isOpen_lt continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_im (contDiff_bulge.continuous.comp continuous_re)))
  have hfV : MapsTo f upperHalfSet V := fun x hx => by
    have hx : 0 < x.im := hx
    obtain ⟨hre, him⟩ := bandCoords_re_im (L := L) (η := η) (r := r) (a := a) x
    refine ⟨?_, ?_, ?_⟩
    · show |(f x).re| < L
      rw [hre, abs_div, abs_mul, abs_of_pos hL, abs_of_pos (Real.sqrt_pos.2 (by positivity)),
        div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
      refine mul_lt_mul_of_pos_left ?_ hL
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    · rw [him, lt_div_iff₀ (by linarith)]
      linarith [hab (f x).re]
    · rw [him, div_lt_iff₀ (by linarith)]
      nlinarith [hab (f x).re]
  obtain ⟨T', hT'fix, hT'⟩ := exists_motion_conj isOpen_upperHalfSet hV (e := f) (e' := f')
    (fun x hx => (contDiffAt_bandCoords (by linarith [show 0 < x.im from hx])).contDiffWithinAt)
    (fun z hz => (contDiffAt_bandCoordsInv hz.1 hz.2.1).contDiffWithinAt) hfV
    (fun z hz => im_bandCoordsInv_pos hz.2.1 hz.2.2)
    (fun x hx => bandCoordsInv_bandCoords hL (by linarith [show 0 < x.im from hx]) hab)
    (fun z hz => bandCoords_bandCoordsInv hz.1 hz.2.1 (hab _)) T hK hKH hfix
  have hfK : IsCompact (f '' K) := hK.image_of_continuousOn fun x hx =>
    (contDiffAt_bandCoords (by linarith [show 0 < x.im from hKH hx])).continuousAt
      |>.continuousWithinAt
  have hKV : f '' K ⊆ V := (hfV.mono_left hKH).image_subset
  have hcomm : ∀ x : ℂ, 0 ≤ x.im → T'.toFun 1 (f x) = f (T.toFun 1 x) := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact hT' 1 x h
    · rw [hT'fix, hfix 1 x fun hk => (show 0 < x.im from hKH hk).ne h]
      intro hk
      have := (hKV hk).2.2
      rw [(bandCoords_re_im (L := L) (η := η) (r := r) (a := a) x).2, ← h] at this
      simp at this
      exact lt_irrefl _ this
  have himg : ∀ w : ℝ → ℂ, (∀ t ∈ Icc (0 : ℝ) 1, |(w t).re| < L ∧ a < (w t).im) →
      f '' ((fun t => f' (w t)) '' Icc 0 1) = w '' Icc 0 1 := fun w hw => by
    rw [image_image]
    exact image_congr fun t ht => bandCoords_bandCoordsInv (hw t ht).1 (hw t ht).2 (hab _)
  refine ⟨A.trans T', K₀ ∪ K₁ ∪ f '' K,
    f '' K ∩ {z | 2 ≤ |z.re| ∨ 2 ≤ z.im}, (hK₀.union hK₁).union hfK, fun τ z hz => ?_,
    fun z hz => ?_, hfK.inter_right ((isClosed_le continuous_const continuous_re.abs).union
      (isClosed_le continuous_const continuous_im)), ?_, fun z hz => ?_, ?_⟩
  · show T'.toFun τ (A.toFun τ z) = z
    rw [hA τ z fun h => hz (.inl h), hT'fix τ z fun h => hz (.inr h)]
  · rcases hz with h | h
    exacts [(hbox z h).2.1, ha0.trans (hKV h).2.1]
  · refine disjoint_left.2 fun z hz => hδF ?_
    obtain ⟨hzK, hzb⟩ := hz
    obtain ⟨hx, hy, hy'⟩ := hKV hzK
    have htop : z.im < 2 + η := hy'.trans_le (bulge_le hη.le _)
    have h2η : 2 * η = δ := mul_div_cancel₀ _ two_ne_zero
    have habs := abs_nonneg z.re
    by_cases h : 2 ≤ |z.re|
    · refine Metric.mem_cthickening_of_dist_le z
        (⟨if 0 ≤ z.re then 2 else -2, min z.im 2⟩ : ℂ) δ P
        (.inl ⟨by split_ifs <;> simp, le_min hy.le ha2.le, min_le_right _ _⟩) ?_
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : |z.re - (if 0 ≤ z.re then 2 else -2)| ≤ η := by
        split_ifs with hs
        · rw [abs_of_nonneg hs] at h hx
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · rw [abs_of_neg (not_le.1 hs)] at h hx
          exact abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : |z.im - min z.im 2| ≤ η := by
        rcases le_total z.im 2 with h | h
        · simp [h, hη.le]
        · rw [min_eq_right h]; exact abs_le.2 ⟨by linarith, by linarith⟩
      simp only [sub_re, sub_im]
      linarith
    · have hi : 2 ≤ z.im := hzb.resolve_left h
      refine Metric.mem_cthickening_of_dist_le z (⟨z.re, 2⟩ : ℂ) δ P
        (.inr ⟨⟨abs_le.1 (not_le.1 h).le, lt_bulge (hi.trans_lt hy')⟩, rfl⟩) ?_
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, sub_im, sub_self, abs_zero, zero_add]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rcases hz with h | h
    · exact .inl ⟨(hbox z h).1, (hbox z h).2.1.le, (hbox z h).2.2⟩
    · by_cases hb : 2 ≤ |z.re| ∨ 2 ≤ z.im
      · exact .inr ⟨h, hb⟩
      · obtain ⟨h1, h2⟩ := not_or.1 hb
        exact .inl ⟨(not_le.1 h1).le, (ha0.trans (hKV h).2.1).le, (not_le.1 h2).le⟩
  · show (fun z => T'.toFun 1 (A.toFun 1 z)) '' (u '' Icc 0 1) = _
    rw [image_image, ← image_image (T'.toFun 1) u₁, ← himg u₁ hmemu, ← himg v hmemv, image_image]
    have hnn : ∀ x ∈ (fun t => f' (u₁ t)) '' Icc 0 1, 0 ≤ x.im := by
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      exacts [hUarc.im_zero.ge, hUarc.im_one.ge, (hUarc.im_pos t h).le]
    rw [image_congr fun x hx => hcomm x (hnn x hx), ← image_image f (T.toFun 1), hT 0]

end Canon.PlaneCurves

end
