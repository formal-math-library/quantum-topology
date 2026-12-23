/-
Curves in the plane which differ by the birth of a bigon and by the jump over a double point.
-/
import Canon.Lemmas.Surface.RadialPicture

/-!
# A bigon and a flipped triangle

In logarithmic polar coordinates a curve is the graph of a level. The two circles at the levels
`0` and `1 / 2` are disjoint; pushing the first one up to the level `1` near `-1` makes a bigon
with the second. The graphs of `Im z` and of `-Im z` cross at `-1` at the level `0`; a third
curve at the level `1 / 2` swings down to `-1 / 2` near `-1` and so jumps over that crossing.

## Main results

* `ClosedCurve.generic_bigonBefore`, `ClosedCurve.generic_bigonAfter`,
  `ClosedCurve.generic_tripleBefore`, `ClosedCurve.generic_tripleAfter`: the curves are immersions
  in general position.
* `ClosedCurve.bigonArcs_before`, `ClosedCurve.ncard_bigonArcs_after`: the two pictures of a
  bigon move.
* `ClosedCurve.tripleArcsBefore`, `ClosedCurve.tripleArcsAfter`: the two pictures of a jump
  over a double point.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace ClosedCurve

/-! ### The height of a bump around `-1` -/

/-- The argument of the bump at real part `x`: negative for `x > -1 / 4`, equal to `1` at `-1`. -/
def bumpArg (x : ℝ) : ℝ :=
  (-4 * x - 1) / 3

/-- The parameter of the bump at `sidePoint q`. -/
theorem bumpArg_re_sidePoint (q : ℝ) :
    bumpArg (sidePoint q : ℂ).re = (3 - 5 * q ^ 2) / (3 * (q ^ 2 + 1)) := by
  have : 0 < q ^ 2 + 1 := by positivity
  rw [bumpArg, re_sidePoint]
  field_simp
  ring

/-- Where the bump is switched on, the point is `sidePoint q` for some `|q| ≤ 4 / 5`. -/
theorem exists_sidePoint_eq_of_bumpArg_pos {z : Circle} (h : 0 < bumpArg (z : ℂ).re) :
    ∃ q, |q| ≤ 4 / 5 ∧ sidePoint q = z := by
  have hx : (z : ℂ).re < -1 / 4 := by rw [bumpArg] at h; linarith
  refine ⟨(z : ℂ).im / (1 - (z : ℂ).re), ?_, sidePoint_im_div (by linarith)⟩
  have hd : 0 < 1 - (z : ℂ).re := by linarith
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have := re_sq_add_im_sq z
  constructor <;> nlinarith

/-- The bump is switched off at the ends `|q| = 4 / 5`. -/
theorem bumpArg_neg_of_abs_eq {q : ℝ} (h : |q| = 4 / 5) :
    bumpArg (sidePoint q : ℂ).re < 0 := by
  have h2 : q ^ 2 = 16 / 25 := by rw [← sq_abs, h]; norm_num
  rw [bumpArg_re_sidePoint, h2]
  norm_num

/-- The parameter of the bump grows as the parameter `q` approaches `0`. -/
theorem bumpArg_re_sidePoint_lt {p q : ℝ} (h : q ^ 2 < p ^ 2) :
    bumpArg (sidePoint p : ℂ).re < bumpArg (sidePoint q : ℂ).re := by
  rw [bumpArg_re_sidePoint, bumpArg_re_sidePoint, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The smooth step is `1 / 2` at `1 / 2`. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  unfold Real.smoothTransition
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

/-- The smooth step is at least `1 / 2` from `1 / 2` on. -/
theorem half_le_smoothTransition {u : ℝ} (h : 1 / 2 ≤ u) : 1 / 2 ≤ Real.smoothTransition u :=
  smoothTransition_half.ge.trans (Real.smoothTransition.monotone h)

/-- The height of the bump: `u ψ u` for the smooth step `ψ`. -/
def bump (u : ℝ) : ℝ :=
  u * Real.smoothTransition u

/-- The height of the bump vanishes for nonpositive parameters. -/
theorem bump_of_nonpos {u : ℝ} (h : u ≤ 0) : bump u = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- The height of the bump is never negative. -/
theorem bump_nonneg (u : ℝ) : 0 ≤ bump u := by
  rcases le_or_gt u 0 with h | h
  · rw [bump_of_nonpos h]
  · exact mul_nonneg h.le (Real.smoothTransition.nonneg u)

/-- The height of the bump is at most the parameter, when that is not negative. -/
theorem bump_le {u : ℝ} (h : 0 ≤ u) : bump u ≤ u :=
  mul_le_of_le_one_right h (Real.smoothTransition.le_one u)

/-- The height of the bump increases strictly for positive parameters. -/
theorem bump_lt {u v : ℝ} (hu : 0 < u) (h : u < v) : bump u < bump v :=
  mul_lt_mul h (Real.smoothTransition.monotone h.le) (Real.smoothTransition.pos_of_pos hu)
    (hu.trans h).le

/-- The height of the bump has a positive derivative at a positive parameter. -/
theorem exists_hasDerivAt_bump {u : ℝ} (hu : 0 < u) : ∃ d, 0 < d ∧ HasDerivAt bump d u := by
  have hd := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero u
  refine ⟨1 * Real.smoothTransition u + u * deriv Real.smoothTransition u,
    add_pos_of_pos_of_nonneg (mul_pos one_pos (Real.smoothTransition.pos_of_pos hu))
      (mul_nonneg hu.le Real.smoothTransition.monotone.deriv_nonneg),
    (hasDerivAt_id u).mul hd.hasDerivAt⟩

/-! ### The levels -/

/-- The derivative along the circle of a function of the real part. -/
theorem fderiv_comp_re {φ : ℝ → ℝ} {d : ℝ} {w v : ℂ} (h : HasDerivAt φ d w.re) :
    fderiv ℝ (fun z : ℂ => φ z.re) w v = d * v.re := by
  have h' : HasFDerivAt (fun z : ℂ => φ z.re) (d • Complex.reCLM) w :=
    h.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
  rw [h'.fderiv]
  rfl

/-- The derivative along the circle of the imaginary part. -/
theorem fderiv_im_apply (w v : ℂ) : fderiv ℝ (fun z : ℂ => z.im) w v = v.im := by
  rw [show (fun z : ℂ => z.im) = Complex.imCLM from rfl, Complex.imCLM.fderiv]
  rfl

/-- The level of the pushed circle: `0` off a neighbourhood of `-1`, and `1` at `-1`. -/
def pushedLevel (z : ℂ) : ℝ :=
  bump (bumpArg z.re)

/-- The level of the pushed circle is smooth. -/
theorem contDiff_pushedLevel : ContDiff ℝ ∞ pushedLevel := by
  have h : ContDiff ℝ ∞ fun z : ℂ => bumpArg z.re :=
    ((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const).div_const 3
  exact h.mul (Real.smoothTransition.contDiff.comp h)

/-! ### The bigon -/

/-- The levels of the two disjoint circles. -/
def bigonLevelsBefore : Fin 2 → ℂ → ℝ :=
  ![fun _ => 0, fun _ => 1 / 2]

/-- The levels after the first circle is pushed across the second. -/
def bigonLevelsAfter : Fin 2 → ℂ → ℝ :=
  ![pushedLevel, fun _ => 1 / 2]

/-- The levels of the disjoint circles are smooth. -/
theorem contDiff_bigonLevelsBefore : ∀ k, ContDiff ℝ ∞ (bigonLevelsBefore k) :=
  Fin.forall_fin_two.2 ⟨contDiff_const, contDiff_const⟩

/-- The levels after the push are smooth. -/
theorem contDiff_bigonLevelsAfter : ∀ k, ContDiff ℝ ∞ (bigonLevelsAfter k) :=
  Fin.forall_fin_two.2 ⟨contDiff_pushedLevel, contDiff_const⟩

/-- Two disjoint circles in the plane. -/
def bigonBefore : Circle ⊕ Circle → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (radialCurve (bigonLevelsBefore 0) (contDiff_bigonLevelsBefore 0))
    (radialCurve (bigonLevelsBefore 1) (contDiff_bigonLevelsBefore 1))

/-- The two circles, the first pushed across the second. -/
def bigonAfter : Circle ⊕ Circle → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (radialCurve (bigonLevelsAfter 0) (contDiff_bigonLevelsAfter 0))
    (radialCurve (bigonLevelsAfter 1) (contDiff_bigonLevelsAfter 1))

/-- Where the pushed circle meets the second one, the push is on and the point is not real. -/
theorem pushedLevel_eq_half {z : Circle} (h : pushedLevel z = 1 / 2) :
    0 < bumpArg (z : ℂ).re ∧ (z : ℂ).im ≠ 0 := by
  have hu : 0 < bumpArg (z : ℂ).re := by
    by_contra hc
    rw [pushedLevel, bump_of_nonpos (not_lt.1 hc)] at h
    norm_num at h
  refine ⟨hu, fun hy => ?_⟩
  have hs := re_sq_add_im_sq z
  rw [hy] at hs
  have hx : (z : ℂ).re = -1 := by
    rcases mul_eq_zero.1 (show ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 by linear_combination hs)
      with h1 | h1
    · exfalso
      rw [sub_eq_zero.1 h1] at hu
      norm_num [bumpArg] at hu
    · linarith
  norm_num [pushedLevel, hx, bumpArg, bump] at h

/-- The two disjoint circles are in general position. -/
theorem generic_bigonBefore :
    ContMDiff (𝓡 1) (𝓡 2) ∞ bigonBefore ∧
    (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) bigonBefore x)) ∧
    (∀ x y, x ≠ y → bigonBefore x = bigonBefore y →
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) bigonBefore x).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) bigonBefore y).toLinearMap = ⊤) ∧
    ∀ p, (bigonBefore ⁻¹' {p}).encard ≤ 2 :=
  generic_sumElim (generic_radialCurve _) (generic_radialCurve _) (injective_radialCurve _)
    (fun _ _ _ h h' => injective_radialCurve _ (h.symm.trans h'))
    fun _ _ h => absurd ((radialCurve_eq_iff _ _ _ _).1 h).2 (by norm_num [bigonLevelsBefore])

/-- The circles after the push are in general position. -/
theorem generic_bigonAfter :
    ContMDiff (𝓡 1) (𝓡 2) ∞ bigonAfter ∧
    (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) bigonAfter x)) ∧
    (∀ x y, x ≠ y → bigonAfter x = bigonAfter y →
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) bigonAfter x).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) bigonAfter y).toLinearMap = ⊤) ∧
    ∀ p, (bigonAfter ⁻¹' {p}).encard ≤ 2 := by
  refine generic_sumElim (generic_radialCurve _) (generic_radialCurve _) (injective_radialCurve _)
    (fun _ _ _ h h' => injective_radialCurve _ (h.symm.trans h')) fun x y h => ?_
  obtain ⟨rfl, hx⟩ := (radialCurve_eq_iff _ _ _ _).1 h
  have hx' : pushedLevel x = 1 / 2 := hx
  obtain ⟨hu, hy⟩ := pushedLevel_eq_half hx'
  obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_bump hu
  have hφ : HasDerivAt (fun t => bump (bumpArg t)) (d * (-4 * 1 / 3)) (x : ℂ).re :=
    hder.comp _ ((((hasDerivAt_id _).const_mul (-4 : ℝ)).sub_const 1).div_const 3)
  refine transverse_radialCurve _ _ ?_
  change fderiv ℝ (fun z : ℂ => bump (bumpArg z.re)) _ _ ≠ fderiv ℝ (fun _ : ℂ => (1 / 2 : ℝ)) _ _
  rw [fderiv_comp_re hφ]
  simp [hd.ne', hy]

/-- The half width of both arcs of the bigon pictures, in the parameter of `sidePoint`. -/
def bigonWidth : Fin 2 → ℝ :=
  ![4 / 5, 4 / 5]

/-- The radius of the disc of the bigon pictures. -/
def bigonRadius : ℝ :=
  Real.sqrt (281 / 400)

/-- The half widths are positive. -/
theorem bigonWidth_pos : ∀ k, 0 < bigonWidth k :=
  Fin.forall_fin_two.2 ⟨by norm_num [bigonWidth], by norm_num [bigonWidth]⟩

/-- The radius is positive. -/
theorem bigonRadius_pos : 0 < bigonRadius :=
  Real.sqrt_pos.2 (by norm_num)

/-- The picture of two arcs which do not meet. -/
def bigonArcsBefore : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  radialPicture (1 / 4) bigonRadius bigonLevelsBefore bigonWidth

/-- The picture of two arcs which bound a bigon. -/
def bigonArcsAfter : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  radialPicture (1 / 4) bigonRadius bigonLevelsAfter bigonWidth

/-- The arcs before the push do not meet each other. -/
theorem bigonArcs_before :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      bigonArcsBefore 0 st.1 = bigonArcsBefore 1 st.2 ∧
      ((0 : Fin 2) = 1 → st.1 ≠ st.2)} = ∅ := by
  rw [bigonArcsBefore, crossings_radialPicture bigonRadius_pos.ne' bigonWidth_pos (by decide),
    image_eq_empty]
  exact eq_empty_of_forall_notMem fun q h => by norm_num [meets, bigonLevelsBefore] at h

/-- The arcs after the push meet exactly twice. -/
theorem ncard_bigonArcs_after :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      bigonArcsAfter 0 st.1 = bigonArcsAfter 1 st.2 ∧
      ((0 : Fin 2) = 1 → st.1 ≠ st.2)}.ncard = 2 := by
  rw [bigonArcsAfter, ncard_crossings_radialPicture bigonRadius_pos.ne' bigonWidth_pos (by decide)]
  let G : ℝ → ℝ := fun q => pushedLevel (sidePoint q)
  have hG : Continuous G := contDiff_pushedLevel.continuous.comp
    (continuous_subtype_val.comp contMDiff_sidePoint.continuous)
  have hG0 : G 0 = 1 := by
    norm_num [G, pushedLevel, bumpArg_re_sidePoint, bump, Real.smoothTransition.one]
  have hG1 : G (4 / 5) = 0 :=
    bump_of_nonpos (bumpArg_neg_of_abs_eq (q := 4 / 5) (by norm_num)).le
  obtain ⟨q₀, hq₀, hval⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    hG.continuousOn (show (1 / 2 : ℝ) ∈ Icc (G (4 / 5)) (G 0) by rw [hG0, hG1]; norm_num)
  have hne : q₀ ≠ 0 := fun h => by rw [h, hG0] at hval; norm_num at hval
  have heq : ∀ q, G q = 1 / 2 → q ^ 2 = q₀ ^ 2 := by
    intro q hq
    rcases lt_trichotomy (q ^ 2) (q₀ ^ 2) with h | h | h
    · have := bump_lt (pushedLevel_eq_half hval).1 (bumpArg_re_sidePoint_lt h)
      exact absurd (hval.trans hq.symm) this.ne
    · exact h
    · have := bump_lt (pushedLevel_eq_half hq).1 (bumpArg_re_sidePoint_lt h)
      exact absurd (hq.trans hval.symm) this.ne
  have hset : meets bigonLevelsAfter bigonWidth 0 1 = {-q₀, q₀} := by
    ext q
    constructor
    · intro hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (heq q hq.2.2) with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro hq
      have hsq : q ^ 2 = q₀ ^ 2 := by rcases hq with rfl | rfl <;> ring
      have habs : |q| ≤ 4 / 5 := by
        rw [abs_le]; rcases hq with rfl | rfl <;> constructor <;> linarith [hq₀.1, hq₀.2]
      refine ⟨habs, habs, ?_⟩
      change pushedLevel (sidePoint q) = 1 / 2
      rw [← hval]
      simp only [G, pushedLevel, bumpArg_re_sidePoint, hsq]
  rw [hset, ncard_pair fun h => hne (by linarith)]

/-- The two curves of the bigon move differ only inside an embedded disc, where they are the two
pictures. -/
theorem exists_disc_bigon
    {P : (Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)) → (Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)) → Prop}
    (hP : P bigonArcsBefore bigonArcsAfter) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (e : Fin 2 → ℝ → Circle ⊕ Circle) (b b' : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2)),
      ContMDiff (𝓡 2) (𝓡 2) ∞ φ ∧ (∀ u, Function.Injective (mfderiv (𝓡 2) (𝓡 2) φ u)) ∧
      Function.Injective φ ∧ (∀ k, ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (e k)) ∧
      Set.InjOn (fun kt : Fin 2 × ℝ => e kt.1 kt.2) (Set.univ ×ˢ Set.Icc 0 1) ∧
      (∀ x, (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, e k t ≠ x) → bigonBefore x = bigonAfter x) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        bigonBefore (e k t) = φ (b k t) ∧ bigonAfter (e k t) = φ (b' k t)) ∧
      (∀ k, Continuous (b k) ∧ Continuous (b' k) ∧ b k 0 = b' k 0 ∧ b k 1 = b' k 1 ∧
        b k 0 ∈ Metric.sphere 0 1 ∧ b k 1 ∈ Metric.sphere 0 1 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, b k t ∈ Metric.ball 0 1 ∧ b' k t ∈ Metric.ball 0 1) ∧
      P b b' := by
  have hR2 : bigonRadius ^ 2 = 281 / 400 := Real.sq_sqrt (by norm_num)
  refine exists_disc_of_radial bigonRadius_pos bigonWidth_pos contDiff_bigonLevelsBefore
    contDiff_bigonLevelsAfter ![Sum.inl, Sum.inr]
    (Fin.forall_fin_two.2 ⟨ContMDiff.inl, ContMDiff.inr⟩) ?_
    (Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    (Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩) ?_ ?_ ?_ hP
  · intro k l z w h
    fin_cases k <;> fin_cases l <;> simp_all
  · rintro (x | y) hne
    · obtain ⟨q, hq, rfl⟩ : ∃ q, |q| ≤ 4 / 5 ∧ sidePoint q = x :=
        exists_sidePoint_eq_of_bumpArg_pos (lt_of_not_ge fun hle =>
          hne ((radialCurve_eq_iff _ _ _ _).2 ⟨rfl, (bump_of_nonpos hle).symm⟩))
      exact ⟨0, q, hq, rfl⟩
    · exact absurd rfl hne
  · intro k q hq
    have h2 : q ^ 2 = 16 / 25 := by
      rw [← sq_abs, hq]; fin_cases k <;> norm_num [bigonWidth]
    fin_cases k
    · exact ⟨(bump_of_nonpos (bumpArg_neg_of_abs_eq hq).le).symm,
        by rw [hR2, h2]; norm_num [bigonLevelsBefore]⟩
    · exact ⟨rfl, by rw [hR2, h2]; norm_num [bigonLevelsBefore]⟩
  · intro k q hq
    have h2 : q ^ 2 < 16 / 25 := by
      have h1 : |q| < 4 / 5 := by fin_cases k <;> exact hq
      nlinarith [abs_nonneg q, sq_abs q]
    rw [hR2]
    fin_cases k
    · refine ⟨by norm_num [bigonLevelsBefore]; linarith, ?_⟩
      change q ^ 2 + (bump (bumpArg (sidePoint q : ℂ).re) - 1 / 4) ^ 2 < 281 / 400
      set u := bumpArg (sidePoint q : ℂ).re with hu
      have hu' : u * (3 * (q ^ 2 + 1)) = 3 - 5 * q ^ 2 := by
        rw [hu, bumpArg_re_sidePoint, div_mul_cancel₀]; positivity
      rcases le_or_gt (bump u) (1 / 2) with h | h
      · nlinarith [bump_nonneg u, sq_nonneg q]
      · have hu0 : 0 ≤ u := le_of_lt (lt_of_not_ge fun hc => by
          rw [bump_of_nonpos hc] at h; norm_num at h)
        have hb := bump_le hu0
        have hu1 : u ≤ 1 := by nlinarith [sq_nonneg q]
        have hle : (bump u - 1 / 4) ^ 2 ≤ (u - 1 / 4) ^ 2 := by nlinarith
        have hq2 : q ^ 2 * (5 + 3 * u) = 3 * (1 - u) := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 hu1) (show 0 ≤ u - 1 / 2 by linarith),
          sq_nonneg (u - 1 / 2), sq_nonneg (u - 1)]
    · norm_num [bigonLevelsBefore, bigonLevelsAfter]; linarith

/-! ### The triangle -/

/-- The levels of two crossing curves and of a third one with the level `φ (Re z)`. -/
def tripleLevels (φ : ℝ → ℝ) : Fin 3 → ℂ → ℝ :=
  ![fun z => z.im, fun z => -z.im, fun z => φ z.re]

/-- The levels of the three curves are smooth. -/
theorem contDiff_tripleLevels {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ k, ContDiff ℝ ∞ (tripleLevels φ k) :=
  Fin.forall_fin_succ.2 ⟨Complex.imCLM.contDiff,
    Fin.forall_fin_two.2 ⟨Complex.imCLM.contDiff.neg, hφ.comp Complex.reCLM.contDiff⟩⟩

/-- The three radial curves on a disjoint union of three circles. -/
def tripleCurve {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Circle ⊕ (Circle ⊕ Circle) → EuclideanSpace ℝ (Fin 2) :=
  Sum.elim (radialCurve (tripleLevels φ 0) (contDiff_tripleLevels hφ 0))
    (Sum.elim (radialCurve (tripleLevels φ 1) (contDiff_tripleLevels hφ 1))
      (radialCurve (tripleLevels φ 2) (contDiff_tripleLevels hφ 2)))

/-- Three such curves are in general position when the third level does not vanish on the real
axis and is transversal to the first. -/
theorem generic_tripleCurve {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ z : Circle, (z : ℂ).im = 0 → φ (z : ℂ).re ≠ 0)
    (ht : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → φ x = y → x + deriv φ x * y ≠ 0) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (tripleCurve hφ) ∧
    (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) (tripleCurve hφ) x)) ∧
    (∀ x y, x ≠ y → (tripleCurve hφ) x = (tripleCurve hφ) y →
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) (tripleCurve hφ) x).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) (tripleCurve hφ) y).toLinearMap = ⊤) ∧
    ∀ p, ((tripleCurve hφ) ⁻¹' {p}).encard ≤ 2 := by
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  refine generic_sumElim (generic_radialCurve _) ?_ (injective_radialCurve _) ?_ ?_
  · refine generic_sumElim (generic_radialCurve _) (generic_radialCurve _)
      (injective_radialCurve _) (fun _ _ _ h h' => injective_radialCurve _ (h.symm.trans h'))
      fun x y h => ?_
    obtain ⟨rfl, hx⟩ := (radialCurve_eq_iff _ _ _ _).1 h
    refine transverse_radialCurve _ _ ?_
    change fderiv ℝ (fun z : ℂ => -z.im) _ _ ≠ fderiv ℝ (fun z : ℂ => φ z.re) _ _
    rw [fderiv_fun_neg, fderiv_comp_re (hd _), neg_apply, fderiv_im_apply]
    intro he
    apply ht (x : ℂ).re (-(x : ℂ).im) (by rw [neg_sq]; exact re_sq_add_im_sq x) hx.symm
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at he
    linarith
  · rintro x (y | y) (y' | y') h h' <;> obtain ⟨rfl, e⟩ := (radialCurve_eq_iff _ _ _ _).1 h <;>
      obtain ⟨rfl, e'⟩ := (radialCurve_eq_iff _ _ _ _).1 h'
    · rfl
    all_goals
      simp [tripleLevels] at e e'
      first
      | rfl
      | exact absurd (show φ (x : ℂ).re = 0 by linarith) (h0 x (by linarith))
  · rintro x (y | y) h <;> obtain ⟨rfl, hx⟩ := (radialCurve_eq_iff _ _ _ _).1 h
    · have hy : (x : ℂ).im = 0 := by simp [tripleLevels] at hx; linarith
      rw [Manifold.mfderiv_sumElimLine_inl (radialCurve _ _).contMDiff (radialCurve _ _).contMDiff]
      refine transverse_radialCurve _ _ ?_
      change fderiv ℝ (fun z : ℂ => z.im) _ _ ≠ fderiv ℝ (fun z : ℂ => -z.im) _ _
      rw [fderiv_fun_neg, neg_apply, fderiv_im_apply]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im]
      intro he
      have hs := re_sq_add_im_sq x
      rw [hy, show (x : ℂ).re = 0 by linarith] at hs
      norm_num at hs
    · rw [Manifold.mfderiv_sumElimLine_inr (radialCurve _ _).contMDiff (radialCurve _ _).contMDiff]
      refine transverse_radialCurve _ _ ?_
      change fderiv ℝ (fun z : ℂ => z.im) _ _ ≠ fderiv ℝ (fun z : ℂ => φ z.re) _ _
      rw [fderiv_comp_re (hd _), fderiv_im_apply]
      intro he
      apply ht (x : ℂ).re (x : ℂ).im (re_sq_add_im_sq x) hx.symm
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at he
      linarith

/-- The constant level `1 / 2`. -/
def flatProfile : ℝ → ℝ :=
  fun _ => 1 / 2

/-- The level of the swung curve in terms of the real part. -/
def swungProfile (x : ℝ) : ℝ :=
  1 / 2 - Real.smoothTransition (bumpArg x)

/-- The constant level is smooth. -/
theorem contDiff_flatProfile : ContDiff ℝ ∞ flatProfile :=
  contDiff_const

/-- The level of the swung curve is smooth. -/
theorem contDiff_swungProfile : ContDiff ℝ ∞ swungProfile :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3))

/-- The swung level at a point of the circle with nonnegative imaginary part is that imaginary
part only where the swing is off. -/
theorem im_neg_of_swungProfile_eq {x y : ℝ} (hs : x ^ 2 + y ^ 2 = 1)
    (he : swungProfile x = y) (hx : 0 < bumpArg x) : y < 0 := by
  have hpos := Real.smoothTransition.pos_of_pos hx
  rw [swungProfile] at he
  by_contra hy
  have hx4 : x < -1 / 4 := by rw [bumpArg] at hx; linarith
  have hu : 1 / 2 ≤ bumpArg x := by rw [bumpArg]; nlinarith
  have h1 := half_le_smoothTransition hu
  have hy0 : y = 0 := by linarith
  have hx1 : x = -1 := by subst hy0; nlinarith
  rw [hx1, bumpArg, show (-4 * (-1 : ℝ) - 1) / 3 = 1 by norm_num, Real.smoothTransition.one] at he
  linarith

/-- Two crossing curves and a third one on one side of their crossing. -/
def tripleBefore : Circle ⊕ (Circle ⊕ Circle) → EuclideanSpace ℝ (Fin 2) :=
  tripleCurve contDiff_flatProfile

/-- The same curves, the third one swung over the crossing. -/
def tripleAfter : Circle ⊕ (Circle ⊕ Circle) → EuclideanSpace ℝ (Fin 2) :=
  tripleCurve contDiff_swungProfile

/-- The three curves before the jump are in general position. -/
theorem generic_tripleBefore :
    ContMDiff (𝓡 1) (𝓡 2) ∞ tripleBefore ∧
    (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) tripleBefore x)) ∧
    (∀ x y, x ≠ y → tripleBefore x = tripleBefore y →
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) tripleBefore x).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) tripleBefore y).toLinearMap = ⊤) ∧
    ∀ p, (tripleBefore ⁻¹' {p}).encard ≤ 2 := by
  refine generic_tripleCurve contDiff_flatProfile (fun z _ => by norm_num [flatProfile]) ?_
  intro x y hs he
  have hd : deriv flatProfile x = 0 := deriv_const x (1 / 2 : ℝ)
  rw [hd, zero_mul, add_zero]
  intro hx
  rw [hx, ← he, flatProfile] at hs
  norm_num at hs

/-- The three curves after the jump are in general position. -/
theorem generic_tripleAfter :
    ContMDiff (𝓡 1) (𝓡 2) ∞ tripleAfter ∧
    (∀ x, Function.Injective (mfderiv (𝓡 1) (𝓡 2) tripleAfter x)) ∧
    (∀ x y, x ≠ y → tripleAfter x = tripleAfter y →
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) tripleAfter x).toLinearMap ⊔
        LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) tripleAfter y).toLinearMap = ⊤) ∧
    ∀ p, (tripleAfter ⁻¹' {p}).encard ≤ 2 := by
  refine generic_tripleCurve contDiff_swungProfile (fun z hz => ?_) ?_
  · have hs := re_sq_add_im_sq z
    rw [hz] at hs
    rcases mul_eq_zero.1 (show ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 by linear_combination hs)
      with h | h
    · rw [sub_eq_zero.1 h, swungProfile,
        Real.smoothTransition.zero_of_nonpos (by norm_num [bumpArg])]
      norm_num
    · rw [show (z : ℂ).re = -1 by linarith, swungProfile,
        Real.smoothTransition.one_of_one_le (by norm_num [bumpArg])]
      norm_num
  intro x y hs he
  have hder : HasDerivAt swungProfile
      (-(deriv Real.smoothTransition (bumpArg x) * (-4 * 1 / 3))) x :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x
      ((((hasDerivAt_id x).const_mul (-4 : ℝ)).sub_const 1).div_const 3)).const_sub (1 / 2)
  rw [hder.deriv]
  rcases le_or_gt (bumpArg x) 0 with hu | hu
  · have hy : y = 1 / 2 := by
      rw [← he, swungProfile, Real.smoothTransition.zero_of_nonpos hu, sub_zero]
    rw [bumpArg] at hu
    have hx : 0 < x := by subst hy; nlinarith
    have h0 : deriv Real.smoothTransition (bumpArg x) = 0 := by
      have hev : Real.smoothTransition =ᶠ[nhds (bumpArg x)] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds (show bumpArg x < 0 by rw [bumpArg]; linarith))
          fun u hu => Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
      rw [hev.deriv_eq, deriv_const]
    rw [h0]
    linarith
  · have hy := im_neg_of_swungProfile_eq hs he hu
    have hd : 0 ≤ deriv Real.smoothTransition (bumpArg x) :=
      Real.smoothTransition.monotone.deriv_nonneg
    rw [bumpArg] at hu
    nlinarith

/-- The half widths of the arcs of the pictures of the jump. -/
def tripleWidth : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 4 / 5]

/-- The half widths are positive. -/
theorem tripleWidth_pos : ∀ k, 0 < tripleWidth k :=
  Fin.forall_fin_succ.2 ⟨by norm_num [tripleWidth],
    Fin.forall_fin_two.2 ⟨by norm_num [tripleWidth], show (0 : ℝ) < 4 / 5 by norm_num⟩⟩

/-- The radius of the disc of the pictures of the jump. -/
def tripleRadius : ℝ :=
  Real.sqrt (89 / 100)

/-- The radius is positive. -/
theorem tripleRadius_pos : 0 < tripleRadius :=
  Real.sqrt_pos.2 (by norm_num)

/-- The picture before the jump. -/
def tripleArcsBefore : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  radialPicture 0 tripleRadius (tripleLevels flatProfile) tripleWidth

/-- The picture after the jump. -/
def tripleArcsAfter : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  radialPicture 0 tripleRadius (tripleLevels swungProfile) tripleWidth

/-- The value at which the arcs `k` and `l` meet, when the first and the third meet at `p`. -/
def meetValue (p : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, p], ![0, 0, -p], ![p, -p, 0]]

/-- When the first and third arcs meet at one value `p`, any two arcs meet at one value. -/
theorem meets_tripleLevels {φ : ℝ → ℝ} {p : ℝ} (hp : |p| ≤ 1 / 2)
    (h : ∀ q, |q| ≤ 1 / 2 → (2 * q / (q ^ 2 + 1) = φ (sidePoint q : ℂ).re ↔ q = p))
    {k l : Fin 3} (hkl : k ≠ l) :
    meets (tripleLevels φ) tripleWidth k l = {meetValue p k l} := by
  have he : ∀ q, φ (sidePoint (-q) : ℂ).re = φ (sidePoint q : ℂ).re := fun q => by
    rw [re_sidePoint, re_sidePoint, neg_sq]
  have h02 : meets (tripleLevels φ) tripleWidth 0 2 = {p} := by
    ext q
    simp [meets, tripleLevels, tripleWidth, im_sidePoint]
    constructor
    · exact fun hq => (h q (by linarith [hq.1])).1 hq.2.2
    · rintro rfl
      exact ⟨by linarith, by linarith, (h q hp).2 rfl⟩
  have h12 : meets (tripleLevels φ) tripleWidth 1 2 = {-p} := by
    ext q
    simp [meets, tripleLevels, tripleWidth, im_sidePoint]
    have hq : -(2 * q / (q ^ 2 + 1)) = 2 * -q / ((-q) ^ 2 + 1) := by rw [neg_sq]; ring
    constructor
    · intro hh
      have := (h (-q) (by rw [abs_neg]; linarith [hh.1])).1 (by rw [← hq, he]; exact hh.2.2)
      linarith
    · rintro rfl
      have h2 := (h p hp).2 rfl
      rw [neg_neg, neg_sq] at hq
      exact ⟨by rw [abs_neg]; linarith, by rw [abs_neg]; linarith, by rw [he, ← h2]; ring⟩
  have h01 : meets (tripleLevels φ) tripleWidth 0 1 = {0} := by
    ext q
    simp [meets, tripleLevels, tripleWidth, im_sidePoint]
    constructor
    · intro hh
      have hne : q ^ 2 + 1 ≠ 0 := by positivity
      have h2 : 2 * q / (q ^ 2 + 1) = 0 := by linarith [hh.2]
      simpa [hne] using h2
    · rintro rfl
      norm_num
  have hsymm : ∀ k l, meets (tripleLevels φ) tripleWidth k l =
      meets (tripleLevels φ) tripleWidth l k := fun k l => by
    ext q
    exact ⟨fun hh => ⟨hh.2.1, hh.1, hh.2.2.symm⟩, fun hh => ⟨hh.2.1, hh.1, hh.2.2.symm⟩⟩
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · exact h01
  · exact h02
  · exact (hsymm _ _).trans h01
  · exact absurd rfl hkl
  · exact h12
  · exact (hsymm _ _).trans h02
  · exact (hsymm _ _).trans h12
  · exact absurd rfl hkl

/-- Before the jump the first and third arcs meet once, on the positive side. -/
theorem exists_meet_flatProfile :
    ∃ p, 0 < p ∧ p ≤ 1 / 2 ∧
      ∀ q, |q| ≤ 1 / 2 → (2 * q / (q ^ 2 + 1) = flatProfile (sidePoint q : ℂ).re ↔ q = p) := by
  have h3 : (3 / 2 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3' : Real.sqrt 3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨2 - Real.sqrt 3, by linarith, by linarith, fun q hq => ?_⟩
  rw [flatProfile, div_eq_iff (by positivity)]
  constructor
  · intro h
    have hf : (q - (2 - Real.sqrt 3)) * (q - (2 + Real.sqrt 3)) = 0 := by
      linear_combination (-2 : ℝ) * h - hsq
    rcases mul_eq_zero.1 hf with h' | h'
    · linarith
    · linarith [(abs_le.1 hq).2]
  · rintro rfl
    linear_combination (-1 / 2 : ℝ) * hsq

/-- After the jump the first and third arcs meet once, on the negative side. -/
theorem exists_meet_swungProfile :
    ∃ p, p < 0 ∧ -(1 / 2) ≤ p ∧
      ∀ q, |q| ≤ 1 / 2 → (2 * q / (q ^ 2 + 1) = swungProfile (sidePoint q : ℂ).re ↔ q = p) := by
  have hpos : ∀ q : ℝ, |q| ≤ 1 / 2 → 0 < bumpArg (sidePoint q : ℂ).re := fun q hq => by
    have h2 : q ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg q, sq_abs q]
    rw [bumpArg_re_sidePoint]
    exact div_pos (by linarith) (by positivity)
  let F : ℝ → ℝ := fun q => 2 * q / (q ^ 2 + 1) - swungProfile (sidePoint q : ℂ).re
  have hF : Continuous F := by
    refine Continuous.sub ?_ (contDiff_swungProfile.continuous.comp (Complex.continuous_re.comp
      (continuous_subtype_val.comp contMDiff_sidePoint.continuous)))
    exact (by fun_prop : Continuous fun q : ℝ => 2 * q).div (by fun_prop) fun q => by positivity
  have hF0 : F 0 = 1 / 2 := by
    norm_num [F, re_sidePoint, swungProfile, bumpArg, Real.smoothTransition.one]
  have hF1 : F (-(1 / 2)) ≤ 0 := by
    have := Real.smoothTransition.le_one (bumpArg (sidePoint (-(1 / 2)) : ℂ).re)
    norm_num [F, swungProfile] at this ⊢
    linarith
  obtain ⟨p, hp, hFp⟩ := intermediate_value_Icc (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
    hF.continuousOn (show (0 : ℝ) ∈ Icc (F (-(1 / 2))) (F 0) from ⟨hF1, by rw [hF0]; norm_num⟩)
  have hp0 : p < 0 := lt_of_le_of_ne hp.2 fun h => by rw [h, hF0] at hFp; norm_num at hFp
  have hpa : |p| ≤ 1 / 2 := abs_le.2 ⟨hp.1, by linarith⟩
  have hmono : ∀ a b : ℝ, -(1 / 2) ≤ a → a < b → b < 0 → F a < F b := by
    intro a b ha hab hb
    have h1 : 2 * a / (a ^ 2 + 1) < 2 * b / (b ^ 2 + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 0 < 1 - a * b := by nlinarith
      nlinarith [mul_pos (sub_pos.2 hab) this]
    have h2 := Real.smoothTransition.monotone
      (bumpArg_re_sidePoint_lt (show b ^ 2 < a ^ 2 by nlinarith)).le
    simp only [F, swungProfile]
    linarith
  refine ⟨p, hp0, hp.1, fun q hq => ⟨fun h => ?_, ?_⟩⟩
  · have hFq : F q = 0 := sub_eq_zero.2 h
    have hy := im_neg_of_swungProfile_eq (re_sq_add_im_sq (sidePoint q))
      (by rw [im_sidePoint]; exact h.symm) (hpos q hq)
    rw [im_sidePoint] at hy
    have hq0 : q < 0 := by
      by_contra hc
      exact absurd hy (not_lt.2 (div_nonneg (by linarith [not_lt.1 hc]) (by positivity)))
    rcases lt_trichotomy q p with hlt | heq | hgt
    · exact absurd (hFq.trans hFp.symm) (hmono q p (abs_le.1 hq).1 hlt hp0).ne
    · exact heq
    · exact absurd (hFp.trans hFq.symm) (hmono p q hp.1 hgt hq0).ne
  · rintro rfl
    exact sub_eq_zero.1 hFp

/-- Before and after the jump any two arcs meet once, and along every arc the two meetings come in
opposite orders. -/
theorem tripleArcs_meet :
    (∀ k l, k ≠ l → {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsBefore k st.1 = tripleArcsBefore l st.2 ∧ (k = l → st.1 ≠ st.2)}.ncard = 1 ∧
      {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsAfter k st.1 = tripleArcsAfter l st.2 ∧ (k = l → st.1 ≠ st.2)}.ncard = 1) ∧
    ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m → ∀ s t s' t' u v u' v' : ℝ,
      (s, t) ∈ {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsBefore k st.1 = tripleArcsBefore l st.2 ∧ (k = l → st.1 ≠ st.2)} →
      (s', t') ∈ {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsBefore k st.1 = tripleArcsBefore m st.2 ∧ (k = m → st.1 ≠ st.2)} →
      (u, v) ∈ {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsAfter k st.1 = tripleArcsAfter l st.2 ∧ (k = l → st.1 ≠ st.2)} →
      (u', v') ∈ {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsAfter k st.1 = tripleArcsAfter m st.2 ∧ (k = m → st.1 ≠ st.2)} →
      (s' > s ∧ u > u') ∨ (s > s' ∧ u' > u) := by
  obtain ⟨p, hp0, hp1, hp⟩ := exists_meet_flatProfile
  obtain ⟨r, hr0, hr1, hr⟩ := exists_meet_swungProfile
  have hB := fun {k l : Fin 3} (h : k ≠ l) => meets_tripleLevels
    (abs_le.2 ⟨by linarith, hp1⟩) hp h
  have hA := fun {k l : Fin 3} (h : k ≠ l) => meets_tripleLevels
    (abs_le.2 ⟨hr1, by linarith⟩) hr h
  have hR := tripleRadius_pos.ne'
  refine ⟨fun k l hkl => ⟨?_, ?_⟩, fun k l m hkl hkm hlm s t s' t' u v u' v' h1 h2 h3 h4 => ?_⟩
  · rw [tripleArcsBefore, ncard_crossings_radialPicture hR tripleWidth_pos hkl, hB hkl,
      ncard_singleton]
  · rw [tripleArcsAfter, ncard_crossings_radialPicture hR tripleWidth_pos hkl, hA hkl,
      ncard_singleton]
  · rw [tripleArcsBefore, crossings_radialPicture hR tripleWidth_pos hkl, hB hkl,
      image_singleton, mem_singleton_iff, Prod.mk.injEq] at h1
    rw [tripleArcsBefore, crossings_radialPicture hR tripleWidth_pos hkm, hB hkm,
      image_singleton, mem_singleton_iff, Prod.mk.injEq] at h2
    rw [tripleArcsAfter, crossings_radialPicture hR tripleWidth_pos hkl, hA hkl,
      image_singleton, mem_singleton_iff, Prod.mk.injEq] at h3
    rw [tripleArcsAfter, crossings_radialPicture hR tripleWidth_pos hkm, hA hkm,
      image_singleton, mem_singleton_iff, Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨rfl, rfl⟩ := h4
    fin_cases k <;> fin_cases l <;> fin_cases m <;> simp at hkl hkm hlm <;>
      simp [meetValue, tripleWidth] <;>
      first
      | (left; constructor <;> linarith)
      | (right; constructor <;> linarith)

/-- No arc of either picture of the jump crosses itself. -/
theorem tripleArcs_self (k : Fin 3) :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsBefore k st.1 = tripleArcsBefore k st.2 ∧ (k = k → st.1 ≠ st.2)} = ∅ ∧
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      tripleArcsAfter k st.1 = tripleArcsAfter k st.2 ∧ (k = k → st.1 ≠ st.2)} = ∅ :=
  ⟨crossings_radialPicture_self tripleRadius_pos.ne' tripleWidth_pos k,
    crossings_radialPicture_self tripleRadius_pos.ne' tripleWidth_pos k⟩

/-- No arc of either picture of the bigon move crosses itself. -/
theorem bigonArcs_self (k : Fin 2) :
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      bigonArcsBefore k st.1 = bigonArcsBefore k st.2 ∧ (k = k → st.1 ≠ st.2)} = ∅ ∧
    {st : ℝ × ℝ | st.1 ∈ Icc (0 : ℝ) 1 ∧ st.2 ∈ Icc (0 : ℝ) 1 ∧
      bigonArcsAfter k st.1 = bigonArcsAfter k st.2 ∧ (k = k → st.1 ≠ st.2)} = ∅ :=
  ⟨crossings_radialPicture_self bigonRadius_pos.ne' bigonWidth_pos k,
    crossings_radialPicture_self bigonRadius_pos.ne' bigonWidth_pos k⟩

/-- The two triples of curves differ only inside an embedded disc, where they are the two
pictures. -/
theorem exists_disc_triple
    {P : (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) → (Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) → Prop}
    (hP : P tripleArcsBefore tripleArcsAfter) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (e : Fin 3 → ℝ → Circle ⊕ (Circle ⊕ Circle))
      (b b' : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)),
      ContMDiff (𝓡 2) (𝓡 2) ∞ φ ∧ (∀ u, Function.Injective (mfderiv (𝓡 2) (𝓡 2) φ u)) ∧
      Function.Injective φ ∧ (∀ k, ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (e k)) ∧
      Set.InjOn (fun kt : Fin 3 × ℝ => e kt.1 kt.2) (Set.univ ×ˢ Set.Icc 0 1) ∧
      (∀ x, (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, e k t ≠ x) → tripleBefore x = tripleAfter x) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tripleBefore (e k t) = φ (b k t) ∧ tripleAfter (e k t) = φ (b' k t)) ∧
      (∀ k, Continuous (b k) ∧ Continuous (b' k) ∧ b k 0 = b' k 0 ∧ b k 1 = b' k 1 ∧
        b k 0 ∈ Metric.sphere 0 1 ∧ b k 1 ∈ Metric.sphere 0 1 ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, b k t ∈ Metric.ball 0 1 ∧ b' k t ∈ Metric.ball 0 1) ∧
      P b b' := by
  have hR2 : tripleRadius ^ 2 = 89 / 100 := Real.sq_sqrt (by norm_num)
  refine exists_disc_of_radial tripleRadius_pos tripleWidth_pos
    (contDiff_tripleLevels contDiff_flatProfile) (contDiff_tripleLevels contDiff_swungProfile)
    ![Sum.inl, Sum.inr ∘ Sum.inl, Sum.inr ∘ Sum.inr]
    (Fin.forall_fin_succ.2 ⟨ContMDiff.inl, Fin.forall_fin_two.2
      ⟨ContMDiff.inr.comp ContMDiff.inl, ContMDiff.inr.comp ContMDiff.inr⟩⟩) ?_
    (Fin.forall_fin_succ.2 ⟨fun _ => rfl, Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩⟩)
    (Fin.forall_fin_succ.2 ⟨fun _ => rfl, Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩⟩)
    ?_ ?_ ?_ hP
  · intro k l z w h
    fin_cases k <;> fin_cases l <;> simp_all
  · rintro (x | y | y) hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · obtain ⟨q, hq, rfl⟩ : ∃ q, |q| ≤ 4 / 5 ∧ sidePoint q = y :=
        exists_sidePoint_eq_of_bumpArg_pos (lt_of_not_ge fun hle =>
          hne ((radialCurve_eq_iff _ _ _ _).2 ⟨rfl, by
            change flatProfile (y : ℂ).re = swungProfile (y : ℂ).re
            rw [swungProfile, Real.smoothTransition.zero_of_nonpos hle, sub_zero]
            rfl⟩))
      exact ⟨2, q, hq, rfl⟩
  · intro k q hq
    rw [hR2, sub_zero]
    fin_cases k
    all_goals
      have h2 := congrArg (· ^ 2) hq
      simp only [sq_abs] at h2
    · refine ⟨rfl, ?_⟩
      simp [tripleWidth] at h2
      simp [tripleLevels, im_sidePoint, div_pow, mul_pow, h2]
      norm_num
    · refine ⟨rfl, ?_⟩
      simp [tripleWidth] at h2
      simp [tripleLevels, im_sidePoint, div_pow, mul_pow, h2]
      norm_num
    · have ha : |q| = 4 / 5 := hq
      have he : flatProfile (sidePoint q : ℂ).re = swungProfile (sidePoint q : ℂ).re := by
        rw [swungProfile, Real.smoothTransition.zero_of_nonpos (bumpArg_neg_of_abs_eq ha).le,
          sub_zero]
        rfl
      refine ⟨he, ?_⟩
      simp [tripleWidth] at h2
      simp [tripleLevels, flatProfile, h2]
      norm_num
  · intro k q hq
    rw [hR2, sub_zero, sub_zero]
    have key : |q| < 1 / 2 → q ^ 2 + (2 * q / (q ^ 2 + 1)) ^ 2 < 89 / 100 := fun h => by
      have h2 : q ^ 2 < 1 / 4 := by nlinarith [abs_nonneg q, sq_abs q]
      have h3 : (2 * q / (q ^ 2 + 1)) ^ 2 < 16 / 25 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    fin_cases k
    · have := key hq
      simp [tripleLevels, im_sidePoint]
      exact this
    · have := key hq
      simp [tripleLevels, im_sidePoint]
      exact this
    · have h1 : |q| < 4 / 5 := hq
      have h2 : q ^ 2 < 16 / 25 := by nlinarith [abs_nonneg q, sq_abs q]
      have := Real.smoothTransition.le_one (bumpArg (sidePoint q : ℂ).re)
      have := Real.smoothTransition.nonneg (bumpArg (sidePoint q : ℂ).re)
      simp [tripleLevels, flatProfile, swungProfile]
      constructor <;> nlinarith

end ClosedCurve
