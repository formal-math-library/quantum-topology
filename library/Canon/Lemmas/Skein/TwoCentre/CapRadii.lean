/-
The rounded turn-backs in two-centre coordinates.
-/
import Canon.Lemmas.Skein.TwoCentre.RayParts
import Canon.Lemmas.Skein.ZeroRadius

/-!
# Rounded turn-backs in two-centre coordinates

Let `f > 0`, and describe the points `W` of the plane by the two-centre coordinates `(R, α)` of
`W ^ 2 - f ^ 2 = R * exp (α * I)`.  A rounded turn-back joins the two vertical strips
`||re W| - h| ≤ μ / 2` above a height `y₂`: it is the set of the points of height `|im W| > y₀`
at which the cap function `κ |im W| - μ * smoothAbs (re W / μ)` is at most `μ / 2` in absolute
value, for a centre line `κ` which vanishes at `y₀`, has the slope `1` over `[y₀, y₁]`,
increases above `y₀` and is constant equal to `h` above `y₂`.

This file shows that on the rays near the angle `π` such a turn-back is, inside the circle
through the two centres `± f`, the part of the ray between two radii which depend smoothly on
the ray, and which are the radii of the two strips on the rays which meet the turn-back only
above the height `y₂`.

## Main definitions

* `Skein.TwoCentre.capG κ μ f c R`: the cap function along the ray of cosine `c`, as a function
  of the radius `R` (`capG_eq`).
* `Skein.TwoCentre.capZone f μ y₀ y₁ c`: the zone of the ray in which the cap function
  increases.

## Main results

* `Skein.TwoCentre.capG_deriv_pos`: the cap function has a positive derivative in the zone.
* `Skein.TwoCentre.ordConnected_capZone`: the zone of a ray is an interval.
* `Skein.TwoCentre.exists_mem_capZone_capG_eq`: the cap function takes every value between
  `- μ / 2` and `μ / 2` in the zone.
* `Skein.TwoCentre.exists_capRadii`: the two radii of the turn-back, in terms of the squares of
  the coordinates along the rays.
* `Skein.TwoCentre.exists_capRadii_vert`: the same in terms of the points of the rays, with the
  radii of the strips given by `Skein.TwoCentre.vertRadius`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

variable {f c μ R R₁ R₂ r α : ℝ} {W : ℂ}


/-! ### The cap function along a ray -/

/-- The cap function along a ray: the distance `κ` of the centre line of a turn-back from the
real axis, at the height of the point, minus the rounded absolute value of the real part of the
point.  The turn-back of width `μ` is the set where its absolute value is at most `μ / 2`. -/
def capG (κ : ℝ → ℝ) (μ f c R : ℝ) : ℝ :=
  κ (√(sqIm f c R)) - sqAbs μ (sqRe f c R)

/-- The cap function of a point, from the polar coordinates of its image. -/
theorem capG_eq (κ : ℝ → ℝ) (hμ : 0 < μ)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    κ |W.im| - μ * smoothAbs (W.re / μ) = capG κ μ f (Real.cos α) r := by
  obtain ⟨h1, h2⟩ := re_sq_eq_sqRe hW
  unfold capG
  rw [← h1, ← h2, Real.sqrt_sq_eq_abs, mul_smoothAbs_div_eq hμ]

/-- The derivative of the cap function along a ray. -/
theorem hasDerivAt_capG {κ : ℝ → ℝ} (hμ : 0 < μ) (hc : |c| ≤ 1) (hR : 0 < R)
    (hV : 0 < sqIm f c R) (hκ : DifferentiableAt ℝ κ (√(sqIm f c R))) :
    HasDerivAt (capG κ μ f c)
      ((deriv κ (√(sqIm f c R)) * √(sqIm f c R) * (sqNorm f c R + f ^ 2) +
        (1 - deriv Real.smoothTransition (2 - sqRe f c R / μ ^ 2)) * sqRe f c R /
          sqAbs μ (sqRe f c R) * (f ^ 2 - sqNorm f c R)) / (2 * R * sqNorm f c R)) R := by
  have hN := sqNorm_pos_of_sqIm_pos hc hV
  have hU := sqRe_nonneg hc f R
  have hS : 0 < sqAbs μ (sqRe f c R) := lt_of_lt_of_le hμ (le_sqAbs hμ hU)
  have h2 := (hasDerivAt_sqIm hc hR hN).sqrt hV.ne'
  have h3 := hκ.hasDerivAt.comp R h2
  have h4 := (hasDerivAt_sqAbs hμ hU).comp R (hasDerivAt_sqRe hc hR hN)
  have h5 := h3.sub h4
  have hq0 : 0 < √(sqIm f c R) := Real.sqrt_pos.2 hV
  have hq2 : sqIm f c R = √(sqIm f c R) * √(sqIm f c R) := (Real.mul_self_sqrt hV.le).symm
  refine h5.congr_deriv ?_
  generalize deriv κ (√(sqIm f c R)) = k
  generalize deriv Real.smoothTransition (2 - sqRe f c R / μ ^ 2) = T
  generalize sqAbs μ (sqRe f c R) = S at hS ⊢
  generalize sqRe f c R = U
  generalize sqNorm f c R = N at hN ⊢
  generalize √(sqIm f c R) = q at hq0 hq2 ⊢
  rw [hq2]
  field_simp
  ring

/-- **The cap function increases along the rays.**  In the zone where the height `|im W|` is
more than `y₀ ≥ 2 μ`, the point lies inside the circle through the two centres, and either the
height is less than `y₁` or the real part is more than `2 μ` in absolute value, the derivative
of the cap function along the ray is positive, when the centre line `κ` has the slope `1` over
`[y₀, y₁]` and a non-negative slope above `y₀`. -/
theorem capG_deriv_pos {κ : ℝ → ℝ} {y₀ y₁ : ℝ} (hμ : 0 < μ) (hc : |c| ≤ 1) (hR : 0 < R)
    (hy₀ : 2 * μ ≤ y₀) (hy₁ : y₀ ≤ y₁) (hκ1 : ∀ y, y₀ ≤ y → y ≤ y₁ → deriv κ y = 1)
    (hκ' : ∀ y, y₀ ≤ y → 0 ≤ deriv κ y) (hV : y₀ ^ 2 < sqIm f c R)
    (hN : sqNorm f c R < f ^ 2)
    (hzone : sqIm f c R < y₁ ^ 2 ∨ 4 * μ ^ 2 < sqRe f c R) :
    0 < (deriv κ (√(sqIm f c R)) * √(sqIm f c R) * (sqNorm f c R + f ^ 2) +
        (1 - deriv Real.smoothTransition (2 - sqRe f c R / μ ^ 2)) * sqRe f c R /
          sqAbs μ (sqRe f c R) * (f ^ 2 - sqNorm f c R)) / (2 * R * sqNorm f c R) := by
  have hy₀0 : 0 ≤ y₀ := by linarith
  have hV0 : 0 < sqIm f c R := lt_of_le_of_lt (sq_nonneg y₀) hV
  have hN0 := sqNorm_pos_of_sqIm_pos hc hV0
  have hU := sqRe_nonneg hc f R
  have hq : y₀ < √(sqIm f c R) := Real.lt_sqrt_of_sq_lt hV
  refine div_pos ?_ (by positivity)
  rcases hzone with h | h
  · have hq1 : √(sqIm f c R) < y₁ := (Real.sqrt_lt' (by linarith)).2 h
    rw [hκ1 _ hq.le hq1.le, one_mul]
    have hE := neg_le_slope_sqAbs hμ hU
    nlinarith [mul_pos (by linarith : 0 < √(sqIm f c R) - 2 * μ) (by linarith : 0 < f ^ 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ √(sqIm f c R)) hN0.le,
      mul_nonneg (by linarith : 0 ≤ (1 - deriv Real.smoothTransition (2 - sqRe f c R / μ ^ 2)) *
        sqRe f c R / sqAbs μ (sqRe f c R) + 3 / 2 * μ) (by linarith : 0 ≤ f ^ 2 - sqNorm f c R),
      mul_nonneg hμ.le hN0.le]
  · rw [slope_sqAbs_of_le hμ (by nlinarith [sq_nonneg μ])]
    have hU0 : 0 < sqRe f c R := by nlinarith [sq_nonneg μ]
    have h1 : 0 ≤ deriv κ (√(sqIm f c R)) * √(sqIm f c R) * (sqNorm f c R + f ^ 2) :=
      mul_nonneg (mul_nonneg (hκ' _ hq.le) (by linarith)) (by nlinarith [sq_nonneg f])
    have h2 : 0 < √(sqRe f c R) * (f ^ 2 - sqNorm f c R) :=
      mul_pos (Real.sqrt_pos.2 hU0) (by linarith)
    linarith

/-! ### The ends of a ray and continuity -/

/-- At the radius `0` the point is one of the two centres `± f`: its imaginary part is `0`. -/
theorem sqIm_zero (f c : ℝ) : sqIm f c 0 = 0 := by
  unfold sqIm sqNorm
  rw [show (0 : ℝ) ^ 2 + 2 * 0 * f ^ 2 * c + f ^ 4 = (f ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg f)]
  ring

/-- The ray meets the circle through the two centres at the radius `- 2 f² c`. -/
theorem sqNorm_neg_mul (f c : ℝ) : sqNorm f c (-(2 * f ^ 2 * c)) = f ^ 2 := by
  unfold sqNorm
  rw [show (-(2 * f ^ 2 * c)) ^ 2 + 2 * (-(2 * f ^ 2 * c)) * f ^ 2 * c + f ^ 4 = (f ^ 2) ^ 2
    by ring, Real.sqrt_sq (sq_nonneg f)]

/-- The square of the imaginary part where the ray meets the circle through the centres. -/
theorem sqIm_neg_mul (f c : ℝ) : sqIm f c (-(2 * f ^ 2 * c)) = f ^ 2 * c ^ 2 := by
  unfold sqIm
  rw [sqNorm_neg_mul]
  ring

/-- The square of the real part where the ray meets the circle through the centres. -/
theorem sqRe_neg_mul (f c : ℝ) : sqRe f c (-(2 * f ^ 2 * c)) = f ^ 2 * (1 - c ^ 2) := by
  unfold sqRe
  rw [sqNorm_neg_mul]
  ring

/-- The squared norm along the rays is continuous in the cosine and the radius. -/
theorem continuous_sqNorm_comp {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (f : ℝ) :
    Continuous fun x => sqNorm f (a x) (b x) := by
  unfold sqNorm
  fun_prop

/-- The square of the real part along the rays is continuous in the cosine and the radius. -/
theorem continuous_sqRe_comp {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (f : ℝ) :
    Continuous fun x => sqRe f (a x) (b x) := by
  unfold sqRe
  exact (((continuous_sqNorm_comp ha hb f).add (hb.mul ha)).add continuous_const).div_const _

/-- The square of the imaginary part along the rays is continuous in the cosine and the
radius. -/
theorem continuous_sqIm_comp {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (f : ℝ) :
    Continuous fun x => sqIm f (a x) (b x) := by
  unfold sqIm
  exact (((continuous_sqNorm_comp ha hb f).sub (hb.mul ha)).sub continuous_const).div_const _

/-- The rounded absolute value is continuous as a function of the square. -/
theorem continuous_sqAbs (μ : ℝ) : Continuous (sqAbs μ) := by
  unfold sqAbs
  have h := Real.smoothTransition.continuous
  fun_prop

/-- The cap function is continuous in the cosine and the radius. -/
theorem continuous_capG_comp {X : Type*} [TopologicalSpace X] {κ : ℝ → ℝ} {a b : X → ℝ}
    (hκ : Continuous κ) (ha : Continuous a) (hb : Continuous b) (μ f : ℝ) :
    Continuous fun x => capG κ μ f (a x) (b x) := by
  unfold capG
  exact (hκ.comp (continuous_sqIm_comp ha hb f).sqrt).sub
    ((continuous_sqAbs μ).comp (continuous_sqRe_comp ha hb f))

/-- The cap function is smooth in the angle and the radius where the imaginary part does not
vanish. -/
theorem contDiffAt_capG_comp {κ c : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : ContDiff ℝ ∞ c)
    (hμ : 0 < μ) {p : ℝ × ℝ} (hc1 : |c p.1| ≤ 1) (hV : 0 < sqIm f (c p.1) p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => capG κ μ f (c q.1) q.2) p := by
  have hN0 := sqNorm_pos_of_sqIm_pos hc1 hV
  have hcc : ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 := hc.comp contDiff_fst
  have hN : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sqNorm f (c q.1) q.2) p := by
    unfold sqNorm
    refine ContDiffAt.sqrt ?_ (Real.sqrt_pos.1 hN0).ne'
    exact (((contDiff_snd.pow 2).add (((contDiff_const.mul contDiff_snd).mul
      contDiff_const).mul hcc)).add contDiff_const).contDiffAt
  have hVd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sqIm f (c q.1) q.2) p := by
    unfold sqIm
    exact ((hN.sub (contDiff_snd.mul hcc).contDiffAt).sub contDiffAt_const).div_const _
  have hUd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sqRe f (c q.1) q.2) p := by
    unfold sqRe
    exact ((hN.add (contDiff_snd.mul hcc).contDiffAt).add contDiffAt_const).div_const _
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => κ (√(sqIm f (c q.1) q.2))) p :=
    hκ.contDiffAt.comp p (hVd.sqrt hV.ne')
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sqAbs μ (sqRe f (c q.1) q.2)) p := by
    unfold sqAbs
    refine ContDiffAt.sqrt ?_ ?_
    · exact hUd.add (contDiffAt_const.mul
        (Real.smoothTransition.contDiff.contDiffAt.comp p (contDiffAt_const.sub
          (hUd.div_const _))))
    · exact (lt_of_lt_of_le (by positivity)
        (sq_le_sqAbs_radicand hμ (sqRe_nonneg hc1 f p.2))).ne'
  exact h1.sub h2

/-! ### The zone of a ray -/

/-- The zone of the ray of cosine `c` in which the cap function increases: the radii at which
the height is more than `y₀`, the point lies inside the circle through the two centres, and
either the height is less than `y₁` or the real part is more than `2 μ` in absolute value. -/
def capZone (f μ y₀ y₁ c : ℝ) : Set ℝ :=
  {R | 0 < R ∧ sqNorm f c R < f ^ 2 ∧ y₀ ^ 2 < sqIm f c R ∧
    (sqIm f c R < y₁ ^ 2 ∨ 4 * μ ^ 2 < sqRe f c R)}

/-- The zone of a ray is an interval. -/
theorem ordConnected_capZone (hc : |c| ≤ 1) (hf : 0 < f) (μ y₀ y₁ : ℝ) :
    OrdConnected (capZone f μ y₀ y₁ c) := by
  refine ⟨fun R₁ h1 R₂ h2 R hR => ?_⟩
  obtain ⟨h10, -, h1V, -⟩ := h1
  obtain ⟨h20, h2N, -, h2z⟩ := h2
  have hR0 : 0 < R := lt_of_lt_of_le h10 hR.1
  have hRN : sqNorm f c R < f ^ 2 := by
    rw [sqNorm_lt_iff hc hf hR0]
    rw [sqNorm_lt_iff hc hf h20] at h2N
    exact lt_of_le_of_lt hR.2 h2N
  refine ⟨hR0, hRN, lt_of_lt_of_le h1V (sqIm_le_sqIm hc f h10 hR.1), ?_⟩
  by_cases hV : sqIm f c R < y₁ ^ 2
  · exact Or.inl hV
  · right
    rcases h2z with h | h
    · exact absurd (lt_of_le_of_lt (sqIm_le_sqIm hc f hR0 hR.2) h) hV
    · exact lt_of_lt_of_le h (sqRe_le_sqRe hc hR0 hR.2 hRN.le h2N.le)

/-- Above the zone the cap function is at least `μ`: where the height is at least `y₁` and the
real part at most `2 μ` in absolute value. -/
theorem le_capG_of_le {κ : ℝ → ℝ} {y₀ y₁ : ℝ} (hμ : 0 < μ) (hc : |c| ≤ 1)
    (hκm : MonotoneOn κ (Ici y₀)) (hy : y₀ ≤ y₁) (hκ1 : 4 * μ ≤ κ y₁)
    (hV : y₁ ^ 2 ≤ sqIm f c R) (hU : sqRe f c R ≤ 4 * μ ^ 2) : μ ≤ capG κ μ f c R := by
  have h1 : y₁ ≤ √(sqIm f c R) := Real.le_sqrt_of_sq_le hV
  have h2 : κ y₁ ≤ κ (√(sqIm f c R)) := hκm (mem_Ici.2 hy) (mem_Ici.2 (hy.trans h1)) h1
  have h3 := sqAbs_le hμ (sqRe_nonneg hc f R)
  have h4 : √(sqRe f c R) ≤ 2 * μ := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  unfold capG
  linarith

/-- **A zero of the cap function in the zone of a ray.**  On a ray which leaves the circle
through the centres at a point with real part less than `h - μ / 2` in absolute value, the cap
function takes every value `e` with `|e| ≤ μ / 2` in the zone: it is less than `- μ / 2` where
the ray enters the zone and more than `μ / 2` where it leaves it. -/
theorem exists_mem_capZone_capG_eq {κ : ℝ → ℝ} {y₀ y₁ y₂ h e : ℝ} (hf : 0 < f) (hμ : 0 < μ)
    (hy₀ : 2 * μ ≤ y₀) (hy₁ : y₀ + 4 * μ ≤ y₁) (hy₂ : y₁ ≤ y₂) (hh : 7 / 2 * μ ≤ h)
    (hfh : (h - μ / 2) ^ 2 + y₂ ^ 2 ≤ f ^ 2) (hκ : Continuous κ) (hκ0 : κ y₀ = 0)
    (hκm : MonotoneOn κ (Ici y₀)) (hκ1 : 4 * μ ≤ κ y₁) (hκh : ∀ y, y₂ ≤ y → κ y = h)
    (hc : |c| ≤ 1) (hc0 : c < 0) (hcs : f ^ 2 * (1 - c ^ 2) < (h - μ / 2) ^ 2)
    (he : |e| ≤ μ / 2) : ∃ R ∈ capZone f μ y₀ y₁ c, capG κ μ f c R = e := by
  have hy₀0 : 0 < y₀ := by linarith
  have hy₁0 : 0 < y₁ := by linarith
  have hRc : 0 < -(2 * f ^ 2 * c) := by
    have : 0 < f ^ 2 := by positivity
    nlinarith
  have hVc : Continuous (sqIm f c) := continuous_sqIm_comp continuous_const continuous_id f
  have hUc : Continuous (sqRe f c) := continuous_sqRe_comp continuous_const continuous_id f
  have hGc : Continuous (capG κ μ f c) :=
    continuous_capG_comp hκ continuous_const continuous_id μ f
  have hy01 : y₀ ^ 2 < y₁ ^ 2 := by nlinarith
  have hy12 : y₁ ^ 2 ≤ y₂ ^ 2 := by nlinarith
  have hVRc : y₂ ^ 2 < sqIm f c (-(2 * f ^ 2 * c)) := by
    rw [sqIm_neg_mul]
    nlinarith
  -- the radius at which the ray reaches the height `y₀`
  obtain ⟨a, ⟨ha0, haRc⟩, hVa⟩ : ∃ a ∈ Ioo 0 (-(2 * f ^ 2 * c)), sqIm f c a = y₀ ^ 2 := by
    have h := intermediate_value_Ioo hRc.le hVc.continuousOn
    rw [sqIm_zero] at h
    exact h ⟨by positivity, by linarith⟩
  -- the radius at which the ray leaves the zone
  set A : Set ℝ := {R | a ≤ R ∧ R ≤ -(2 * f ^ 2 * c) ∧
    (R = -(2 * f ^ 2 * c) ∨ y₁ ^ 2 ≤ sqIm f c R ∧ sqRe f c R ≤ 4 * μ ^ 2)} with hA
  have hAcl : IsClosed A := by
    refine (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter ?_)
    exact (isClosed_eq continuous_id continuous_const).union
      ((isClosed_le continuous_const hVc).inter (isClosed_le hUc continuous_const))
  have hAne : A.Nonempty := ⟨_, haRc.le, le_rfl, Or.inl rfl⟩
  have hAbdd : BddBelow A := ⟨a, fun R hR => hR.1⟩
  obtain ⟨hab, hbRc, hb⟩ := hAcl.csInf_mem hAne hAbdd
  set b := sInf A with hbdef
  have hab' : a < b := by
    refine lt_of_le_of_ne hab fun h => ?_
    rcases hb with hb | hb
    · rw [← h] at hb
      exact haRc.ne hb
    · rw [← h, hVa] at hb
      linarith [hb.1]
  have hzone : ∀ R ∈ Ioo a b, R ∈ capZone f μ y₀ y₁ c := by
    intro R hR
    have hR0 : 0 < R := ha0.trans hR.1
    refine ⟨hR0, (sqNorm_lt_iff hc hf hR0).2 (lt_of_lt_of_le hR.2 hbRc), ?_, ?_⟩
    · rw [← hVa]
      exact sqIm_lt_sqIm hc f ha0 hR.1 (by rw [hVa]; positivity)
    · by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact not_le.2 hR.2 (csInf_le hAbdd ⟨hR.1.le, hR.2.le.trans hbRc, Or.inr hcon⟩)
  have hGa : capG κ μ f c a ≤ -μ := by
    unfold capG
    rw [hVa, Real.sqrt_sq hy₀0.le, hκ0]
    linarith [le_sqAbs hμ (sqRe_nonneg hc f a)]
  have hGb : μ / 2 < capG κ μ f c b := by
    rcases hb with hb | hb
    · rw [hb]
      unfold capG
      rw [hκh _ (Real.le_sqrt_of_sq_le hVRc.le), sqRe_neg_mul]
      have hU0 : 0 ≤ f ^ 2 * (1 - c ^ 2) := by
        rw [← sqRe_neg_mul]
        exact sqRe_nonneg hc f _
      by_cases hU : 2 * μ ^ 2 ≤ f ^ 2 * (1 - c ^ 2)
      · rw [sqAbs_of_le hμ hU]
        have : √(f ^ 2 * (1 - c ^ 2)) < h - μ / 2 := by
          rw [Real.sqrt_lt' (by linarith)]
          exact hcs
        linarith
      · have h1 := sqAbs_le hμ hU0
        have h2 : √(f ^ 2 * (1 - c ^ 2)) < 2 * μ := by
          rw [Real.sqrt_lt' (by positivity)]
          nlinarith [sq_nonneg μ]
        linarith
    · linarith [le_capG_of_le hμ hc hκm (by linarith : y₀ ≤ y₁) hκ1 hb.1 hb.2]
  obtain ⟨he1, he2⟩ := abs_le.1 he
  obtain ⟨R, hR, hGR⟩ := intermediate_value_Ioo hab'.le hGc.continuousOn
    (show e ∈ Ioo (capG κ μ f c a) (capG κ μ f c b) from ⟨by linarith, by linarith⟩)
  exact ⟨R, hzone R hR, hGR⟩

/-! ### The radii of a rounded turn-back -/

/-- **The radii of a rounded turn-back.**  Let `κ` be the centre line of a turn-back: smooth,
zero at the height `y₀`, of slope `1` over `[y₀, y₁]`, increasing above `y₀` and constant equal
to `h` above `y₂`; the turn-back of width `μ` is the set of the points `W` of height
`|im W| > y₀` whose cap function `κ |im W| - μ * smoothAbs (re W / μ)` is at most `μ / 2` in
absolute value, and above the height `y₂` it consists of the two vertical strips
`||re W| - h| ≤ μ / 2`.  Let `c s` be the cosine of the angle of the ray `s`, and `Win` an open
set of rays which leave the circle through the centres `± f` between the two strips.  Let
`Core ⊆ Win` be closed, and `ρ₁ ≤ ρ₂` smooth radii which, on the rays of `Win` outside `Core`,
are the radii at which the ray enters and leaves the outer strip, above the height `y₂`.

Then there are smooth radii `r₁ < r₂`, equal to `ρ₁` and `ρ₂` outside `Core`, such that on every
ray of `Win` the turn-back is, inside the circle through the centres, exactly the part of the
ray between the radii `r₁` and `r₂`. -/
theorem exists_capRadii {κ c ρ₁ ρ₂ : ℝ → ℝ} {Win Core : Set ℝ} {y₀ y₁ y₂ h : ℝ} (hf : 0 < f)
    (hμ : 0 < μ) (hy₀ : 2 * μ ≤ y₀) (hy₁ : y₀ + 4 * μ ≤ y₁) (hy₂ : y₁ ≤ y₂)
    (hh : 7 / 2 * μ ≤ h) (hfh : (h - μ / 2) ^ 2 + y₂ ^ 2 ≤ f ^ 2)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ y₀ = 0) (hκ1 : ∀ y, y₀ ≤ y → y ≤ y₁ → deriv κ y = 1)
    (hκ' : ∀ y, y₀ ≤ y → 0 ≤ deriv κ y) (hκh : ∀ y, y₂ ≤ y → κ y = h)
    (hc : ContDiff ℝ ∞ c) (hcper : ∀ s, c (s + 1) = c s) (hc1 : ∀ s, |c s| ≤ 1)
    (hWin : IsOpen Win) (hWinper : ∀ s, s + 1 ∈ Win ↔ s ∈ Win)
    (hWin' : ∀ s ∈ Win, c s < 0 ∧ f ^ 2 * (1 - c s ^ 2) < (h - μ / 2) ^ 2)
    (hCore : IsClosed Core) (hCoreWin : Core ⊆ Win)
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (hρ₁per : ∀ s, ρ₁ (s + 1) = ρ₁ s)
    (hρ₂ : ContDiff ℝ ∞ ρ₂) (hρ₂per : ∀ s, ρ₂ (s + 1) = ρ₂ s)
    (hρ : ∀ s ∈ Win, s ∉ Core → 0 < ρ₁ s ∧ ρ₁ s ≤ ρ₂ s ∧ ρ₂ s < -(2 * f ^ 2 * c s) ∧
      sqRe f (c s) (ρ₁ s) = (h + μ / 2) ^ 2 ∧ sqRe f (c s) (ρ₂ s) = (h - μ / 2) ^ 2 ∧
      y₂ ^ 2 ≤ sqIm f (c s) (ρ₁ s)) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧ (∀ s, r₁ (s + 1) = r₁ s) ∧
      (∀ s, r₂ (s + 1) = r₂ s) ∧ (∀ s, s ∉ Core → r₁ s = ρ₁ s ∧ r₂ s = ρ₂ s) ∧
      ∀ s ∈ Win, 0 < r₁ s ∧ r₁ s < r₂ s ∧ r₂ s < -(2 * f ^ 2 * c s) ∧
        ∀ R, 0 < R → R < -(2 * f ^ 2 * c s) →
          ((y₀ ^ 2 < sqIm f (c s) R ∧ |capG κ μ f (c s) R| ≤ μ / 2) ↔
            (r₁ s ≤ R ∧ R ≤ r₂ s)) := by
  have hy₀0 : 0 < y₀ := by linarith
  have hy₀₁ : y₀ ≤ y₁ := by linarith
  have hy02 : y₀ ^ 2 < y₂ ^ 2 := by nlinarith
  have hκd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hκm : MonotoneOn κ (Ici y₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici y₀) hκ.continuous.continuousOn hκd.differentiableOn
      fun x hx => hκ' x (by rw [interior_Ici] at hx; exact (mem_Ioi.1 hx).le)
  have hκy₁ : 4 * μ ≤ κ y₁ := by
    obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope κ (by linarith : y₀ < y₁)
      hκ.continuous.continuousOn hκd.differentiableOn
    rw [hκ1 ξ hξ.1.le hξ.2.le, hκ0, eq_div_iff (by linarith)] at hξ'
    linarith
  -- the zone
  set Z : Set (ℝ × ℝ) := {p | p.1 ∈ Win ∧ p.2 ∈ capZone f μ y₀ y₁ (c p.1)} with hZdef
  have hcc : Continuous fun p : ℝ × ℝ => c p.1 := hc.continuous.comp continuous_fst
  have hZopen : IsOpen Z := by
    have hN := continuous_sqNorm_comp hcc continuous_snd f
    have hV := continuous_sqIm_comp hcc continuous_snd f
    have hU := continuous_sqRe_comp hcc continuous_snd f
    exact (hWin.preimage continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt hN continuous_const).inter ((isOpen_lt continuous_const hV).inter
        ((isOpen_lt hV continuous_const).union (isOpen_lt continuous_const hU)))))
  have hfib : ∀ s ∈ Win, {R | (s, R) ∈ Z} = capZone f μ y₀ y₁ (c s) := by
    intro s hs
    ext R
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  have hconn : ∀ s, OrdConnected {R | (s, R) ∈ Z} := by
    intro s
    by_cases hs : s ∈ Win
    · rw [hfib s hs]
      exact ordConnected_capZone (hc1 s) hf μ y₀ y₁
    · have : {R | (s, R) ∈ Z} = ∅ := eq_empty_of_forall_notMem fun R h => hs h.1
      rw [this]
      exact ordConnected_empty
  have hZper : ∀ s R, (s + 1, R) ∈ Z ↔ (s, R) ∈ Z := fun s R => by
    change s + 1 ∈ Win ∧ R ∈ capZone f μ y₀ y₁ (c (s + 1)) ↔
      s ∈ Win ∧ R ∈ capZone f μ y₀ y₁ (c s)
    rw [hWinper, hcper]
  have hzero : ∀ s ∈ Win, ∀ e : ℝ, |e| ≤ μ / 2 →
      ∃ R, (s, R) ∈ Z ∧ capG κ μ f (c s) R = e := by
    intro s hs e he
    obtain ⟨R, hR, hGR⟩ := exists_mem_capZone_capG_eq hf hμ hy₀ hy₁ hy₂ hh hfh hκ.continuous
      hκ0 hκm hκy₁ hκh (hc1 s) (hWin' s hs).1 (hWin' s hs).2 he
    exact ⟨R, ⟨hs, hR⟩, hGR⟩
  -- a radius for each of the two edges
  have key : ∀ e : ℝ, |e| ≤ μ / 2 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ s, ρ (s + 1) = ρ s) →
      (∀ s ∈ Win, s ∉ Core → (s, ρ s) ∈ Z ∧ capG κ μ f (c s) (ρ s) = e) →
      ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ s, r (s + 1) = r s) ∧ (∀ s, s ∉ Core → r s = ρ s) ∧
        ∀ s R, (s, R) ∈ Z → (s, r s) ∈ Z ∧ capG κ μ f (c s) (r s) = e ∧
          (e ≤ capG κ μ f (c s) R ↔ r s ≤ R) ∧ (capG κ μ f (c s) R ≤ e ↔ R ≤ r s) := by
    intro e he ρ hρs hρper hρag
    have hGs : ∀ p ∈ Z, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => capG κ μ f (c q.1) q.2 - e) p := by
      intro p hp
      exact (contDiffAt_capG_comp hκ hc hμ (hc1 p.1)
        (lt_of_le_of_lt (sq_nonneg y₀) hp.2.2.2.1)).sub contDiffAt_const
    have hd : ∀ p ∈ Z,
        0 < fderiv ℝ (fun q : ℝ × ℝ => capG κ μ f (c q.1) q.2 - e) p ((0 : ℝ), (1 : ℝ)) := by
      rintro ⟨s, R⟩ hp
      obtain ⟨-, hR0, hRN, hRV, hRz⟩ := id hp
      have hV0 : 0 < sqIm f (c s) R := lt_of_le_of_lt (sq_nonneg y₀) hRV
      have h1 : HasDerivAt (fun R' => capG κ μ f (c s) R' - e) _ R :=
        (hasDerivAt_capG hμ (hc1 s) hR0 hV0 (hκd _)).sub_const e
      have h2 : HasDerivAt (fun R' : ℝ => ((s, R') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) R :=
        (hasDerivAt_const R s).prodMk (hasDerivAt_id R)
      have h3 := ((hGs (s, R) hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt R h2
      rw [h3.unique h1]
      exact capG_deriv_pos hμ (hc1 s) hR0 hy₀ hy₀₁ hκ1 hκ' hRV hRN hRz
    obtain ⟨r, hr, hrper, hrρ, hrZ⟩ := Skein.PlanarAnnuli.exists_radius_of_forall_zero
      (G := fun q : ℝ × ℝ => capG κ μ f (c q.1) q.2 - e) hZopen hconn hZper hCore
      (fun s hs => (hzero s (hCoreWin hs) e he).imp fun R hR => hR.1) hρs hρper hGs hd
      (fun s R _ => by simp only [hcper])
      (fun s R hsR => by
        obtain ⟨R', hR', hG'⟩ := hzero s hsR.1 e he
        exact ⟨R', hR', sub_eq_zero.2 hG'⟩)
      (fun s R hsR hs => by
        obtain ⟨h1, h2⟩ := hρag s hsR.1 hs
        exact ⟨h1, sub_eq_zero.2 h2⟩)
    refine ⟨r, hr, hrper, hrρ, fun s R hsR => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hrZ s R hsR
    exact ⟨h1, sub_eq_zero.1 h2, by simpa only [sub_nonneg] using h3,
      by simpa only [sub_nonpos] using h4⟩
  -- the strips outside the core
  have hstrip : ∀ s ∈ Win, s ∉ Core →
      ((s, ρ₁ s) ∈ Z ∧ capG κ μ f (c s) (ρ₁ s) = -(μ / 2)) ∧
        ((s, ρ₂ s) ∈ Z ∧ capG κ μ f (c s) (ρ₂ s) = μ / 2) := by
    intro s hs hsC
    obtain ⟨h0, h12, h2c, hU1, hU2, hV1⟩ := hρ s hs hsC
    have h20 : 0 < ρ₂ s := lt_of_lt_of_le h0 h12
    have hV2 : y₂ ^ 2 ≤ sqIm f (c s) (ρ₂ s) := hV1.trans (sqIm_le_sqIm (hc1 s) f h0 h12)
    have hS1 : sqAbs μ ((h + μ / 2) ^ 2) = h + μ / 2 := by
      rw [sqAbs_of_le hμ (by nlinarith), Real.sqrt_sq (by linarith)]
    have hS2 : sqAbs μ ((h - μ / 2) ^ 2) = h - μ / 2 := by
      rw [sqAbs_of_le hμ (by nlinarith), Real.sqrt_sq (by linarith)]
    refine ⟨⟨⟨hs, h0, (sqNorm_lt_iff (hc1 s) hf h0).2 (lt_of_le_of_lt h12 h2c),
      lt_of_lt_of_le hy02 hV1, Or.inr ?_⟩, ?_⟩, ⟨⟨hs, h20, (sqNorm_lt_iff (hc1 s) hf h20).2 h2c,
      lt_of_lt_of_le hy02 hV2, Or.inr ?_⟩, ?_⟩⟩
    · rw [hU1]
      nlinarith
    · unfold capG
      rw [hκh _ (Real.le_sqrt_of_sq_le hV1), hU1, hS1]
      ring
    · rw [hU2]
      nlinarith
    · unfold capG
      rw [hκh _ (Real.le_sqrt_of_sq_le hV2), hU2, hS2]
      ring
  have hμ2 : |(-(μ / 2))| ≤ μ / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have hμ2' : |μ / 2| ≤ μ / 2 := by rw [abs_of_pos (by positivity)]
  obtain ⟨r₁, hr₁, hr₁per, hr₁ρ, hr₁Z⟩ := key (-(μ / 2)) hμ2 ρ₁ hρ₁ hρ₁per
    fun s hs hsC => (hstrip s hs hsC).1
  obtain ⟨r₂, hr₂, hr₂per, hr₂ρ, hr₂Z⟩ := key (μ / 2) hμ2' ρ₂ hρ₂ hρ₂per
    fun s hs hsC => (hstrip s hs hsC).2
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, fun s hs => ⟨hr₁ρ s hs, hr₂ρ s hs⟩, fun s hs => ?_⟩
  obtain ⟨R₀, hR₀, -⟩ := hzero s hs 0 (by rw [abs_zero]; positivity)
  obtain ⟨h1Z, h1G, -, -⟩ := hr₁Z s R₀ hR₀
  obtain ⟨h2Z, h2G, -, -⟩ := hr₂Z s R₀ hR₀
  have h12 : r₁ s < r₂ s := by
    refine lt_of_le_of_ne ((hr₂Z s (r₁ s) h1Z).2.2.2.1 (by rw [h1G]; linarith)) fun h => ?_
    rw [h, h2G] at h1G
    linarith
  have h2c : r₂ s < -(2 * f ^ 2 * c s) := (sqNorm_lt_iff (hc1 s) hf h2Z.2.1).1 h2Z.2.2.1
  refine ⟨h1Z.2.1, h12, h2c, fun R hR0 hRc => ?_⟩
  have hRN : sqNorm f (c s) R < f ^ 2 := (sqNorm_lt_iff (hc1 s) hf hR0).2 hRc
  by_cases hRZ : R ∈ capZone f μ y₀ y₁ (c s)
  · have hsR : (s, R) ∈ Z := ⟨hs, hRZ⟩
    rw [abs_le, ← (hr₁Z s R hsR).2.2.1, ← (hr₂Z s R hsR).2.2.2]
    exact ⟨fun h => h.2, fun h => ⟨hRZ.2.2.1, h⟩⟩
  · by_cases hV : y₀ ^ 2 < sqIm f (c s) R
    · have hcon : y₁ ^ 2 ≤ sqIm f (c s) R ∧ sqRe f (c s) R ≤ 4 * μ ^ 2 := by
        by_contra hcon
        refine hRZ ⟨hR0, hRN, hV, ?_⟩
        by_contra hcon'
        rw [not_or, not_lt, not_lt] at hcon'
        exact hcon hcon'
      have hG := le_capG_of_le hμ (hc1 s) hκm hy₀₁ hκy₁ hcon.1 hcon.2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (abs_le.1 h.2).2
        linarith
      · exfalso
        have hV2 := sqIm_le_sqIm (hc1 s) f hR0 h.2
        have hU2 := sqRe_le_sqRe (hc1 s) hR0 h.2 hRN.le h2Z.2.2.1.le
        rcases h2Z.2.2.2.2 with h' | h'
        · linarith [hcon.1]
        · linarith [hcon.2]
    · refine ⟨fun h => absurd h.1 hV, fun h => ?_⟩
      exfalso
      have hV1 := sqIm_le_sqIm (hc1 s) f h1Z.2.1 h.1
      exact hV (lt_of_lt_of_le h1Z.2.2.2.1 hV1)

/-! ### The vertical strips -/

section Vert

variable {d : ℝ}

/-- Inside the circle through the centres, the real part along a ray is at most `d` in absolute
value from the radius `vertRadius f d α` on. -/
theorem sqRe_le_iff_vertRadius_le (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) (hr : 0 < r) (hr' : r ≤ -(2 * f ^ 2 * Real.cos α)) :
    sqRe f (Real.cos α) r ≤ d ^ 2 ↔ vertRadius f d α ≤ r := by
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_pow_nat_eq
    ((r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) (n := 2) two_pos
  rw [← (re_sq_eq_sqRe hW).1, ← abs_re_le_iff_vertRadius_le hd hdf hα hs hr hr' hW, sq_le_sq,
    abs_of_pos hd]

/-- Inside the circle through the centres, the real part along a ray is less than `d` in
absolute value beyond the radius `vertRadius f d α`. -/
theorem sqRe_lt_iff_vertRadius_lt (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) (hr : 0 < r) (hr' : r ≤ -(2 * f ^ 2 * Real.cos α)) :
    sqRe f (Real.cos α) r < d ^ 2 ↔ vertRadius f d α < r := by
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_pow_nat_eq
    ((r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) (n := 2) two_pos
  rw [← (re_sq_eq_sqRe hW).1, ← abs_re_lt_iff_vertRadius_lt hd hdf hα hs hr hr' hW, sq_lt_sq,
    abs_of_pos hd]

/-- A ray which leaves the circle through the centres at a point of real part less than `d` in
absolute value crosses the vertical lines at the distance `d` from the imaginary axis strictly
inside the circle. -/
theorem vertRadius_lt_neg_mul_cos (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) : vertRadius f d α < -(2 * f ^ 2 * Real.cos α) := by
  have hf : 0 < f := hd.trans hdf
  have hRc : 0 < -(2 * f ^ 2 * Real.cos α) := by
    have : 0 < f ^ 2 := by positivity
    nlinarith
  rw [← sqRe_lt_iff_vertRadius_lt hd hdf hα hs hRc le_rfl, sqRe_neg_mul, ← Real.sin_sq]
  exact hs

/-- At the radius `vertRadius f d α` the real part is `d` in absolute value. -/
theorem sqRe_vertRadius (hd : 0 < d) (hdf : d < f) (hα : Real.cos α < 0)
    (hs : f ^ 2 * Real.sin α ^ 2 < d ^ 2) : sqRe f (Real.cos α) (vertRadius f d α) = d ^ 2 := by
  have h0 := vertRadius_pos hd hdf hα
  have h1 := (vertRadius_lt_neg_mul_cos hd hdf hα hs).le
  refine le_antisymm ((sqRe_le_iff_vertRadius_le hd hdf hα hs h0 h1).2 le_rfl)
    (not_lt.1 fun h => ?_)
  exact lt_irrefl _ ((sqRe_lt_iff_vertRadius_lt hd hdf hα hs h0 h1).1 h)

/-- A lower bound for the height at which a ray crosses the vertical lines at the distance `d`
from the imaginary axis. -/
theorem le_sqIm_of_sqRe_eq (hc : |c| ≤ 1) (hc0 : c < 0) (hR : 0 ≤ R) (hdf : d ^ 2 ≤ f ^ 2)
    (hU : sqRe f c R = d ^ 2) : (f ^ 2 - d ^ 2) ^ 2 * (1 - c ^ 2) ≤ 4 * d ^ 2 * sqIm f c R := by
  have h1 := sqRe_sub_sqIm f c R
  have h2 := sqRe_add_sqIm f c R
  have h3 := sqNorm_sq hc f R
  have hV := sqIm_nonneg hc f R
  have hc1 : c ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg c) hc
  have hc' : -1 ≤ c := (abs_le.1 hc).1
  -- `4 U V = R² (1 - c²)` and `R ≥ f² - d²`
  have h4 : 4 * sqRe f c R * sqIm f c R = R ^ 2 * (1 - c ^ 2) := by
    have : sqNorm f c R ^ 2 - (R * c + f ^ 2) ^ 2 = R ^ 2 * (1 - c ^ 2) := by
      rw [h3]
      ring
    rw [← this, ← h1, ← h2]
    ring
  have h5 : f ^ 2 - d ^ 2 ≤ R := by
    have : f ^ 2 - d ^ 2 ≤ R * (-c) := by linarith
    nlinarith
  rw [hU] at h4
  rw [h4]
  have h6 : (f ^ 2 - d ^ 2) ^ 2 ≤ R ^ 2 := by nlinarith
  nlinarith

end Vert

/-- **The radii of a rounded turn-back between two vertical strips.**  The statement of
`exists_capRadii` for the rays of the angles `α s`, with the radii `ρ₁`, `ρ₂` given on the rays
of `Win` outside `Core` as the radii at which the rays cross the vertical lines at the distances
`h + μ / 2` and `h - μ / 2` from the imaginary axis, and in terms of the points `W` of the rays:
on every ray of `Win` the points of the turn-back inside the circle through the centres are
those of radius between `r₁` and `r₂`. -/
theorem exists_capRadii_vert {κ α ρ₁ ρ₂ : ℝ → ℝ} {Win Core : Set ℝ} {y₀ y₁ y₂ h : ℝ}
    (hμ : 0 < μ) (hy₀ : 2 * μ ≤ y₀) (hy₁ : y₀ + 4 * μ ≤ y₁) (hy₂ : y₁ ≤ y₂)
    (hh : 7 / 2 * μ ≤ h) (hhf : h + μ / 2 < f) (hfh : (h - μ / 2) ^ 2 + y₂ ^ 2 ≤ f ^ 2)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ y₀ = 0) (hκ1 : ∀ y, y₀ ≤ y → y ≤ y₁ → deriv κ y = 1)
    (hκ' : ∀ y, y₀ ≤ y → 0 ≤ deriv κ y) (hκh : ∀ y, y₂ ≤ y → κ y = h)
    (hα : ContDiff ℝ ∞ α) (hαper : ∀ s, Real.cos (α (s + 1)) = Real.cos (α s))
    (hWin : IsOpen Win) (hWinper : ∀ s, s + 1 ∈ Win ↔ s ∈ Win)
    (hWin' : ∀ s ∈ Win, Real.cos (α s) < 0 ∧
      f ^ 2 * Real.sin (α s) ^ 2 < (h - μ / 2) ^ 2)
    (hCore : IsClosed Core) (hCoreWin : Core ⊆ Win)
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (hρ₁per : ∀ s, ρ₁ (s + 1) = ρ₁ s)
    (hρ₂ : ContDiff ℝ ∞ ρ₂) (hρ₂per : ∀ s, ρ₂ (s + 1) = ρ₂ s)
    (hρ : ∀ s ∈ Win, s ∉ Core → ρ₁ s = vertRadius f (h + μ / 2) (α s) ∧
      ρ₂ s = vertRadius f (h - μ / 2) (α s) ∧
      4 * (h + μ / 2) ^ 2 * y₂ ^ 2 ≤ (f ^ 2 - (h + μ / 2) ^ 2) ^ 2 * Real.sin (α s) ^ 2) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧ (∀ s, r₁ (s + 1) = r₁ s) ∧
      (∀ s, r₂ (s + 1) = r₂ s) ∧ (∀ s, s ∉ Core → r₁ s = ρ₁ s ∧ r₂ s = ρ₂ s) ∧
      ∀ s ∈ Win, 0 < r₁ s ∧ r₁ s < r₂ s ∧ r₂ s < -(2 * f ^ 2 * Real.cos (α s)) ∧
        ∀ (R : ℝ) (W : ℂ), 0 < R → R < -(2 * f ^ 2 * Real.cos (α s)) →
          W ^ 2 = (R : ℂ) * Complex.exp (α s * Complex.I) + (f : ℂ) ^ 2 →
          ((y₀ < |W.im| ∧ |κ |W.im| - μ * smoothAbs (W.re / μ)| ≤ μ / 2) ↔
            (r₁ s ≤ R ∧ R ≤ r₂ s)) := by
  have hd₂ : 0 < h - μ / 2 := by linarith
  have hd₁ : 0 < h + μ / 2 := by linarith
  have hf : 0 < f := hd₁.trans hhf
  have hy₀0 : 0 ≤ y₀ := by linarith
  have hρ' : ∀ s ∈ Win, s ∉ Core → 0 < ρ₁ s ∧ ρ₁ s ≤ ρ₂ s ∧
      ρ₂ s < -(2 * f ^ 2 * Real.cos (α s)) ∧
      sqRe f (Real.cos (α s)) (ρ₁ s) = (h + μ / 2) ^ 2 ∧
      sqRe f (Real.cos (α s)) (ρ₂ s) = (h - μ / 2) ^ 2 ∧
      y₂ ^ 2 ≤ sqIm f (Real.cos (α s)) (ρ₁ s) := by
    intro s hs hsC
    obtain ⟨hα0, hαs⟩ := hWin' s hs
    obtain ⟨e1, e2, hy⟩ := hρ s hs hsC
    have hs₁ : f ^ 2 * Real.sin (α s) ^ 2 < (h + μ / 2) ^ 2 := by nlinarith
    have hU1 := sqRe_vertRadius hd₁ hhf hα0 hs₁
    have hR1 := vertRadius_pos hd₁ hhf hα0
    rw [e1, e2]
    refine ⟨hR1, (vertRadius_lt_vertRadius hd₂ (by linarith) hhf hα0 hαs.le).le,
      vertRadius_lt_neg_mul_cos hd₂ (by linarith) hα0 hαs, hU1,
      sqRe_vertRadius hd₂ (by linarith) hα0 hαs, ?_⟩
    have h5 := le_sqIm_of_sqRe_eq (Real.abs_cos_le_one _) hα0 hR1.le (by nlinarith) hU1
    rw [← Real.sin_sq] at h5
    have h6 : 0 < 4 * (h + μ / 2) ^ 2 := by positivity
    nlinarith
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hrρ, hr⟩ := exists_capRadii
    (c := fun s => Real.cos (α s)) hf hμ hy₀ hy₁ hy₂ hh hfh hκ hκ0 hκ1 hκ' hκh
    (Real.contDiff_cos.comp hα) hαper (fun s => Real.abs_cos_le_one _) hWin hWinper
    (fun s hs => ⟨(hWin' s hs).1, by rw [← Real.sin_sq]; exact (hWin' s hs).2⟩)
    hCore hCoreWin hρ₁ hρ₁per hρ₂ hρ₂per hρ'
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hrρ, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hr s hs
  refine ⟨h1, h2, h3, fun R W hR0 hRc hW => ?_⟩
  rw [← h4 R hR0 hRc, ← capG_eq κ hμ hW, ← (re_sq_eq_sqRe hW).2, ← sq_abs W.im,
    pow_lt_pow_iff_left₀ hy₀0 (abs_nonneg _) two_ne_zero]

end Skein.TwoCentre
