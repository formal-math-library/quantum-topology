/-
The rounded turn-backs of the neck in two-centre coordinates.
-/
import Canon.Lemmas.Skein.TwoCentre.CapRadii
import Canon.Lemmas.Skein.TwoStrand.TurnBacks

/-!
# Rounded turn-backs between horizontal strips in two-centre coordinates

Let `f > 0`, and describe the points `W` of the plane by the two-centre coordinates `(R, α)` of
`W ^ 2 - f ^ 2 = R * exp (α * I)`.  A rounded turn-back joins the two horizontal strips
`||im W| - h| ≤ μ / 2` on the side `|re W| > x₀` of the imaginary axis: it is the set of the
points with `|re W| ≥ x₀` at which the gauge `μ * smoothAbs (im W / μ) - κ |re W|` is at most
`μ / 2` in absolute value, for a centre line `κ` which vanishes at `x₀`, has the slope `1` over
`[x₀, x₁]` and increases beyond `x₀`.

This file shows that on the rays near the angle `π` such a turn-back is, inside the circle
through the two centres `± f`, the part of the ray between two radii which depend smoothly on
the ray, and which are the radii of the two strips on the rays which meet the turn-back only
where `κ` is constant.  It is the counterpart of `Canon/Lemmas/Skein/TwoCentre/CapRadii.lean`
with the real and the imaginary part exchanged: along a ray inside the circle the imaginary
part grows and the real part decreases, so that here the gauge is below `- μ` at the beginning
of the ray and above `μ` where the real part reaches `x₀`.

## Main definitions

* `Skein.TwoCentre.neckG κ μ f c R`: the gauge along the ray of cosine `c`, as a function of the
  radius `R` (`neckG_eq`).
* `Skein.TwoCentre.neckZone f μ x₀ x₁ c`: the zone of the ray in which the gauge increases.

## Main results

* `Skein.TwoCentre.neckG_deriv_pos`: the gauge has a positive derivative in the zone.
* `Skein.TwoCentre.ordConnected_neckZone`: the zone of a ray is an interval.
* `Skein.TwoCentre.exists_mem_neckZone_neckG_eq`: the gauge takes every value between `- μ / 2`
  and `μ / 2` in the zone.
* `Skein.TwoCentre.exists_neckRadii`: the two radii of the turn-back, in terms of the squares of
  the coordinates along the rays.
* `Skein.TwoCentre.exists_neckCapRadii`: the radii of the capped strips of the neck, whose
  centre line is `Skein.TwoStrand.legCentre`, in terms of the points of the rays.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Skein.TwoCentre

variable {f c μ R r α : ℝ} {W : ℂ}

/-! ### The gauge along a ray -/

/-- The gauge of a turn-back between horizontal strips along a ray: the rounded absolute value
of the imaginary part of the point, minus the distance `κ` of the centre line of the turn-back
from the real axis at the real part of the point.  The turn-back of width `μ` is the set where
its absolute value is at most `μ / 2`. -/
def neckG (κ : ℝ → ℝ) (μ f c R : ℝ) : ℝ :=
  sqAbs μ (sqIm f c R) - κ (√(sqRe f c R))

/-- The gauge of a point, from the polar coordinates of its image. -/
theorem neckG_eq (κ : ℝ → ℝ) (hμ : 0 < μ)
    (hW : W ^ 2 = (r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) :
    μ * smoothAbs (W.im / μ) - κ |W.re| = neckG κ μ f (Real.cos α) r := by
  obtain ⟨h1, h2⟩ := re_sq_eq_sqRe hW
  unfold neckG
  rw [← h1, ← h2, Real.sqrt_sq_eq_abs, mul_smoothAbs_div_eq hμ]

/-- At the radius `0` the point is one of the two centres `± f`: its real part is `± f`. -/
theorem sqRe_zero (f c : ℝ) : sqRe f c 0 = f ^ 2 := by
  unfold sqRe sqNorm
  rw [show (0 : ℝ) ^ 2 + 2 * 0 * f ^ 2 * c + f ^ 4 = (f ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg f)]
  ring

/-- The squared norm is positive where the real part does not vanish. -/
theorem sqNorm_pos_of_sqRe_pos (hc : |c| ≤ 1) (hU : 0 < sqRe f c R) : 0 < sqNorm f c R := by
  have h1 := sqRe_add_sqIm f c R
  have h2 := sqIm_nonneg hc f R
  linarith

/-- A point of a ray lies in the closed disc through the two centres up to the radius
`-2 f² c`. -/
theorem sqNorm_le_of_le (hc : |c| ≤ 1) (hf : 0 < f) (hR : 0 < R) (hRc : R ≤ -(2 * f ^ 2 * c)) :
    sqNorm f c R ≤ f ^ 2 := by
  rcases hRc.lt_or_eq with h | h
  · exact ((sqNorm_lt_iff hc hf hR).2 h).le
  · rw [h, sqNorm_neg_mul]

/-- The derivative of the gauge along a ray. -/
theorem hasDerivAt_neckG {κ : ℝ → ℝ} (hμ : 0 < μ) (hc : |c| ≤ 1) (hR : 0 < R)
    (hU : 0 < sqRe f c R) (hκ : DifferentiableAt ℝ κ (√(sqRe f c R))) :
    HasDerivAt (neckG κ μ f c)
      (((1 - deriv Real.smoothTransition (2 - sqIm f c R / μ ^ 2)) * sqIm f c R /
          sqAbs μ (sqIm f c R) * (sqNorm f c R + f ^ 2) +
        deriv κ (√(sqRe f c R)) * √(sqRe f c R) * (f ^ 2 - sqNorm f c R)) /
          (2 * R * sqNorm f c R)) R := by
  have hN := sqNorm_pos_of_sqRe_pos hc hU
  have hV := sqIm_nonneg hc f R
  have hS : 0 < sqAbs μ (sqIm f c R) := lt_of_lt_of_le hμ (le_sqAbs hμ hV)
  have h2 := (hasDerivAt_sqRe hc hR hN).sqrt hU.ne'
  have h3 := hκ.hasDerivAt.comp R h2
  have h4 := (hasDerivAt_sqAbs hμ hV).comp R (hasDerivAt_sqIm hc hR hN)
  have h5 := h4.sub h3
  have hq0 : 0 < √(sqRe f c R) := Real.sqrt_pos.2 hU
  have hq2 : sqRe f c R = √(sqRe f c R) * √(sqRe f c R) := (Real.mul_self_sqrt hU.le).symm
  refine h5.congr_deriv ?_
  generalize deriv κ (√(sqRe f c R)) = k
  generalize deriv Real.smoothTransition (2 - sqIm f c R / μ ^ 2) = T
  generalize sqAbs μ (sqIm f c R) = S at hS ⊢
  generalize sqIm f c R = V
  generalize sqNorm f c R = N at hN ⊢
  generalize √(sqRe f c R) = q at hq0 hq2 ⊢
  rw [hq2]
  field_simp
  ring

/-- **The gauge increases along the rays.**  In the zone where the real part is more than
`x₀ ≥ 2 μ` in absolute value, the point lies inside the circle through the two centres, and
either the real part is less than `x₁` or the imaginary part is more than `2 μ` in absolute
value, the derivative of the gauge along the ray is positive, when the centre line `κ` has the
slope `1` over `[x₀, x₁]` and a non-negative slope beyond `x₀`, and `x₁` is small against
`f`. -/
theorem neckG_deriv_pos {κ : ℝ → ℝ} {x₀ x₁ : ℝ} (hμ : 0 < μ) (hc : |c| ≤ 1) (hR : 0 < R)
    (hx₀ : 2 * μ ≤ x₀) (hx₁ : x₀ ≤ x₁) (hfx : 7 * (x₁ ^ 2 + 2 * μ ^ 2) ≤ f ^ 2)
    (hκ1 : ∀ y, x₀ ≤ y → y ≤ x₁ → deriv κ y = 1) (hκ' : ∀ y, x₀ ≤ y → 0 ≤ deriv κ y)
    (hU : x₀ ^ 2 < sqRe f c R) (hN : sqNorm f c R < f ^ 2)
    (hzone : sqRe f c R < x₁ ^ 2 ∨ 4 * μ ^ 2 < sqIm f c R) :
    0 < ((1 - deriv Real.smoothTransition (2 - sqIm f c R / μ ^ 2)) * sqIm f c R /
          sqAbs μ (sqIm f c R) * (sqNorm f c R + f ^ 2) +
        deriv κ (√(sqRe f c R)) * √(sqRe f c R) * (f ^ 2 - sqNorm f c R)) /
          (2 * R * sqNorm f c R) := by
  have hx₀0 : 0 ≤ x₀ := by linarith
  have hU0 : 0 < sqRe f c R := lt_of_le_of_lt (sq_nonneg x₀) hU
  have hN0 := sqNorm_pos_of_sqRe_pos hc hU0
  have hV := sqIm_nonneg hc f R
  have hq : x₀ < √(sqRe f c R) := Real.lt_sqrt_of_sq_lt hU
  have hadd := sqRe_add_sqIm f c R
  refine div_pos ?_ (by positivity)
  rcases hzone with h | h
  · have hq1 : √(sqRe f c R) < x₁ := (Real.sqrt_lt' (by linarith)).2 h
    rw [hκ1 _ hq.le hq1.le, one_mul]
    rcases le_total (2 * μ ^ 2) (sqIm f c R) with hV2 | hV2
    · rw [slope_sqAbs_of_le hμ hV2]
      have h1 : 0 ≤ √(sqIm f c R) * (sqNorm f c R + f ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (by nlinarith [sq_nonneg f])
      have h2 : 0 < √(sqRe f c R) * (f ^ 2 - sqNorm f c R) :=
        mul_pos (by linarith) (by linarith)
      linarith
    · have hE := neg_le_slope_sqAbs hμ hV
      have hNs : 7 * sqNorm f c R < f ^ 2 := by linarith
      nlinarith [mul_pos (by linarith : 0 < √(sqRe f c R) - 2 * μ)
          (by linarith : 0 < f ^ 2 - sqNorm f c R),
        mul_nonneg (by linarith : 0 ≤ (1 - deriv Real.smoothTransition
          (2 - sqIm f c R / μ ^ 2)) * sqIm f c R / sqAbs μ (sqIm f c R) + 3 / 2 * μ)
          (by linarith : 0 ≤ sqNorm f c R + f ^ 2),
        mul_pos hμ (by linarith : 0 < f ^ 2 - 7 * sqNorm f c R)]
  · rw [slope_sqAbs_of_le hμ (by nlinarith [sq_nonneg μ])]
    have hV0 : 0 < sqIm f c R := by nlinarith [sq_nonneg μ]
    have h1 : 0 < √(sqIm f c R) * (sqNorm f c R + f ^ 2) :=
      mul_pos (Real.sqrt_pos.2 hV0) (by nlinarith [sq_nonneg f])
    have h2 : 0 ≤ deriv κ (√(sqRe f c R)) * √(sqRe f c R) * (f ^ 2 - sqNorm f c R) :=
      mul_nonneg (mul_nonneg (hκ' _ hq.le) (by linarith)) (by linarith)
    linarith

/-! ### Continuity -/

/-- The gauge is continuous in the cosine and the radius. -/
theorem continuous_neckG_comp {X : Type*} [TopologicalSpace X] {κ : ℝ → ℝ} {a b : X → ℝ}
    (hκ : Continuous κ) (ha : Continuous a) (hb : Continuous b) (μ f : ℝ) :
    Continuous fun x => neckG κ μ f (a x) (b x) := by
  unfold neckG
  exact ((continuous_sqAbs μ).comp (continuous_sqIm_comp ha hb f)).sub
    (hκ.comp (continuous_sqRe_comp ha hb f).sqrt)

/-- The gauge is smooth in the angle and the radius where the real part does not vanish. -/
theorem contDiffAt_neckG_comp {κ c : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hc : ContDiff ℝ ∞ c)
    (hμ : 0 < μ) {p : ℝ × ℝ} (hc1 : |c p.1| ≤ 1) (hU : 0 < sqRe f (c p.1) p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => neckG κ μ f (c q.1) q.2) p := by
  have hN0 := sqNorm_pos_of_sqRe_pos hc1 hU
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
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => κ (√(sqRe f (c q.1) q.2))) p :=
    hκ.contDiffAt.comp p (hUd.sqrt hU.ne')
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sqAbs μ (sqIm f (c q.1) q.2)) p := by
    unfold sqAbs
    refine ContDiffAt.sqrt ?_ ?_
    · exact hVd.add (contDiffAt_const.mul
        (Real.smoothTransition.contDiff.contDiffAt.comp p (contDiffAt_const.sub
          (hVd.div_const _))))
    · exact (lt_of_lt_of_le (by positivity)
        (sq_le_sqAbs_radicand hμ (sqIm_nonneg hc1 f p.2))).ne'
  exact h2.sub h1

/-! ### The zone of a ray -/

/-- The zone of the ray of cosine `c` in which the gauge increases: the radii at which the real
part is more than `x₀` in absolute value, the point lies inside the circle through the two
centres, and either the real part is less than `x₁` or the imaginary part is more than `2 μ` in
absolute value. -/
def neckZone (f μ x₀ x₁ c : ℝ) : Set ℝ :=
  {R | 0 < R ∧ sqNorm f c R < f ^ 2 ∧ x₀ ^ 2 < sqRe f c R ∧
    (sqRe f c R < x₁ ^ 2 ∨ 4 * μ ^ 2 < sqIm f c R)}

/-- The zone of a ray is an interval. -/
theorem ordConnected_neckZone (hc : |c| ≤ 1) (hf : 0 < f) (μ x₀ x₁ : ℝ) :
    OrdConnected (neckZone f μ x₀ x₁ c) := by
  refine ⟨fun R₁ h1 R₂ h2 R hR => ?_⟩
  obtain ⟨h10, -, -, h1z⟩ := h1
  obtain ⟨h20, h2N, h2U, -⟩ := h2
  have hR0 : 0 < R := lt_of_lt_of_le h10 hR.1
  have hRN : sqNorm f c R < f ^ 2 := by
    rw [sqNorm_lt_iff hc hf hR0]
    rw [sqNorm_lt_iff hc hf h20] at h2N
    exact lt_of_le_of_lt hR.2 h2N
  refine ⟨hR0, hRN, lt_of_lt_of_le h2U (sqRe_le_sqRe hc hR0 hR.2 hRN.le h2N.le), ?_⟩
  by_cases hU : sqRe f c R < x₁ ^ 2
  · exact Or.inl hU
  · right
    have h1N : sqNorm f c R₁ < f ^ 2 := by
      rw [sqNorm_lt_iff hc hf h10]
      rw [sqNorm_lt_iff hc hf hR0] at hRN
      exact lt_of_le_of_lt hR.1 hRN
    rcases h1z with h | h
    · exact absurd (lt_of_le_of_lt (sqRe_le_sqRe hc h10 hR.1 h1N.le hRN.le) h) hU
    · exact lt_of_lt_of_le h (sqIm_le_sqIm hc f h10 hR.1)

/-- Before the zone the gauge is at most `- μ`: where the real part is at least `x₁` and the
imaginary part at most `2 μ` in absolute value. -/
theorem neckG_le_of_le {κ : ℝ → ℝ} {x₀ x₁ : ℝ} (hμ : 0 < μ) (hc : |c| ≤ 1)
    (hκm : MonotoneOn κ (Ici x₀)) (hx : x₀ ≤ x₁) (hκ1 : 4 * μ ≤ κ x₁)
    (hU : x₁ ^ 2 ≤ sqRe f c R) (hV : sqIm f c R ≤ 4 * μ ^ 2) : neckG κ μ f c R ≤ -μ := by
  have h1 : x₁ ≤ √(sqRe f c R) := Real.le_sqrt_of_sq_le hU
  have h2 : κ x₁ ≤ κ (√(sqRe f c R)) := hκm (mem_Ici.2 hx) (mem_Ici.2 (hx.trans h1)) h1
  have h3 := sqAbs_le hμ (sqIm_nonneg hc f R)
  have h4 : √(sqIm f c R) ≤ 2 * μ := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  unfold neckG
  linarith

/-- **A zero of the gauge in the zone of a ray.**  On a ray which leaves the circle through the
centres at a point with real part less than `x₀` in absolute value, the gauge takes every value
`e` with `|e| ≤ μ / 2` in the zone: it is less than `- μ / 2` where the ray enters the zone and
more than `μ / 2` where it leaves it. -/
theorem exists_mem_neckZone_neckG_eq {κ : ℝ → ℝ} {x₀ x₁ e : ℝ} (hf : 0 < f) (hμ : 0 < μ)
    (hx₀ : 2 * μ ≤ x₀) (hx₁ : x₀ + 4 * μ ≤ x₁) (hx₁f : x₁ ≤ f) (hκ : Continuous κ)
    (hκ0 : κ x₀ = 0) (hκm : MonotoneOn κ (Ici x₀)) (hκ1 : 4 * μ ≤ κ x₁)
    (hc : |c| ≤ 1) (hc0 : c < 0) (hcs : f ^ 2 * (1 - c ^ 2) < x₀ ^ 2)
    (he : |e| ≤ μ / 2) : ∃ R ∈ neckZone f μ x₀ x₁ c, neckG κ μ f c R = e := by
  have hx₀0 : 0 < x₀ := by linarith
  have hx₀₁ : x₀ ≤ x₁ := by linarith
  have hRc : 0 < -(2 * f ^ 2 * c) := by
    have : 0 < f ^ 2 := by positivity
    nlinarith
  have hVc : Continuous (sqIm f c) := continuous_sqIm_comp continuous_const continuous_id f
  have hUc : Continuous (sqRe f c) := continuous_sqRe_comp continuous_const continuous_id f
  have hGc : Continuous (neckG κ μ f c) :=
    continuous_neckG_comp hκ continuous_const continuous_id μ f
  have hx01 : x₀ ^ 2 < x₁ ^ 2 := by nlinarith
  have hx1f : x₁ ^ 2 ≤ f ^ 2 := by nlinarith
  -- a radius at which the real part is `x₀` in absolute value
  obtain ⟨b₀, ⟨hb₀0, hb₀Rc⟩, hUb₀⟩ : ∃ b₀ ∈ Ioo 0 (-(2 * f ^ 2 * c)), sqRe f c b₀ = x₀ ^ 2 := by
    have h := intermediate_value_Ioo' hRc.le hUc.continuousOn
    rw [sqRe_zero, sqRe_neg_mul] at h
    exact h ⟨hcs, by linarith⟩
  -- the radius at which the ray leaves the zone
  set Bx : Set ℝ := {R | 0 ≤ R ∧ R ≤ -(2 * f ^ 2 * c) ∧ sqRe f c R ≤ x₀ ^ 2} with hBx
  have hBxcl : IsClosed Bx :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter (isClosed_le hUc continuous_const))
  have hBxne : Bx.Nonempty := ⟨b₀, hb₀0.le, hb₀Rc.le, hUb₀.le⟩
  have hBxbdd : BddBelow Bx := ⟨0, fun R hR => hR.1⟩
  obtain ⟨hb0, hbRc, hUb⟩ := hBxcl.csInf_mem hBxne hBxbdd
  set b := sInf Bx with hbdef
  have hbb₀ : b ≤ b₀ := csInf_le hBxbdd ⟨hb₀0.le, hb₀Rc.le, hUb₀.le⟩
  have hb0' : 0 < b := by
    refine lt_of_le_of_ne hb0 fun h => ?_
    rw [← h, sqRe_zero] at hUb
    linarith
  have hbRc' : b < -(2 * f ^ 2 * c) := lt_of_le_of_lt hbb₀ hb₀Rc
  have hNb : sqNorm f c b < f ^ 2 := (sqNorm_lt_iff hc hf hb0').2 hbRc'
  have hUb' : sqRe f c b = x₀ ^ 2 := by
    refine le_antisymm hUb ?_
    rw [← hUb₀]
    exact sqRe_le_sqRe hc hb0' hbb₀ hNb.le ((sqNorm_lt_iff hc hf hb₀0).2 hb₀Rc).le
  have hUlt : ∀ R, 0 ≤ R → R < b → x₀ ^ 2 < sqRe f c R := by
    intro R hR0 hRb
    by_contra hcon
    exact not_le.2 hRb (csInf_le hBxbdd ⟨hR0, (hRb.trans hbRc').le, not_lt.1 hcon⟩)
  -- the radius at which the ray enters the zone
  set A : Set ℝ := {R | 0 ≤ R ∧ R ≤ b ∧ x₁ ^ 2 ≤ sqRe f c R ∧ sqIm f c R ≤ 4 * μ ^ 2} with hA
  have hAcl : IsClosed A :=
    (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter
        ((isClosed_le continuous_const hUc).inter (isClosed_le hVc continuous_const)))
  have hAne : A.Nonempty := by
    refine ⟨0, le_rfl, hb0, ?_, ?_⟩
    · rw [sqRe_zero]
      exact hx1f
    · rw [sqIm_zero]
      positivity
  have hAbdd : BddAbove A := ⟨b, fun R hR => hR.2.1⟩
  obtain ⟨ha0, hab, hUa, hVa⟩ := hAcl.csSup_mem hAne hAbdd
  set a := sSup A with hadef
  have hab' : a < b := by
    refine lt_of_le_of_ne hab fun h => ?_
    rw [h, hUb'] at hUa
    linarith
  have hzone : ∀ R ∈ Ioo a b, R ∈ neckZone f μ x₀ x₁ c := by
    intro R hR
    have hR0 : 0 < R := lt_of_le_of_lt ha0 hR.1
    refine ⟨hR0, (sqNorm_lt_iff hc hf hR0).2 (hR.2.trans hbRc'), hUlt R hR0.le hR.2, ?_⟩
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact not_le.2 hR.1 (le_csSup hAbdd ⟨hR0.le, hR.2.le, hcon⟩)
  have hGa : neckG κ μ f c a ≤ -μ := neckG_le_of_le hμ hc hκm hx₀₁ hκ1 hUa hVa
  have hGb : μ ≤ neckG κ μ f c b := by
    unfold neckG
    rw [hUb', Real.sqrt_sq hx₀0.le, hκ0, sub_zero]
    exact le_sqAbs hμ (sqIm_nonneg hc f b)
  obtain ⟨he1, he2⟩ := abs_le.1 he
  obtain ⟨R, hR, hGR⟩ := intermediate_value_Ioo hab'.le hGc.continuousOn
    (show e ∈ Ioo (neckG κ μ f c a) (neckG κ μ f c b) from ⟨by linarith, by linarith⟩)
  exact ⟨R, hzone R hR, hGR⟩

/-! ### The radii of a rounded turn-back -/

/-- **The radii of a rounded turn-back between horizontal strips.**  Let `κ` be the centre line
of a turn-back: smooth, zero at `x₀`, of slope `1` over `[x₀, x₁]` and increasing beyond `x₀`;
the turn-back of width `μ` is the set of the points `W` with `|re W| ≥ x₀` whose gauge
`μ * smoothAbs (im W / μ) - κ |re W|` is at most `μ / 2` in absolute value.  Let `c s` be the
cosine of the angle of the ray `s`, and `Win` an open set of rays which leave the circle through
the centres `± f` at points of real part less than `x₀` in absolute value.  Let `Core ⊆ Win` be
closed, and `ρ₁`, `ρ₂` smooth radii which, on the rays of `Win` outside `Core`, lie in the zone
of the ray and are the radii at which the gauge takes the values `- μ / 2` and `μ / 2`.

Then there are smooth radii `r₁ < r₂` in the zones of the rays of `Win`, equal to `ρ₁` and `ρ₂`
outside `Core`, such that on every ray of `Win` the turn-back is, up to the circle through the
centres, exactly the part of the ray between the radii `r₁` and `r₂`. -/
theorem exists_neckRadii {κ c ρ₁ ρ₂ : ℝ → ℝ} {Win Core : Set ℝ} {x₀ x₁ : ℝ} (hf : 0 < f)
    (hμ : 0 < μ) (hx₀ : 2 * μ ≤ x₀) (hx₁ : x₀ + 4 * μ ≤ x₁) (hx₁f : x₁ ≤ f)
    (hfx : 7 * (x₁ ^ 2 + 2 * μ ^ 2) ≤ f ^ 2)
    (hκ : ContDiff ℝ ∞ κ) (hκ0 : κ x₀ = 0) (hκ1 : ∀ y, x₀ ≤ y → y ≤ x₁ → deriv κ y = 1)
    (hκ' : ∀ y, x₀ ≤ y → 0 ≤ deriv κ y)
    (hc : ContDiff ℝ ∞ c) (hcper : ∀ s, c (s + 1) = c s) (hc1 : ∀ s, |c s| ≤ 1)
    (hWin : IsOpen Win) (hWinper : ∀ s, s + 1 ∈ Win ↔ s ∈ Win)
    (hWin' : ∀ s ∈ Win, c s < 0 ∧ f ^ 2 * (1 - c s ^ 2) < x₀ ^ 2)
    (hCore : IsClosed Core) (hCoreWin : Core ⊆ Win)
    (hρ₁ : ContDiff ℝ ∞ ρ₁) (hρ₁per : ∀ s, ρ₁ (s + 1) = ρ₁ s)
    (hρ₂ : ContDiff ℝ ∞ ρ₂) (hρ₂per : ∀ s, ρ₂ (s + 1) = ρ₂ s)
    (hρ : ∀ s ∈ Win, s ∉ Core →
      (ρ₁ s ∈ neckZone f μ x₀ x₁ (c s) ∧ neckG κ μ f (c s) (ρ₁ s) = -(μ / 2)) ∧
        (ρ₂ s ∈ neckZone f μ x₀ x₁ (c s) ∧ neckG κ μ f (c s) (ρ₂ s) = μ / 2)) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧ (∀ s, r₁ (s + 1) = r₁ s) ∧
      (∀ s, r₂ (s + 1) = r₂ s) ∧ (∀ s, s ∉ Core → r₁ s = ρ₁ s ∧ r₂ s = ρ₂ s) ∧
      ∀ s ∈ Win, r₁ s ∈ neckZone f μ x₀ x₁ (c s) ∧ r₂ s ∈ neckZone f μ x₀ x₁ (c s) ∧
        r₁ s < r₂ s ∧
        ∀ R, 0 < R → R ≤ -(2 * f ^ 2 * c s) →
          ((x₀ ^ 2 ≤ sqRe f (c s) R ∧ |neckG κ μ f (c s) R| ≤ μ / 2) ↔
            (r₁ s ≤ R ∧ R ≤ r₂ s)) := by
  have hx₀0 : 0 < x₀ := by linarith
  have hx₀₁ : x₀ ≤ x₁ := by linarith
  have hκd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hκm : MonotoneOn κ (Ici x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x₀) hκ.continuous.continuousOn hκd.differentiableOn
      fun x hx => hκ' x (by rw [interior_Ici] at hx; exact (mem_Ioi.1 hx).le)
  have hκx₁ : 4 * μ ≤ κ x₁ := by
    obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope κ (by linarith : x₀ < x₁)
      hκ.continuous.continuousOn hκd.differentiableOn
    rw [hκ1 ξ hξ.1.le hξ.2.le, hκ0, eq_div_iff (by linarith)] at hξ'
    linarith
  -- the zone
  set Z : Set (ℝ × ℝ) := {p | p.1 ∈ Win ∧ p.2 ∈ neckZone f μ x₀ x₁ (c p.1)} with hZdef
  have hcc : Continuous fun p : ℝ × ℝ => c p.1 := hc.continuous.comp continuous_fst
  have hZopen : IsOpen Z := by
    have hN := continuous_sqNorm_comp hcc continuous_snd f
    have hV := continuous_sqIm_comp hcc continuous_snd f
    have hU := continuous_sqRe_comp hcc continuous_snd f
    exact (hWin.preimage continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt hN continuous_const).inter ((isOpen_lt continuous_const hU).inter
        ((isOpen_lt hU continuous_const).union (isOpen_lt continuous_const hV)))))
  have hfib : ∀ s ∈ Win, {R | (s, R) ∈ Z} = neckZone f μ x₀ x₁ (c s) := by
    intro s hs
    ext R
    exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  have hconn : ∀ s, OrdConnected {R | (s, R) ∈ Z} := by
    intro s
    by_cases hs : s ∈ Win
    · rw [hfib s hs]
      exact ordConnected_neckZone (hc1 s) hf μ x₀ x₁
    · have : {R | (s, R) ∈ Z} = ∅ := eq_empty_of_forall_notMem fun R h => hs h.1
      rw [this]
      exact ordConnected_empty
  have hZper : ∀ s R, (s + 1, R) ∈ Z ↔ (s, R) ∈ Z := fun s R => by
    change s + 1 ∈ Win ∧ R ∈ neckZone f μ x₀ x₁ (c (s + 1)) ↔
      s ∈ Win ∧ R ∈ neckZone f μ x₀ x₁ (c s)
    rw [hWinper, hcper]
  have hzero : ∀ s ∈ Win, ∀ e : ℝ, |e| ≤ μ / 2 →
      ∃ R, (s, R) ∈ Z ∧ neckG κ μ f (c s) R = e := by
    intro s hs e he
    obtain ⟨R, hR, hGR⟩ := exists_mem_neckZone_neckG_eq hf hμ hx₀ hx₁ hx₁f hκ.continuous
      hκ0 hκm hκx₁ (hc1 s) (hWin' s hs).1 (hWin' s hs).2 he
    exact ⟨R, ⟨hs, hR⟩, hGR⟩
  -- a radius for each of the two edges
  have key : ∀ e : ℝ, |e| ≤ μ / 2 → ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → (∀ s, ρ (s + 1) = ρ s) →
      (∀ s ∈ Win, s ∉ Core → (s, ρ s) ∈ Z ∧ neckG κ μ f (c s) (ρ s) = e) →
      ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ s, r (s + 1) = r s) ∧ (∀ s, s ∉ Core → r s = ρ s) ∧
        ∀ s R, (s, R) ∈ Z → (s, r s) ∈ Z ∧ neckG κ μ f (c s) (r s) = e ∧
          (e ≤ neckG κ μ f (c s) R ↔ r s ≤ R) ∧ (neckG κ μ f (c s) R ≤ e ↔ R ≤ r s) := by
    intro e he ρ hρs hρper hρag
    have hGs : ∀ p ∈ Z, ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => neckG κ μ f (c q.1) q.2 - e) p := by
      intro p hp
      exact (contDiffAt_neckG_comp hκ hc hμ (hc1 p.1)
        (lt_of_le_of_lt (sq_nonneg x₀) hp.2.2.2.1)).sub contDiffAt_const
    have hd : ∀ p ∈ Z,
        0 < fderiv ℝ (fun q : ℝ × ℝ => neckG κ μ f (c q.1) q.2 - e) p ((0 : ℝ), (1 : ℝ)) := by
      rintro ⟨s, R⟩ hp
      obtain ⟨-, hR0, hRN, hRU, hRz⟩ := id hp
      have hU0 : 0 < sqRe f (c s) R := lt_of_le_of_lt (sq_nonneg x₀) hRU
      have h1 : HasDerivAt (fun R' => neckG κ μ f (c s) R' - e) _ R :=
        (hasDerivAt_neckG hμ (hc1 s) hR0 hU0 (hκd _)).sub_const e
      have h2 : HasDerivAt (fun R' : ℝ => ((s, R') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) R :=
        (hasDerivAt_const R s).prodMk (hasDerivAt_id R)
      have h3 := ((hGs (s, R) hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt R h2
      rw [h3.unique h1]
      exact neckG_deriv_pos hμ (hc1 s) hR0 hx₀ hx₀₁ hfx hκ1 hκ' hRU hRN hRz
    obtain ⟨r, hr, hrper, hrρ, hrZ⟩ := Skein.PlanarAnnuli.exists_radius_of_forall_zero
      (G := fun q : ℝ × ℝ => neckG κ μ f (c q.1) q.2 - e) hZopen hconn hZper hCore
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
  have hμ2 : |(-(μ / 2))| ≤ μ / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have hμ2' : |μ / 2| ≤ μ / 2 := by rw [abs_of_pos (by positivity)]
  obtain ⟨r₁, hr₁, hr₁per, hr₁ρ, hr₁Z⟩ := key (-(μ / 2)) hμ2 ρ₁ hρ₁ hρ₁per
    fun s hs hsC => ⟨⟨hs, (hρ s hs hsC).1.1⟩, (hρ s hs hsC).1.2⟩
  obtain ⟨r₂, hr₂, hr₂per, hr₂ρ, hr₂Z⟩ := key (μ / 2) hμ2' ρ₂ hρ₂ hρ₂per
    fun s hs hsC => ⟨⟨hs, (hρ s hs hsC).2.1⟩, (hρ s hs hsC).2.2⟩
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, fun s hs => ⟨hr₁ρ s hs, hr₂ρ s hs⟩, fun s hs => ?_⟩
  obtain ⟨R₀, hR₀, -⟩ := hzero s hs 0 (by rw [abs_zero]; positivity)
  obtain ⟨h1Z, h1G, -, -⟩ := hr₁Z s R₀ hR₀
  obtain ⟨h2Z, h2G, -, -⟩ := hr₂Z s R₀ hR₀
  have h12 : r₁ s < r₂ s := by
    refine lt_of_le_of_ne ((hr₂Z s (r₁ s) h1Z).2.2.2.1 (by rw [h1G]; linarith)) fun h => ?_
    rw [h, h2G] at h1G
    linarith
  refine ⟨h1Z.2, h2Z.2, h12, fun R hR0 hRc => ?_⟩
  have hRN : sqNorm f (c s) R ≤ f ^ 2 := sqNorm_le_of_le (hc1 s) hf hR0 hRc
  by_cases hRZ : R ∈ neckZone f μ x₀ x₁ (c s)
  · have hsR : (s, R) ∈ Z := ⟨hs, hRZ⟩
    rw [abs_le, ← (hr₁Z s R hsR).2.2.1, ← (hr₂Z s R hsR).2.2.2]
    exact ⟨fun h => h.2, fun h => ⟨hRZ.2.2.1.le, h⟩⟩
  · by_cases hU : x₀ ^ 2 < sqRe f (c s) R
    · -- before the zone
      have hRlt : R < -(2 * f ^ 2 * c s) := by
        refine lt_of_le_of_ne hRc fun h => ?_
        rw [h, sqRe_neg_mul] at hU
        linarith [(hWin' s hs).2]
      have hcon : x₁ ^ 2 ≤ sqRe f (c s) R ∧ sqIm f (c s) R ≤ 4 * μ ^ 2 := by
        by_contra hcon
        refine hRZ ⟨hR0, (sqNorm_lt_iff (hc1 s) hf hR0).2 hRlt, hU, ?_⟩
        by_contra hcon'
        rw [not_or, not_lt, not_lt] at hcon'
        exact hcon hcon'
      have hG := neckG_le_of_le hμ (hc1 s) hκm hx₀₁ hκx₁ hcon.1 hcon.2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := (abs_le.1 h.2).1
        linarith
      · exfalso
        have hU1 := sqRe_le_sqRe (hc1 s) h1Z.2.1 h.1 h1Z.2.2.1.le hRN
        have hV1 := sqIm_le_sqIm (hc1 s) f h1Z.2.1 h.1
        rcases h1Z.2.2.2.2 with h' | h'
        · linarith [hcon.1]
        · linarith [hcon.2]
    · -- beyond the zone
      have hU' : sqRe f (c s) R ≤ x₀ ^ 2 := not_lt.1 hU
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have hUeq : sqRe f (c s) R = x₀ ^ 2 := le_antisymm hU' h.1
        have hG : μ ≤ neckG κ μ f (c s) R := by
          unfold neckG
          rw [hUeq, Real.sqrt_sq hx₀0.le, hκ0, sub_zero]
          exact le_sqAbs hμ (sqIm_nonneg (hc1 s) f R)
        have := (abs_le.1 h.2).2
        linarith
      · exfalso
        have hU2 := sqRe_le_sqRe (hc1 s) hR0 h.2 hRN h2Z.2.2.1.le
        linarith [h2Z.2.2.2.1]

/-! ### The horizontal strips -/

section Horiz

variable {τ d x : ℝ}

/-- Along a ray the imaginary part is at most `τ` in absolute value up to the radius
`horizRadius f τ α`. -/
theorem sqIm_le_iff_le_horizRadius (hτ : 0 < τ) (hα : Real.cos α < 1) (hr : 0 ≤ r) :
    sqIm f (Real.cos α) r ≤ τ ^ 2 ↔ r ≤ horizRadius f τ α := by
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_pow_nat_eq
    ((r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) (n := 2) two_pos
  rw [← (re_sq_eq_sqRe hW).2, ← abs_im_le_iff_le_horizRadius hτ hα hr hW, sq_le_sq,
    abs_of_pos hτ]

/-- Along a ray the imaginary part is less than `τ` in absolute value before the radius
`horizRadius f τ α`. -/
theorem sqIm_lt_iff_lt_horizRadius (hτ : 0 < τ) (hα : Real.cos α < 1) (hr : 0 ≤ r) :
    sqIm f (Real.cos α) r < τ ^ 2 ↔ r < horizRadius f τ α := by
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_pow_nat_eq
    ((r : ℂ) * Complex.exp (α * Complex.I) + (f : ℂ) ^ 2) (n := 2) two_pos
  rw [← (re_sq_eq_sqRe hW).2, ← abs_im_lt_iff_lt_horizRadius hτ hα hr hW, sq_lt_sq,
    abs_of_pos hτ]

/-- At the radius `horizRadius f τ α` the imaginary part is `τ` in absolute value. -/
theorem sqIm_horizRadius (hτ : 0 < τ) (hα : Real.cos α < 1) :
    sqIm f (Real.cos α) (horizRadius f τ α) = τ ^ 2 := by
  have h0 := (horizRadius_pos f hτ hα).le
  refine le_antisymm ((sqIm_le_iff_le_horizRadius hτ hα h0).2 le_rfl) (not_lt.1 fun h => ?_)
  exact lt_irrefl _ ((sqIm_lt_iff_lt_horizRadius hτ hα h0).1 h)

/-- Four times the product of the squares of the real and of the imaginary part is the square
of the imaginary part of `W ^ 2`. -/
theorem four_mul_sqRe_mul_sqIm (hc : |c| ≤ 1) (f R : ℝ) :
    4 * sqRe f c R * sqIm f c R = R ^ 2 * (1 - c ^ 2) := by
  have h1 := sqRe_sub_sqIm f c R
  have h2 := sqRe_add_sqIm f c R
  have h3 := sqNorm_sq hc f R
  have e : 4 * sqRe f c R * sqIm f c R =
      (sqRe f c R + sqIm f c R) ^ 2 - (sqRe f c R - sqIm f c R) ^ 2 := by ring
  rw [e, h1, h2, h3]
  ring

/-- A lower bound for the real part at which a ray crosses the horizontal lines at the distance
`d` from the real axis: on a ray which leaves the circle through the centres at a point of real
part more than `4 μ` in absolute value, the real part at the crossing is at least `x` in
absolute value, when `x d f < 2 μ (f² - x²)`. -/
theorem le_sqRe_of_sqIm_eq (hc : |c| ≤ 1) (hR : 0 < R) (hμ : 0 < μ) (hd : 0 < d) (hf : 0 < f)
    (hx : 0 ≤ x) (hxf : x * d * f < 2 * μ * (f ^ 2 - x ^ 2))
    (hs : (4 * μ) ^ 2 < f ^ 2 * (1 - c ^ 2)) (hV : sqIm f c R = d ^ 2) :
    x ^ 2 ≤ sqRe f c R := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 := sqRe_sub_sqIm f c R
  have h4 := four_mul_sqRe_mul_sqIm hc f R
  rw [hV] at h1 h4
  have hc' : -1 ≤ c := (abs_le.1 hc).1
  have hxdf : 0 ≤ x * d * f := mul_nonneg (mul_nonneg hx hd.le) hf.le
  have hQ0 : 0 < f ^ 2 - x ^ 2 := by
    by_contra hQ
    have : 2 * μ * (f ^ 2 - x ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hQ)
    linarith
  have hRQ : f ^ 2 - x ^ 2 ≤ R := by
    nlinarith [mul_nonneg hR.le (by linarith : 0 ≤ 1 + c), sq_nonneg d]
  have e1 : (f ^ 2 - x ^ 2) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hQ0.le hRQ 2
  have e3 : 4 * sqRe f c R * d ^ 2 * f ^ 2 = R ^ 2 * (f ^ 2 * (1 - c ^ 2)) := by
    linear_combination f ^ 2 * h4
  have e4 : (f ^ 2 - x ^ 2) ^ 2 * (4 * μ) ^ 2 < R ^ 2 * (f ^ 2 * (1 - c ^ 2)) :=
    calc (f ^ 2 - x ^ 2) ^ 2 * (4 * μ) ^ 2
        < (f ^ 2 - x ^ 2) ^ 2 * (f ^ 2 * (1 - c ^ 2)) :=
          mul_lt_mul_of_pos_left hs (pow_pos hQ0 2)
      _ ≤ R ^ 2 * (f ^ 2 * (1 - c ^ 2)) :=
          mul_le_mul_of_nonneg_right e1 (le_trans (sq_nonneg _) hs.le)
  have e5 : 4 * sqRe f c R * d ^ 2 * f ^ 2 < 4 * x ^ 2 * d ^ 2 * f ^ 2 := by
    have : 0 < d ^ 2 * f ^ 2 := by positivity
    nlinarith
  have e2 : (x * d * f) ^ 2 < (2 * μ * (f ^ 2 - x ^ 2)) ^ 2 :=
    pow_lt_pow_left₀ hxf hxdf two_ne_zero
  nlinarith

end Horiz

/-! ### The capped strips of the neck -/

open Skein.TwoStrand in
/-- **The radii of the capped strips of the neck.**  `W` is the difference from the midpoint of
the two centres, `W ^ 2 = R exp (2πis) + f ^ 2`.  On the rays of the window `cos (2πs) < 0`,
`f |sin (2πs)| < 8 μ` the capped picture
`{8 μ ≤ |re W|, |legCentre h μ (re W) - μ smoothAbs (im W / μ)| ≤ w}` (the turn-backs
`Skein.TwoStrand.turnBacks h w μ δ` with `μ = 2 w`, continued by the straight strips
`||im W| - h| ≤ w`) is the segment `r₁ s ≤ R ≤ r₂ s`, for smooth radii of period `1` which, off
the core `cos (2πs) ≤ 0`, `f |sin (2πs)| ≤ 4 μ`, are the given radii `ρ₁`, `ρ₂`; these are the
radii `horizRadius f (h ∓ w)` of the straight strips on the rest of the window. -/
theorem exists_neckCapRadii {f h w μ : ℝ} (hμ : 0 < μ) (hw : μ = 2 * w) (hμh : 40 * μ ≤ h)
    (hhf : 20 * h ≤ f) {ρ₁ ρ₂ : ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ ρ₁) (hρ₂ : ContDiff ℝ ∞ ρ₂)
    (pρ₁ : ∀ s, ρ₁ (s + 1) = ρ₁ s) (pρ₂ : ∀ s, ρ₂ (s + 1) = ρ₂ s)
    (hwin : ∀ s, Real.cos (2 * Real.pi * s) < 0 →
      f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2 →
      (4 * μ) ^ 2 < f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 →
      ρ₁ s = horizRadius f (h - w) (2 * Real.pi * s) ∧
        ρ₂ s = horizRadius f (h + w) (2 * Real.pi * s)) :
    ∃ r₁ r₂ : ℝ → ℝ, ContDiff ℝ ∞ r₁ ∧ ContDiff ℝ ∞ r₂ ∧
      (∀ s, r₁ (s + 1) = r₁ s) ∧ (∀ s, r₂ (s + 1) = r₂ s) ∧
      (∀ s, ¬(Real.cos (2 * Real.pi * s) ≤ 0 ∧
          f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 ≤ (4 * μ) ^ 2) →
        r₁ s = ρ₁ s ∧ r₂ s = ρ₂ s) ∧
      ∀ s, Real.cos (2 * Real.pi * s) < 0 →
        f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2 →
        0 < r₁ s ∧ r₁ s < r₂ s ∧ r₂ s < vertRadius f (8 * μ) (2 * Real.pi * s) ∧
        ∀ (R : ℝ) (W : ℂ), 0 < R → R ≤ -(2 * f ^ 2 * Real.cos (2 * Real.pi * s)) →
          W ^ 2 = (R : ℂ) * Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) +
            (f : ℂ) ^ 2 →
          ((8 * μ ≤ |W.re| ∧ |legCentre h μ W.re - μ * smoothAbs (W.im / μ)| ≤ w) ↔
            (r₁ s ≤ R ∧ R ≤ r₂ s)) := by
  have hw' : w = μ / 2 := by linarith
  have hfμ : 800 * μ ≤ f := by linarith
  have hf : 0 < f := by linarith
  have hfx : 7 * ((29 / 2 * μ) ^ 2 + 2 * μ ^ 2) ≤ f ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 800 * μ) hfμ 2, sq_nonneg μ]
  set c : ℝ → ℝ := fun s => Real.cos (2 * Real.pi * s) with hcdef
  set Win : Set ℝ := {s | Real.cos (2 * Real.pi * s) < 0 ∧
    f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2} with hWindef
  set Core : Set ℝ := {s | Real.cos (2 * Real.pi * s) ≤ 0 ∧
    f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 ≤ (4 * μ) ^ 2} with hCoredef
  have hcc : Continuous fun s : ℝ => Real.cos (2 * Real.pi * s) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsc : Continuous fun s : ℝ => f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 :=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
  have hcs : ContDiff ℝ ∞ c := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hadd : ∀ s : ℝ, 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := fun s => by ring
  have hcper : ∀ s, c (s + 1) = c s := fun s => by
    simp only [hcdef]
    rw [hadd, Real.cos_add_two_pi]
  have hWin : IsOpen Win :=
    (isOpen_lt hcc continuous_const).inter (isOpen_lt hsc continuous_const)
  have hWinper : ∀ s, s + 1 ∈ Win ↔ s ∈ Win := fun s => by
    change (Real.cos (2 * Real.pi * (s + 1)) < 0 ∧
      f ^ 2 * Real.sin (2 * Real.pi * (s + 1)) ^ 2 < (8 * μ) ^ 2) ↔
      (Real.cos (2 * Real.pi * s) < 0 ∧ f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 < (8 * μ) ^ 2)
    rw [hadd, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hWin' : ∀ s ∈ Win, c s < 0 ∧ f ^ 2 * (1 - c s ^ 2) < (8 * μ) ^ 2 := fun s hs =>
    ⟨hs.1, by simp only [hcdef]; rw [← Real.sin_sq]; exact hs.2⟩
  have hCore : IsClosed Core :=
    (isClosed_le hcc continuous_const).inter (isClosed_le hsc continuous_const)
  have hCoreWin : Core ⊆ Win := by
    intro s hs
    refine ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, lt_of_le_of_lt hs.2 (by nlinarith)⟩
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h0] at h1
    have h2 : Real.sin (2 * Real.pi * s) ^ 2 = 1 := by linarith
    have h3 := hs.2
    rw [h2] at h3
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 800 * μ) hfμ 2, sq_nonneg μ]
  -- the straight strips on the rays of the window outside the core
  have hstrip : ∀ d : ℝ, h - w ≤ d → d ≤ h + w → ∀ s ∈ Win, s ∉ Core →
      horizRadius f d (2 * Real.pi * s) ∈ neckZone f μ (8 * μ) (29 / 2 * μ) (c s) ∧
        neckG (legCentre h μ) μ f (c s) (horizRadius f d (2 * Real.pi * s)) = d - h := by
    intro d hd1 hd2 s hs hsC
    have hd : 0 < d := by linarith
    have hα1 : Real.cos (2 * Real.pi * s) < 1 := by linarith [hs.1]
    have hc1 : |c s| ≤ 1 := Real.abs_cos_le_one _
    have hsin : (4 * μ) ^ 2 < f ^ 2 * (1 - c s ^ 2) := by
      simp only [hcdef]
      rw [← Real.sin_sq]
      by_contra hcon
      exact hsC ⟨hs.1.le, not_lt.1 hcon⟩
    have hR0 := horizRadius_pos f hd hα1
    have hV : sqIm f (c s) (horizRadius f d (2 * Real.pi * s)) = d ^ 2 :=
      sqIm_horizRadius hd hα1
    have hdf : d ≤ 81 / 1600 * f := by linarith
    have hRc0 : 0 < -(2 * f ^ 2 * c s) := by
      have : 0 < f ^ 2 := by positivity
      nlinarith [hs.1]
    -- the crossing lies inside the circle through the centres
    have hRc : horizRadius f d (2 * Real.pi * s) < -(2 * f ^ 2 * c s) := by
      by_contra hcon
      have h1 := sqIm_le_sqIm hc1 f hRc0 (not_lt.1 hcon)
      rw [sqIm_neg_mul, hV] at h1
      have h2 := (hWin' s hs).2
      nlinarith [pow_le_pow_left₀ hd.le hdf 2,
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 800 * μ) hfμ 2, sq_nonneg μ,
        sq_pos_of_pos hf]
    -- the real part at the crossing
    have hU : (33 * μ) ^ 2 ≤ sqRe f (c s) (horizRadius f d (2 * Real.pi * s)) := by
      refine le_sqRe_of_sqIm_eq hc1 hR0 hμ hd hf (by positivity) ?_ hsin hV
      have t1 : d * f ≤ 81 / 1600 * f * f := mul_le_mul_of_nonneg_right hdf hf.le
      have t2 : (33 * μ) ^ 2 ≤ (33 / 800 * f) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have t3 : 33 * (d * f) < 2 * (f ^ 2 - (33 * μ) ^ 2) := by
        nlinarith [sq_pos_of_pos hf]
      nlinarith [mul_lt_mul_of_pos_left t3 hμ]
    have hq : 33 * μ ≤ √(sqRe f (c s) (horizRadius f d (2 * Real.pi * s))) :=
      Real.le_sqrt_of_sq_le hU
    refine ⟨⟨hR0, (sqNorm_lt_iff hc1 hf hR0).2 hRc, by nlinarith [sq_nonneg μ], Or.inr ?_⟩, ?_⟩
    · rw [hV]
      nlinarith
    · unfold neckG
      rw [hV, sqAbs_of_le hμ (by nlinarith), Real.sqrt_sq hd.le,
        legCentre_eq hμ (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hq)]
  have hρ : ∀ s ∈ Win, s ∉ Core →
      (ρ₁ s ∈ neckZone f μ (8 * μ) (29 / 2 * μ) (c s) ∧
          neckG (legCentre h μ) μ f (c s) (ρ₁ s) = -(μ / 2)) ∧
        (ρ₂ s ∈ neckZone f μ (8 * μ) (29 / 2 * μ) (c s) ∧
          neckG (legCentre h μ) μ f (c s) (ρ₂ s) = μ / 2) := by
    intro s hs hsC
    have hsin : (4 * μ) ^ 2 < f ^ 2 * Real.sin (2 * Real.pi * s) ^ 2 := by
      by_contra hcon
      exact hsC ⟨hs.1.le, not_lt.1 hcon⟩
    obtain ⟨e1, e2⟩ := hwin s hs.1 hs.2 hsin
    obtain ⟨a1, a2⟩ := hstrip (h - w) le_rfl (by linarith) s hs hsC
    obtain ⟨b1, b2⟩ := hstrip (h + w) (by linarith) le_rfl s hs hsC
    rw [e1, e2]
    exact ⟨⟨a1, by rw [a2]; linarith⟩, ⟨b1, by rw [b2]; linarith⟩⟩
  obtain ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hrρ, hr⟩ := exists_neckRadii
    (κ := legCentre h μ) (c := c) (Win := Win) (Core := Core) (x₀ := 8 * μ)
    (x₁ := 29 / 2 * μ) hf hμ (by linarith) (by linarith) (by linarith) hfx
    (contDiff_legCentre h μ) (legCentre_eight_mul h hμ)
    (fun y hy1 hy2 => deriv_legCentre_of_le hμ (by linarith) hy2)
    (fun y hy => deriv_legCentre_nonneg hμ (by linarith) (by linarith))
    hcs hcper (fun s => Real.abs_cos_le_one _) hWin hWinper hWin' hCore hCoreWin
    hρ₁ pρ₁ hρ₂ pρ₂ hρ
  refine ⟨r₁, r₂, hr₁, hr₂, hr₁per, hr₂per, hrρ, fun s hsc hss => ?_⟩
  have hs : s ∈ Win := ⟨hsc, hss⟩
  obtain ⟨h1Z, h2Z, h12, hiff⟩ := hr s hs
  have hc1 : |c s| ≤ 1 := Real.abs_cos_le_one _
  have h2Rc : r₂ s < -(2 * f ^ 2 * Real.cos (2 * Real.pi * s)) :=
    (sqNorm_lt_iff hc1 hf h2Z.1).1 h2Z.2.1
  refine ⟨h1Z.1, h12, not_le.1 fun hle => ?_, fun R W hR0 hRc hW => ?_⟩
  · have h3 := (sqRe_le_iff_vertRadius_le (by positivity : 0 < 8 * μ) (by linarith) hsc hss
      h2Z.1 h2Rc.le).2 hle
    exact not_lt.2 h3 h2Z.2.2.1
  · rw [← hiff R hR0 hRc, ← neckG_eq (legCentre h μ) hμ hW, legCentre_abs,
      ← (re_sq_eq_sqRe hW).1, ← sq_abs W.re,
      pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero, abs_sub_comm, hw']

end Skein.TwoCentre
