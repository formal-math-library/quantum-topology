/-
Rectangles inside the half-twisted band of the thickened half-plane: none of them can be
untwisted with its ends fixed.  Bands turned about the core of the semicircular band.  The
order of the heights of two bands over a marked point.  A band with a curl.
-/
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.ComponentCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The half-twisted band as a set

The half-twisted band `Skein.HalfPlaneBand.twistBand` of the thickened closed half-plane is a
rectangle whose two ends lie on the boundary line.  Its own parametrisation cannot be deformed,
with the ends fixed, into a rectangle which projects to the half-plane by an immersion.  This
file shows that no other parametrisation can either: the obstruction belongs to the set.

* `Skein.HalfPlaneBand.snd_mul_snd_neg_of_rectJac_ne_zero`: a rectangle which projects to the
  half-plane by an immersion runs along its two ends in opposite directions.
* `Skein.HalfPlaneBand.twT`, `Skein.HalfPlaneBand.twS`: the two parameters of a point of the
  half-twisted band, as smooth functions of its coordinates.
* `Skein.HalfPlaneBand.rectJac_twT_twS_ne_zero`: an embedded rectangle inside the half-twisted band
  is a reparametrisation of a part of it, with nonvanishing Jacobian determinant, so that it
  runs along its two ends in the same direction
  (`Skein.HalfPlaneBand.snd_mul_snd_pos_of_rectJac_ne_zero`).
* `Skein.HalfPlaneBand.false_of_flat_of_subset_twistBand`: no rectangle of a system of bands
  which lies inside the half-twisted band, with ends over the two marked points, has the ends
  of a rectangle with immersed projection.
* `Skein.HalfPlaneBand.turnBand`: the semicircular band turned about its core by a variable
  angle; the half-twisted band is the one with angle `π t`.  When the angle vanishes at both
  ends the turned band can be turned back into the semicircular band with its ends fixed
  (`Skein.HalfPlaneBand.exists_flat_deformation_turnBand`), although its own projection to the
  half-plane is not an immersion where the band is upright
  (`Skein.HalfPlaneBand.not_injective_mfderivWithin_turnBand`).
* `Skein.HalfPlaneBand.end_height_lt_of_deformation`: along a deformation through systems of
  bands with horizontal ends, two ends over the same marked point keep the order of their
  heights.  Hence the semicircular bands of scales `1` and `3/2`, which both end over the
  marked point `(0, 1)`, cannot exchange their heights
  (`Skein.HalfPlaneBand.false_of_deformation_swap`).
* `Skein.HalfPlaneBand.ArrivesBelow`: the order in which two pieces of a set arrive at the
  marked point `(0, 1)`, read off the set alone; it does not change along such a deformation
  (`Skein.HalfPlaneBand.arrivesBelow_of_deformation`), and for the two semicircular bands it is
  the order of their heights (`Skein.HalfPlaneBand.arrivesBelow_two_arcs_iff`).
* `Skein.HalfPlaneBand.curlBand`: a band with a curl, which joins the two marked points and
  rises steadily; it is an embedded rectangle (`Skein.HalfPlaneBand.isBandSystem_curlBand`)
  whose projection to the half-plane is an immersion
  (`Skein.HalfPlaneBand.injective_mfderivWithin_fst_curlBand`) but is not injective
  (`Skein.HalfPlaneBand.curlBand_fst_one_sixth`).
-/

open scoped Manifold ContDiff
open Set

namespace Skein.HalfPlaneBand

/-! ### Jacobian determinants on the rectangle -/

section Jacobian

/-- The Jacobian determinant, within the rectangle, of the map with coordinate functions `U`
and `V`. -/
noncomputable def rectJac (U V : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ U bandRect p (1, 0) * fderivWithin ℝ V bandRect p (0, 1) -
    fderivWithin ℝ U bandRect p (0, 1) * fderivWithin ℝ V bandRect p (1, 0)

/-- A continuous function on an interval which never takes the value `c` lies above `c` at one end
of the interval exactly when it does at the other. -/
private theorem lt_iff_lt_of_ne {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Icc a b, g t ≠ c) : c < g a ↔ c < g b := by
  constructor
  · intro h1
    by_contra h2
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc' hab hg ⟨not_lt.1 h2, h1.le⟩
    exact h t ht htc
  · intro h1
    by_contra h2
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hab hg ⟨not_lt.1 h2, h1.le⟩
    exact h t ht htc

/-- The number `1 / 2` lies in the interval `[-1, 1]`. -/
private theorem half_mem_Icc : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- The Jacobian determinant of a continuously differentiable map of the rectangle is
continuous along the middle line. -/
theorem continuousOn_rectJac {U V : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ 1 U bandRect)
    (hV : ContDiffOn ℝ 1 V bandRect) :
    ContinuousOn (fun t : ℝ => rectJac U V (t, 1 / 2)) (Icc (0 : ℝ) 1) := by
  have hline : ContinuousOn (fun t : ℝ => (t, (1 / 2 : ℝ))) (Icc (0 : ℝ) 1) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hlinemaps : MapsTo (fun t : ℝ => (t, (1 / 2 : ℝ))) (Icc (0 : ℝ) 1) bandRect :=
    fun t ht => mk_half_mem_bandRect ht
  have hc : ∀ {W : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 W bandRect → ∀ v : ℝ × ℝ,
      ContinuousOn (fun t : ℝ => fderivWithin ℝ W bandRect (t, 1 / 2) v) (Icc (0 : ℝ) 1) :=
    fun hW v => (((hW.continuousOn_fderivWithin uniqueDiffOn_bandRect le_rfl).clm_apply
      continuousOn_const).comp hline hlinemaps)
  exact ((hc hU _).mul (hc hV _)).sub ((hc hU _).mul (hc hV _))

/-- If the Jacobian determinant of a continuously differentiable map of the rectangle does not
vanish on the middle line, it has the same sign at the two ends of that line. -/
theorem rectJac_mul_rectJac_pos {U V : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ 1 U bandRect)
    (hV : ContDiffOn ℝ 1 V bandRect) (hJ : ∀ t ∈ Icc (0 : ℝ) 1, rectJac U V (t, 1 / 2) ≠ 0) :
    0 < rectJac U V (0, 1 / 2) * rectJac U V (1, 1 / 2) := by
  have h := lt_iff_lt_of_ne zero_le_one (continuousOn_rectJac hU hV) hJ
  have h0 := hJ 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hJ 1 ⟨zero_le_one, le_rfl⟩
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have : rectJac U V (1, 1 / 2) < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hh => absurd (h.2 hh) (not_lt.2 hneg.le)) h1
    exact mul_pos_of_neg_of_neg hneg this
  · exact mul_pos hpos (h.1 hpos)

/-- A function differentiable at the middle point of the line `t = const` of the rectangle
has, along that line, the derivative given by its differential across the rectangle. -/
theorem hasDerivWithinAt_snd {W : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hW : DifferentiableWithinAt ℝ W bandRect (t, 1 / 2)) :
    HasDerivWithinAt (fun s : ℝ => W (t, s)) (fderivWithin ℝ W bandRect (t, 1 / 2) (0, 1))
      (Icc (-1 : ℝ) 1) (1 / 2) := by
  have hι : HasDerivWithinAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (Icc (-1 : ℝ) 1) (1 / 2) :=
    ((hasDerivAt_const (1 / 2 : ℝ) t).prodMk (hasDerivAt_id (1 / 2 : ℝ))).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => (t, s)) (Icc (-1 : ℝ) 1) bandRect := fun s hs => ⟨ht, hs⟩
  exact hW.hasFDerivWithinAt.comp_hasDerivWithinAt (1 / 2 : ℝ) hι hmaps

/-- The derivative across the rectangle, at the middle point of the line `t = const`, of a
function which is given along that line by a function of one variable. -/
theorem fderivWithin_apply_snd {W : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hW : DifferentiableWithinAt ℝ W bandRect (t, 1 / 2)) {d : ℝ}
    (hd : HasDerivWithinAt (fun s : ℝ => W (t, s)) d (Icc (-1 : ℝ) 1) (1 / 2)) :
    fderivWithin ℝ W bandRect (t, 1 / 2) (0, 1) = d :=
  (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) (1 / 2) half_mem_Icc).eq_deriv _
    (hasDerivWithinAt_snd ht hW) hd

/-- A function which is constant on the line `t = const` of the rectangle has vanishing
derivative across the rectangle at the middle point of that line. -/
theorem fderivWithin_apply_snd_eq_zero {W : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hW : DifferentiableWithinAt ℝ W bandRect (t, 1 / 2)) {c : ℝ}
    (hc : ∀ s ∈ Icc (-1 : ℝ) 1, W (t, s) = c) :
    fderivWithin ℝ W bandRect (t, 1 / 2) (0, 1) = 0 :=
  fderivWithin_apply_snd ht hW
    ((hasDerivWithinAt_const (1 / 2 : ℝ) (Icc (-1 : ℝ) 1) c).congr hc (hc _ half_mem_Icc))

/-- At a point of the rectangle where a function is minimal, its derivative is nonnegative in
the direction of every other point of the rectangle. -/
theorem fderivWithin_sub_nonneg_of_isMinOn {W : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} (hp : p ∈ bandRect)
    (hq : q ∈ bandRect) (hW : DifferentiableWithinAt ℝ W bandRect p)
    (hmin : IsMinOn W bandRect p) : 0 ≤ fderivWithin ℝ W bandRect p (q - p) := by
  refine hmin.localize.hasFDerivWithinAt_nonneg hW.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset ?_)
  rw [add_sub_cancel]
  exact convex_bandRect.segment_subset hp hq

/-- At a point of the rectangle where a function is maximal, its derivative is nonpositive in
the direction of every other point of the rectangle. -/
theorem fderivWithin_sub_nonpos_of_isMaxOn {W : ℝ × ℝ → ℝ} {p q : ℝ × ℝ} (hp : p ∈ bandRect)
    (hq : q ∈ bandRect) (hW : DifferentiableWithinAt ℝ W bandRect p)
    (hmax : IsMaxOn W bandRect p) : fderivWithin ℝ W bandRect p (q - p) ≤ 0 := by
  refine hmax.localize.hasFDerivWithinAt_nonpos hW.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset ?_)
  rw [add_sub_cancel]
  exact convex_bandRect.segment_subset hp hq

/-- A linear form takes on the difference `(0, 1/2) - (1, 1/2)` the opposite of its value on
`(1, 0)`. -/
private theorem apply_one_zero_eq {l : ℝ × ℝ →L[ℝ] ℝ} :
    l (((0 : ℝ), (1 / 2 : ℝ)) - ((1 : ℝ), (1 / 2 : ℝ))) = -l (1, 0) := by
  have : (((0 : ℝ), (1 / 2 : ℝ)) - ((1 : ℝ), (1 / 2 : ℝ))) = -((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [this, map_neg]

/-- A linear form takes on the difference `(1, 1/2) - (0, 1/2)` its value on `(1, 0)`. -/
private theorem apply_one_zero_eq' {l : ℝ × ℝ →L[ℝ] ℝ} :
    l (((1 : ℝ), (1 / 2 : ℝ)) - ((0 : ℝ), (1 / 2 : ℝ))) = l (1, 0) := by
  have : (((1 : ℝ), (1 / 2 : ℝ)) - ((0 : ℝ), (1 / 2 : ℝ))) = ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [this]

/-- A continuously differentiable map `(X, Y)` of the rectangle to the plane with nonvanishing
Jacobian determinant, whose first coordinate is nonnegative and vanishes on the two ends
`t = 0` and `t = 1`, runs along the two ends in opposite directions: the derivatives of `Y`
across the rectangle at the middle points of the two ends have opposite signs. -/
theorem snd_mul_snd_neg_of_rectJac_ne_zero {X Y : ℝ × ℝ → ℝ} (hX : ContDiffOn ℝ 1 X bandRect)
    (hY : ContDiffOn ℝ 1 Y bandRect) (hJ : ∀ t ∈ Icc (0 : ℝ) 1, rectJac X Y (t, 1 / 2) ≠ 0)
    (hX0 : ∀ p ∈ bandRect, 0 ≤ X p) (hXe : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → X p = 0) :
    fderivWithin ℝ Y bandRect (0, 1 / 2) (0, 1) *
      fderivWithin ℝ Y bandRect (1, 1 / 2) (0, 1) < 0 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp0 := mk_half_mem_bandRect h01
  have hp1 := mk_half_mem_bandRect h11
  have hd0 := hX.differentiableOn one_ne_zero _ hp0
  have hd1 := hX.differentiableOn one_ne_zero _ hp1
  have hs0 : fderivWithin ℝ X bandRect (0, 1 / 2) (0, 1) = 0 :=
    fderivWithin_apply_snd_eq_zero h01 hd0 (c := 0) fun s hs => hXe _ ⟨h01, hs⟩ (Or.inl rfl)
  have hs1 : fderivWithin ℝ X bandRect (1, 1 / 2) (0, 1) = 0 :=
    fderivWithin_apply_snd_eq_zero h11 hd1 (c := 0) fun s hs => hXe _ ⟨h11, hs⟩ (Or.inr rfl)
  have hmin0 : IsMinOn X bandRect (0, 1 / 2) := fun r hr => by
    rw [mem_ofPred_eq, hXe _ hp0 (Or.inl rfl)]; exact hX0 r hr
  have hmin1 : IsMinOn X bandRect (1, 1 / 2) := fun r hr => by
    rw [mem_ofPred_eq, hXe _ hp1 (Or.inr rfl)]; exact hX0 r hr
  have ha := fderivWithin_sub_nonneg_of_isMinOn hp0 hp1 hd0 hmin0
  have hb := fderivWithin_sub_nonneg_of_isMinOn hp1 hp0 hd1 hmin1
  rw [apply_one_zero_eq'] at ha
  rw [apply_one_zero_eq] at hb
  have hpos := rectJac_mul_rectJac_pos hX hY hJ
  simp only [rectJac, hs0, hs1, zero_mul, sub_zero] at hpos
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : fderivWithin ℝ X bandRect (0, 1 / 2) (1, 0) *
      fderivWithin ℝ X bandRect (1, 1 / 2) (1, 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 hcon]

/-- A continuously differentiable map `(U, V)` of the rectangle to the plane with nonvanishing
Jacobian determinant, whose first coordinate takes its values in `[0, 1]`, is `0` on one of the
ends `t = 0`, `t = 1` of the rectangle and `1` on the other, runs along the two ends in the
same direction: the derivatives of `V` across the rectangle at the middle points of the two
ends have the same sign. -/
theorem snd_mul_snd_pos_of_rectJac_ne_zero {U V : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ 1 U bandRect)
    (hV : ContDiffOn ℝ 1 V bandRect) (hJ : ∀ t ∈ Icc (0 : ℝ) 1, rectJac U V (t, 1 / 2) ≠ 0)
    (hU01 : ∀ p ∈ bandRect, U p ∈ Icc (0 : ℝ) 1) {τ₀ τ₁ : ℝ}
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, U (0, s) = τ₀) (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, U (1, s) = τ₁)
    (hτ : (τ₀ = 0 ∧ τ₁ = 1) ∨ (τ₀ = 1 ∧ τ₁ = 0)) :
    0 < fderivWithin ℝ V bandRect (0, 1 / 2) (0, 1) *
      fderivWithin ℝ V bandRect (1, 1 / 2) (0, 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp0 := mk_half_mem_bandRect h01
  have hp1 := mk_half_mem_bandRect h11
  have hd0 := hU.differentiableOn one_ne_zero _ hp0
  have hd1 := hU.differentiableOn one_ne_zero _ hp1
  have hs0 : fderivWithin ℝ U bandRect (0, 1 / 2) (0, 1) = 0 :=
    fderivWithin_apply_snd_eq_zero h01 hd0 h0
  have hs1 : fderivWithin ℝ U bandRect (1, 1 / 2) (0, 1) = 0 :=
    fderivWithin_apply_snd_eq_zero h11 hd1 h1
  have hpos := rectJac_mul_rectJac_pos hU hV hJ
  simp only [rectJac, hs0, hs1, zero_mul, sub_zero] at hpos
  have hab : 0 ≤ fderivWithin ℝ U bandRect (0, 1 / 2) (1, 0) *
      fderivWithin ℝ U bandRect (1, 1 / 2) (1, 0) := by
    rcases hτ with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · have hmin0 : IsMinOn U bandRect (0, 1 / 2) := fun r hr => by
        rw [mem_ofPred_eq, h0 _ half_mem_Icc, e0]; exact (hU01 r hr).1
      have hmax1 : IsMaxOn U bandRect (1, 1 / 2) := fun r hr => by
        rw [mem_ofPred_eq, h1 _ half_mem_Icc, e1]; exact (hU01 r hr).2
      have ha := fderivWithin_sub_nonneg_of_isMinOn hp0 hp1 hd0 hmin0
      have hb := fderivWithin_sub_nonpos_of_isMaxOn hp1 hp0 hd1 hmax1
      rw [apply_one_zero_eq'] at ha
      rw [apply_one_zero_eq] at hb
      exact mul_nonneg ha (by linarith)
    · have hmax0 : IsMaxOn U bandRect (0, 1 / 2) := fun r hr => by
        rw [mem_ofPred_eq, h0 _ half_mem_Icc, e0]; exact (hU01 r hr).2
      have hmin1 : IsMinOn U bandRect (1, 1 / 2) := fun r hr => by
        rw [mem_ofPred_eq, h1 _ half_mem_Icc, e1]; exact (hU01 r hr).1
      have ha := fderivWithin_sub_nonpos_of_isMaxOn hp0 hp1 hd0 hmax0
      have hb := fderivWithin_sub_nonneg_of_isMinOn hp1 hp0 hd1 hmin1
      rw [apply_one_zero_eq'] at ha
      rw [apply_one_zero_eq] at hb
      exact mul_nonneg_of_nonpos_of_nonpos ha (by linarith)
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hab hcon]

end Jacobian

/-! ### Coordinates on the half-twisted band -/

section Inverse

/-- The parameter along the half-twisted band of its point over `(x, y)`: the polar angle of
`(x, y)`, measured from the negative second axis and divided by `π`. -/
noncomputable def twT (x y : ℝ) : ℝ :=
  1 / 2 + 2 / Real.pi * Real.arctan (y / (Real.sqrt (x ^ 2 + y ^ 2) + x))

/-- The parameter across the half-twisted band of its point `(x, y, z)`. -/
noncomputable def twS (x y z : ℝ) : ℝ :=
  4 * ((z * x - (Real.sqrt (x ^ 2 + y ^ 2) - 1) * y) / Real.sqrt (x ^ 2 + y ^ 2)) + 1 / 2

/-- The polar radius of the point of the half-plane under a point of the half-twisted band. -/
theorem sqrt_twX_sq_add_twY_sq {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Real.sqrt (twX p ^ 2 + twY p ^ 2) = 1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1) := by
  have hR := tw_radius_pos hp
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have : twX p ^ 2 + twY p ^ 2 = (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) ^ 2 := by
    rw [twX_eq, twY_eq]
    linear_combination (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) ^ 2 * hsc
  rw [this, Real.sqrt_sq hR.le]

/-- The half-angle formula behind the parameter along the band. -/
theorem arctan_neg_cos_div {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.arctan (-Real.cos (Real.pi * t) / (1 + Real.sin (Real.pi * t))) =
      Real.pi * t / 2 - Real.pi / 4 := by
  have hpi := Real.pi_pos
  set α := Real.pi * t / 2 - Real.pi / 4 with hα
  have hαl : -(Real.pi / 2) < α := by rw [hα]; nlinarith [ht.1]
  have hαu : α < Real.pi / 2 := by rw [hα]; nlinarith [ht.2]
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨hαl, hαu⟩
  have h2 : Real.pi * t = 2 * α + Real.pi / 2 := by rw [hα]; ring
  have e1 : Real.cos (Real.pi * t) = -Real.sin (2 * α) := by
    rw [h2, Real.cos_add_pi_div_two]
  have e2 : Real.sin (Real.pi * t) = Real.cos (2 * α) := by
    rw [h2, Real.sin_add_pi_div_two]
  have e3 : -Real.cos (Real.pi * t) / (1 + Real.sin (Real.pi * t)) = Real.tan α := by
    rw [e1, e2, neg_neg, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  rw [e3, Real.arctan_tan hαl hαu]

/-- The parameter along the band, recovered from a point of the half-twisted band. -/
theorem twT_tw {p : ℝ × ℝ} (hp : p ∈ bandRect) : twT (twX p) (twY p) = p.1 := by
  have hR := tw_radius_pos hp
  have hsin := sin_pi_mul_nonneg (bandRect_fst hp)
  have hq : twY p / (Real.sqrt (twX p ^ 2 + twY p ^ 2) + twX p) =
      -Real.cos (Real.pi * p.1) / (1 + Real.sin (Real.pi * p.1)) := by
    rw [sqrt_twX_sq_add_twY_sq hp, twX_eq, twY_eq]
    have h1 : (1 : ℝ) + Real.sin (Real.pi * p.1) ≠ 0 := by linarith
    field_simp
  rw [twT, hq, arctan_neg_cos_div (bandRect_fst hp)]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The parameter across the band, recovered from a point of the half-twisted band. -/
theorem twS_tw {p : ℝ × ℝ} (hp : p ∈ bandRect) : twS (twX p) (twY p) (twZ p) = p.2 := by
  have hR := tw_radius_pos hp
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have hnum : twZ p * twX p - (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1) - 1) * twY p =
      (rho p.2 - 1) * (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) := by
    rw [twX_eq, twY_eq, twZ]
    linear_combination (rho p.2 - 1) * (1 + (rho p.2 - 1) * Real.cos (Real.pi * p.1)) * hsc
  rw [twS, sqrt_twX_sq_add_twY_sq hp, hnum, mul_div_assoc, div_self hR.ne', mul_one]
  unfold rho
  ring

end Inverse

/-! ### Coordinates of a rectangle in the thickened half-plane -/

section Coordinates

variable {Φ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}

/-- A point of the closed half-plane is the point `pt` with its two coordinates. -/
private theorem pt_val_eq (x : EuclideanHalfSpace 2) : pt (x.val 0) (x.val 1) = x := by
  apply EuclideanHalfSpace.ext
  rw [pt_val, max_eq_left x.property]
  ext i
  fin_cases i <;> rfl

/-- The two coordinates in the half-plane of a smooth rectangle are continuously
differentiable. -/
theorem contDiffOn_fst_val
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect) (i : Fin 2) :
    ContDiffOn ℝ 1 (fun q => (Φ q).1.val i) bandRect := by
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 (fun q => (Φ q).1) bandRect := fun p hp =>
    ((hΦ p hp).fst).of_le (by simp)
  have hφ : ContDiffOn ℝ 1 (fun q => (Φ q).1.val) bandRect := fun p hp =>
    contMDiffWithinAt_halfSpace_iff.1 (hf p hp)
  exact contDiffOn_euclidean.1 hφ i

/-- The height of a smooth rectangle is continuously differentiable. -/
theorem contDiffOn_snd
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect) :
    ContDiffOn ℝ 1 (fun q => (Φ q).2) bandRect := fun p hp =>
  (((hΦ p hp).snd).of_le (by simp)).contDiffWithinAt

/-- If the differential of a smooth rectangle in the thickened half-plane is injective at a
point, a vector annihilated by the derivatives of its three coordinates vanishes. -/
theorem eq_zero_of_fderivWithin_coord_eq_zero
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect)
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ bandRect p)) {v : ℝ × ℝ}
    (h0 : fderivWithin ℝ (fun q => (Φ q).1.val 0) bandRect p v = 0)
    (h1 : fderivWithin ℝ (fun q => (Φ q).1.val 1) bandRect p v = 0)
    (h2 : fderivWithin ℝ (fun q => (Φ q).2) bandRect p v = 0) : v = 0 := by
  have hx := ((contDiffOn_fst_val hΦ 0).differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hy := ((contDiffOn_fst_val hΦ 1).differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hz := ((contDiffOn_snd hΦ).differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have h := (hasMFDerivWithinAt_pt hp hx hy fun q _ => (Φ q).1.property).prodMk
    hz.hasMFDerivWithinAt
  have hfun : (fun q => (pt ((Φ q).1.val 0) ((Φ q).1.val 1), (Φ q).2)) = Φ := by
    funext q
    rw [pt_val_eq]
  rw [hfun] at h
  rw [h.mfderivWithin (uniqueMDiffOn_bandRect p hp)] at hinj
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (planeMap (fderivWithin ℝ (fun q => (Φ q).1.val 0) bandRect p)
      (fderivWithin ℝ (fun q => (Φ q).1.val 1) bandRect p)).prod
      (fderivWithin ℝ (fun q => (Φ q).2) bandRect p) with hL
  have hv : L v = L 0 := by
    rw [map_zero]
    refine Prod.ext ?_ h2
    show planeMap _ _ v = 0
    ext i
    fin_cases i
    · exact h0
    · exact h1
  exact hinj hv

/-- If the differential of a continuously differentiable map of the rectangle to the closed
half-plane is injective at a point, its Jacobian determinant does not vanish there. -/
theorem rectJac_ne_zero_of_injective_mfderivWithin {f : ℝ × ℝ → EuclideanHalfSpace 2}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 f bandRect) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f bandRect p)) :
    rectJac (fun q => (f q).val 0) (fun q => (f q).val 1) p ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hv0, hv1⟩ := exists_ne_zero_of_det_eq_zero hdet
  apply hv
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f bandRect p with hL
  have hdiff : HasFDerivWithinAt (fun q => (f q).val) L bandRect p :=
    hasMFDerivWithinAt_halfSpace_iff.1
      ((hf p hp).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hu := uniqueDiffOn_bandRect p hp
  have hproj : ∀ i : Fin 2, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) (f p).val := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have d0 := ((hproj 0).comp_hasFDerivWithinAt p hdiff).fderivWithin hu
  have d1 := ((hproj 1).comp_hasFDerivWithinAt p hdiff).fderivWithin hu
  have e0 : fderivWithin ℝ (fun q => (f q).val 0) bandRect p =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp L := d0
  have e1 : fderivWithin ℝ (fun q => (f q).val 1) bandRect p =
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp L := d1
  rw [e0] at hv0
  rw [e1] at hv1
  have hLv : L v = 0 := by
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hL0 : L v = L 0 := by rw [hLv, map_zero]
  exact hinj hL0

end Coordinates

/-! ### Rectangles inside the half-twisted band -/

section Reparametrisation

variable {Φ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}

/-- The three coordinates of a point of the half-twisted band. -/
theorem coord_of_eq_twistBand {q : EuclideanHalfSpace 2 × ℝ} {r : ℝ × ℝ} (hr : r ∈ bandRect)
    (h : twistBand r = q) : q.1.val 0 = twX r ∧ q.1.val 1 = twY r ∧ q.2 = twZ r := by
  subst h
  rw [twistBand_fst, pt_val_zero, pt_val_one, max_eq_left (twX_nonneg hr)]
  exact ⟨rfl, rfl, rfl⟩

/-- The parameters of a point of the half-twisted band are recovered from its coordinates. -/
theorem twT_twS_of_eq_twistBand {q : EuclideanHalfSpace 2 × ℝ} {r : ℝ × ℝ} (hr : r ∈ bandRect)
    (h : twistBand r = q) :
    (twT (q.1.val 0) (q.1.val 1), twS (q.1.val 0) (q.1.val 1) q.2) = r := by
  obtain ⟨h0, h1, h2⟩ := coord_of_eq_twistBand hr h
  rw [h0, h1, h2, twT_tw hr, twS_tw hr]

/-- The polar radius of the projection of a smooth rectangle inside the half-twisted band is
continuously differentiable. -/
theorem contDiffOn_sqrt_coord
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, twistBand r = Φ p) :
    ContDiffOn ℝ 1 (fun p => Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2)) bandRect := by
  refine (((contDiffOn_fst_val hΦ 0).pow 2).add ((contDiffOn_fst_val hΦ 1).pow 2)).sqrt
    fun p hp => ?_
  obtain ⟨r, hr, h⟩ := hsub p hp
  obtain ⟨h0, h1, -⟩ := coord_of_eq_twistBand hr h
  have hR := tw_radius_pos hr
  have hsq := sqrt_twX_sq_add_twY_sq hr
  intro h0'
  rw [h0, h1] at h0'
  rw [h0', Real.sqrt_zero] at hsq
  linarith

/-- The projection of a rectangle inside the half-twisted band avoids the origin. -/
theorem sqrt_coord_pos (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, twistBand r = Φ p) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : 0 < Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2) := by
  obtain ⟨r, hr, h⟩ := hsub p hp
  obtain ⟨h0, h1, -⟩ := coord_of_eq_twistBand hr h
  rw [h0, h1, sqrt_twX_sq_add_twY_sq hr]
  exact tw_radius_pos hr

/-- The parameter along the half-twisted band of the points of a smooth rectangle inside it is
continuously differentiable. -/
theorem contDiffOn_twT_comp
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, twistBand r = Φ p) :
    ContDiffOn ℝ 1 (fun p => twT ((Φ p).1.val 0) ((Φ p).1.val 1)) bandRect := by
  have hx := contDiffOn_fst_val hΦ 0
  have hy := contDiffOn_fst_val hΦ 1
  have hq : ContDiffOn ℝ 1 (fun p => (Φ p).1.val 1 /
      (Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2) + (Φ p).1.val 0)) bandRect :=
    hy.div ((contDiffOn_sqrt_coord hΦ hsub).add hx) fun p hp =>
      (add_pos_of_pos_of_nonneg (sqrt_coord_pos hsub hp) (Φ p).1.property).ne'
  exact contDiffOn_const.add (contDiffOn_const.mul hq.arctan)

/-- The parameter across the half-twisted band of the points of a smooth rectangle inside it is
continuously differentiable. -/
theorem contDiffOn_twS_comp
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, twistBand r = Φ p) :
    ContDiffOn ℝ 1 (fun p => twS ((Φ p).1.val 0) ((Φ p).1.val 1) (Φ p).2) bandRect := by
  have hx := contDiffOn_fst_val hΦ 0
  have hy := contDiffOn_fst_val hΦ 1
  have hz := contDiffOn_snd hΦ
  have hs := contDiffOn_sqrt_coord hΦ hsub
  have hq : ContDiffOn ℝ 1 (fun p => ((Φ p).2 * (Φ p).1.val 0 -
      (Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2) - 1) * (Φ p).1.val 1) /
      Real.sqrt ((Φ p).1.val 0 ^ 2 + (Φ p).1.val 1 ^ 2)) bandRect :=
    ((hz.mul hx).sub ((hs.sub contDiffOn_const).mul hy)).div hs fun p hp =>
      (sqrt_coord_pos hsub hp).ne'
  exact (contDiffOn_const.mul hq).add contDiffOn_const

/-- If `w = W ∘ ψ` on the rectangle and the derivative of `ψ` within the rectangle at `p` kills the
vector `v`, then so does the derivative of `w` within the rectangle at `p`. -/
private theorem fderivWithin_comp_eq_zero {W w : ℝ × ℝ → ℝ} {W' : ℝ × ℝ →L[ℝ] ℝ}
    {ψ : ℝ × ℝ → ℝ × ℝ} {ψ' : ℝ × ℝ →L[ℝ] ℝ × ℝ} {p v : ℝ × ℝ} (hp : p ∈ bandRect)
    (hψ : HasFDerivWithinAt ψ ψ' bandRect p) (hW : HasFDerivAt W W' (ψ p))
    (hw : ∀ q ∈ bandRect, w q = W (ψ q)) (hv : ψ' v = 0) :
    fderivWithin ℝ w bandRect p v = 0 := by
  have h := (hW.comp_hasFDerivWithinAt p hψ).congr hw (hw p hp)
  rw [h.fderivWithin (uniqueDiffOn_bandRect p hp), ContinuousLinearMap.comp_apply, hv, map_zero]

/-- A smooth rectangle with injective differential which lies inside the half-twisted band is a
reparametrisation of a part of it with nonvanishing Jacobian determinant. -/
theorem rectJac_twT_twS_ne_zero
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Φ bandRect)
    (hsub : ∀ p ∈ bandRect, ∃ r ∈ bandRect, twistBand r = Φ p) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ bandRect p)) :
    rectJac (fun p => twT ((Φ p).1.val 0) ((Φ p).1.val 1))
      (fun p => twS ((Φ p).1.val 0) ((Φ p).1.val 1) (Φ p).2) p ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hv0, hv1⟩ := exists_ne_zero_of_det_eq_zero hdet
  apply hv
  have hU := ((contDiffOn_twT_comp hΦ hsub).differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hV := ((contDiffOn_twS_comp hΦ hsub).differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hψ := hU.prodMk hV
  have hψv : ((fderivWithin ℝ (fun p => twT ((Φ p).1.val 0) ((Φ p).1.val 1)) bandRect p).prod
      (fderivWithin ℝ (fun p => twS ((Φ p).1.val 0) ((Φ p).1.val 1) (Φ p).2) bandRect p)) v =
      0 := Prod.ext hv0 hv1
  have hcoord : ∀ q ∈ bandRect,
      (Φ q).1.val 0 = twX (twT ((Φ q).1.val 0) ((Φ q).1.val 1),
        twS ((Φ q).1.val 0) ((Φ q).1.val 1) (Φ q).2) ∧
      (Φ q).1.val 1 = twY (twT ((Φ q).1.val 0) ((Φ q).1.val 1),
        twS ((Φ q).1.val 0) ((Φ q).1.val 1) (Φ q).2) ∧
      (Φ q).2 = twZ (twT ((Φ q).1.val 0) ((Φ q).1.val 1),
        twS ((Φ q).1.val 0) ((Φ q).1.val 1) (Φ q).2) := by
    intro q hq
    obtain ⟨r, hr, h⟩ := hsub q hq
    rw [twT_twS_of_eq_twistBand hr h]
    exact coord_of_eq_twistBand hr h
  exact eq_zero_of_fderivWithin_coord_eq_zero hΦ hp hinj
    (fderivWithin_comp_eq_zero hp hψ (hasFDerivAt_twX _) (fun q hq => (hcoord q hq).1) hψv)
    (fderivWithin_comp_eq_zero hp hψ (hasFDerivAt_twY _) (fun q hq => (hcoord q hq).2.1) hψv)
    (fderivWithin_comp_eq_zero hp hψ (hasFDerivAt_twZ _) (fun q hq => (hcoord q hq).2.2) hψv)

end Reparametrisation

/-! ### No flat rectangle has the ends of a rectangle inside the half-twisted band -/

section Main

/-- A continuous function on `[-1, 1]` whose values are `0` or `1` is constant: everywhere it takes
its value at `1 / 2`. -/
private theorem eq_half_of_zero_or_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (h01 : ∀ s ∈ Icc (-1 : ℝ) 1, f s = 0 ∨ f s = 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    f s = f (1 / 2) := by
  have hne : ∀ u ∈ Icc (-1 : ℝ) 1, f u ≠ 1 / 2 := fun u hu h => by
    rcases h01 u hu with h' | h' <;> rw [h'] at h <;> norm_num at h
  have key : (1 / 2 < f s ↔ 1 / 2 < f (1 / 2)) := by
    rcases le_total s (1 / 2) with hle | hle
    · exact lt_iff_lt_of_ne hle (hf.mono (Icc_subset_Icc hs.1 (by norm_num)))
        fun u hu => hne u ⟨hs.1.trans hu.1, hu.2.trans (by norm_num)⟩
    · exact (lt_iff_lt_of_ne hle (hf.mono (Icc_subset_Icc (by norm_num) hs.2))
        fun u hu => hne u ⟨le_trans (by norm_num) hu.1, hu.2.trans hs.2⟩).symm
  rcases h01 s hs with h | h <;> rcases h01 (1 / 2) half_mem_Icc with h' | h' <;>
    rw [h, h'] at key ⊢ <;> norm_num at key

/-- Let a rectangle of a system of bands in the thickened half-plane lie inside the half-twisted
band, each of its two ends having a point over one of the marked points `(0, -1)`, `(0, 1)`.
Then no smooth rectangle with the same two ends projects to the half-plane by an immersion.
Indeed the rectangle is a reparametrisation of the half-twisted band, whose Jacobian determinant
has a constant sign, so it runs along its two ends in the same direction, as the half-twisted
band does; a rectangle which projects to the half-plane by an immersion runs along its two
ends in opposite directions. -/
theorem false_of_flat_of_subset_twistBand {n m : ℕ}
    {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a) (j : Fin m)
    (hsub : ∀ p ∈ bandRect, a j p ∈ twistBand '' bandRect)
    (hmark : ∀ t ∈ ({0, 1} : Set ℝ), ∃ p ∈ bandRect, p.1 = t ∧ (a j p).1 ∈ markedPair)
    {g : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g bandRect)
    (hends : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → g p = a j p)
    (hflat : ∀ p ∈ bandRect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (g q).1) bandRect p)) : False := by
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect := hsys.2.1 j
  have hΦd := hsys.2.2.1 j
  have hΦi := hsys.2.2.2.1 j j
  have hΦb := hsys.2.2.2.2.1 j
  have hsub' : ∀ p ∈ bandRect, ∃ r ∈ bandRect, twistBand r = a j p := fun p hp => hsub p hp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp0 := mk_half_mem_bandRect h01
  have hp1 := mk_half_mem_bandRect h11
  -- the parameters on the half-twisted band of the points of the rectangle
  obtain ⟨U, hU⟩ : ∃ U : ℝ × ℝ → ℝ, U = fun p => twT ((a j p).1.val 0) ((a j p).1.val 1) :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ × ℝ → ℝ,
      V = fun p => twS ((a j p).1.val 0) ((a j p).1.val 1) (a j p).2 := ⟨_, rfl⟩
  have hUc : ContDiffOn ℝ 1 U bandRect := hU ▸ contDiffOn_twT_comp hΦ hsub'
  have hVc : ContDiffOn ℝ 1 V bandRect := hV ▸ contDiffOn_twS_comp hΦ hsub'
  have hψ : ∀ p ∈ bandRect, (U p, V p) ∈ bandRect ∧ twistBand (U p, V p) = a j p := by
    intro p hp
    obtain ⟨r, hr, h⟩ := hsub' p hp
    have e : (U p, V p) = r := by
      rw [hU, hV]
      exact twT_twS_of_eq_twistBand hr h
    rw [e]
    exact ⟨hr, h⟩
  have hJ : ∀ t ∈ Icc (0 : ℝ) 1, rectJac U V (t, 1 / 2) ≠ 0 := by
    intro t ht
    rw [hU, hV]
    exact rectJac_twT_twS_ne_zero hΦ hsub' (mk_half_mem_bandRect ht)
      (hΦd _ (mk_half_mem_bandRect ht))
  have hUend : ∀ p ∈ bandRect, (U p = 0 ∨ U p = 1 ↔ p.1 = 0 ∨ p.1 = 1) := by
    intro p hp
    obtain ⟨hmem, heq⟩ := hψ p hp
    rw [← hΦb p hp, ← heq]
    exact (isBandSystem_twistBand.2.2.2.2.1 0 (U p, V p) hmem).symm
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun s => U (t, s)) (Icc (-1 : ℝ) 1) :=
    fun t ht => hUc.continuousOn.comp (by fun_prop) fun s hs => ⟨ht, hs⟩
  have hconst0 : ∀ s ∈ Icc (-1 : ℝ) 1, U (0, s) = U (0, 1 / 2) := fun s hs =>
    eq_half_of_zero_or_one (hline 0 h01)
      (fun u hu => (hUend (0, u) ⟨h01, hu⟩).2 (Or.inl rfl)) hs
  have hconst1 : ∀ s ∈ Icc (-1 : ℝ) 1, U (1, s) = U (1, 1 / 2) := fun s hs =>
    eq_half_of_zero_or_one (hline 1 h11)
      (fun u hu => (hUend (1, u) ⟨h11, hu⟩).2 (Or.inr rfl)) hs
  have hτ0 := (hUend (0, 1 / 2) hp0).2 (Or.inl rfl)
  have hτ1 := (hUend (1, 1 / 2) hp1).2 (Or.inr rfl)
  -- the two ends of the rectangle lie on different ends of the half-twisted band
  have hne : U (0, 1 / 2) ≠ U (1, 1 / 2) := by
    intro heq
    obtain ⟨⟨t0, s0⟩, hq0, hq0t, hq0B⟩ := hmark 0 (by simp)
    obtain ⟨⟨t1, s1⟩, hq1, hq1t, hq1B⟩ := hmark 1 (by simp)
    obtain rfl : t0 = 0 := hq0t
    obtain rfl : t1 = 1 := hq1t
    obtain ⟨q, -, hq⟩ := existsUnique_twistBand_end_markedPair
      (t := U (0, 1 / 2)) hτ0
    have e0 : (U (0, s0), V (0, s0)) = q :=
      hq _ ⟨(hψ _ hq0).1, hconst0 s0 hq0.2, by rw [(hψ _ hq0).2]; exact hq0B⟩
    have e1 : (U (1, s1), V (1, s1)) = q :=
      hq _ ⟨(hψ _ hq1).1, (hconst1 s1 hq1.2).trans heq.symm, by rw [(hψ _ hq1).2]; exact hq1B⟩
    have e : a j (0, s0) = a j (1, s1) := by
      rw [← (hψ _ hq0).2, ← (hψ _ hq1).2, e0, e1]
    have := congrArg Prod.fst (hΦi _ hq0 _ hq1 e).2
    norm_num at this
  have hτ : (U (0, 1 / 2) = 0 ∧ U (1, 1 / 2) = 1) ∨ (U (0, 1 / 2) = 1 ∧ U (1, 1 / 2) = 0) := by
    rcases hτ0 with h | h <;> rcases hτ1 with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hne
  have hVV := snd_mul_snd_pos_of_rectJac_ne_zero hUc hVc hJ (fun p hp => (hψ p hp).1.1) hconst0
    hconst1 hτ
  -- the rectangle with flat projection
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) 1 (fun q => (g q).1) bandRect := fun p hp =>
    ((hg p hp).fst).of_le (by simp)
  have hXc := contDiffOn_fst_val hg 0
  have hYc := contDiffOn_fst_val hg 1
  have hJg : ∀ t ∈ Icc (0 : ℝ) 1,
      rectJac (fun q => (g q).1.val 0) (fun q => (g q).1.val 1) (t, 1 / 2) ≠ 0 := fun t ht =>
    rectJac_ne_zero_of_injective_mfderivWithin hf (mk_half_mem_bandRect ht)
      (hflat _ (mk_half_mem_bandRect ht))
  -- its two ends, in terms of the parameters
  have hgend : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 →
      (∀ s ∈ Icc (-1 : ℝ) 1, U (t, s) = U (t, 1 / 2)) →
      ∃ c₀ : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1,
        (g (t, s)).1.val 0 = 0 ∧ (g (t, s)).1.val 1 = c₀ + -(1 / 4) * V (t, s) := by
    intro t ht hte hconst
    rcases (hUend (t, 1 / 2) (mk_half_mem_bandRect ht)).2 hte with h | h
    · refine ⟨-(7 / 8), fun s hs => ?_⟩
      have hts : (t, s) ∈ bandRect := ⟨ht, hs⟩
      rw [hends _ hts hte, ← (hψ _ hts).2, hconst s hs, h, twistBand_zero, pt_val_zero,
        pt_val_one, max_self]
      exact ⟨rfl, rfl⟩
    · refine ⟨9 / 8, fun s hs => ?_⟩
      have hts : (t, s) ∈ bandRect := ⟨ht, hs⟩
      rw [hends _ hts hte, ← (hψ _ hts).2, hconst s hs, h, twistBand_one, pt_val_zero,
        pt_val_one, max_self]
      exact ⟨rfl, rfl⟩
  obtain ⟨c₀, hc₀⟩ := hgend 0 h01 (Or.inl rfl) hconst0
  obtain ⟨c₁, hc₁⟩ := hgend 1 h11 (Or.inr rfl) hconst1
  have hXe : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (g p).1.val 0 = 0 := by
    rintro ⟨t, s⟩ hp (h | h)
    · obtain rfl : t = 0 := h
      exact (hc₀ s hp.2).1
    · obtain rfl : t = 1 := h
      exact (hc₁ s hp.2).1
  have hYY := snd_mul_snd_neg_of_rectJac_ne_zero hXc hYc hJg (fun p _ => (g p).1.property) hXe
  -- the derivatives along the ends
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c' : ℝ,
      (∀ s ∈ Icc (-1 : ℝ) 1, (g (t, s)).1.val 1 = c' + -(1 / 4) * V (t, s)) →
      fderivWithin ℝ (fun q => (g q).1.val 1) bandRect (t, 1 / 2) (0, 1) =
        -(1 / 4) * fderivWithin ℝ V bandRect (t, 1 / 2) (0, 1) := by
    intro t ht c' hc'
    have hVd := hasDerivWithinAt_snd ht
      (hVc.differentiableOn one_ne_zero _ (mk_half_mem_bandRect ht))
    refine fderivWithin_apply_snd ht
      (hYc.differentiableOn one_ne_zero _ (mk_half_mem_bandRect ht)) ?_
    exact ((hVd.const_mul (-(1 / 4))).const_add c').congr hc' (hc' _ half_mem_Icc)
  rw [hder 0 h01 c₀ fun s hs => (hc₀ s hs).2, hder 1 h11 c₁ fun s hs => (hc₁ s hs).2] at hYY
  nlinarith

end Main

/-! ### Bands turned about the core of the semicircular band -/

section Turn

variable {θ : ℝ → ℝ}

/-- The first coordinate of the band obtained from the semicircular band of scale `1` by turning
it about its core by the angle `θ t` at the parameter `t`. -/
noncomputable def turnX (θ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sin (Real.pi * p.1) + Real.cos (θ p.1) * Real.sin (Real.pi * p.1) * (rho p.2 - 1)

/-- The second coordinate of the turned band. -/
noncomputable def turnY (θ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.cos (Real.pi * p.1) + -Real.cos (θ p.1) * Real.cos (Real.pi * p.1) * (rho p.2 - 1)

/-- The height of the turned band. -/
noncomputable def turnZ (θ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sin (θ p.1) * (rho p.2 - 1)

/-- The semicircular band of scale `1` turned about its core by the angle `θ t` at the parameter
`t`.  Its core is the semicircle of radius `1` about the origin at height `0`; across the core
the band runs in the direction which makes the angle `θ t` with the half-plane.  For `θ = 0` it
is the semicircular band, and for `θ t = π t` it is the half-twisted band. -/
noncomputable def turnBand (θ : ℝ → ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band (turnX θ) (turnY θ) (turnZ θ)

/-- The band turned by the angle `0` is the semicircular band of scale `1` at height `0`. -/
theorem turnBand_zero_angle : turnBand (fun _ => 0) = arcBand 1 fun _ => 0 := by
  funext p
  have hx : turnX (fun _ => 0) p = arcX 1 p := by
    simp only [turnX, arcX, Real.cos_zero]
    ring
  have hy : turnY (fun _ => 0) p = arcY 1 p := by
    simp only [turnY, arcY, Real.cos_zero]
    ring
  have hz : turnZ (fun _ => 0) p = 0 := by simp [turnZ]
  rw [turnBand, arcBand, band, band, hx, hy, hz]

/-- The first coordinate of a turned band is its polar radius `1 + (rho s - 1) cos (θ t)` times
`sin (π t)`. -/
theorem turnX_eq (θ : ℝ → ℝ) (p : ℝ × ℝ) :
    turnX θ p = (1 + (rho p.2 - 1) * Real.cos (θ p.1)) * Real.sin (Real.pi * p.1) := by
  unfold turnX; ring

/-- The second coordinate of a turned band is the opposite of its polar radius
`1 + (rho s - 1) cos (θ t)` times `cos (π t)`. -/
theorem turnY_eq (θ : ℝ → ℝ) (p : ℝ × ℝ) :
    turnY θ p = -((1 + (rho p.2 - 1) * Real.cos (θ p.1)) * Real.cos (Real.pi * p.1)) := by
  unfold turnY; ring

/-- The polar radius of the projection of a turned band is positive on the rectangle. -/
theorem turn_radius_pos (θ : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 < 1 + (rho p.2 - 1) * Real.cos (θ p.1) := by
  have h1 := rho_ge (bandRect_snd hp).1
  have h2 := rho_le (bandRect_snd hp).2
  have h3 := Real.cos_le_one (θ p.1)
  have h4 := Real.neg_one_le_cos (θ p.1)
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h2),
    mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1),
    mul_nonneg (by linarith : (0:ℝ) ≤ Real.cos (θ p.1) + 1) (sub_nonneg.2 h2),
    mul_nonneg (by linarith : (0:ℝ) ≤ Real.cos (θ p.1) + 1) (sub_nonneg.2 h1)]

/-- The first coordinate of a turned band is nonnegative on the rectangle. -/
theorem turnX_nonneg (θ : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 ≤ turnX θ p := by
  rw [turnX_eq]
  exact mul_nonneg (turn_radius_pos θ hp).le (sin_pi_mul_nonneg (bandRect_fst hp))

/-- On the rectangle the first coordinate of a turned band vanishes exactly at the two ends `t = 0`
and `t = 1`. -/
theorem turnX_eq_zero_iff (θ : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    turnX θ p = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [turnX_eq, mul_eq_zero, sin_pi_mul_eq_zero_iff (bandRect_fst hp)]
  have := (turn_radius_pos θ hp).ne'
  tauto

/-- The derivative of the first coordinate of a turned band, `θ'` being the derivative of the
angle. -/
noncomputable def turnX' (θ : ℝ → ℝ) (θ' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.cos (Real.pi * p.1) +
      (-Real.sin (θ p.1) * θ' * Real.sin (Real.pi * p.1) +
        Real.cos (θ p.1) * (Real.pi * Real.cos (Real.pi * p.1))) * (rho p.2 - 1)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.cos (θ p.1) * Real.sin (Real.pi * p.1) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the second coordinate of a turned band. -/
noncomputable def turnY' (θ : ℝ → ℝ) (θ' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.pi * Real.sin (Real.pi * p.1) +
      (-(-Real.sin (θ p.1) * θ') * Real.cos (Real.pi * p.1) +
        -Real.cos (θ p.1) * -(Real.pi * Real.sin (Real.pi * p.1))) * (rho p.2 - 1)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-Real.cos (θ p.1) * Real.cos (Real.pi * p.1) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the height of a turned band. -/
noncomputable def turnZ' (θ : ℝ → ℝ) (θ' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (Real.cos (θ p.1) * θ' * (rho p.2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.sin (θ p.1) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Where the angle is differentiable, the first coordinate of a turned band has the derivative
`turnX'`. -/
theorem hasFDerivAt_turnX {θ' : ℝ} {p : ℝ × ℝ} (hθ : HasDerivAt θ θ' p.1) :
    HasFDerivAt (turnX θ) (turnX' θ θ' p) p :=
  hasFDerivAt_add_mul_fst_snd (hasDerivAt_sin_pi' p.1) (hθ.cos.mul (hasDerivAt_sin_pi' p.1))
    (hasDerivAt_rho_sub_one p.2)

/-- Where the angle is differentiable, the second coordinate of a turned band has the derivative
`turnY'`. -/
theorem hasFDerivAt_turnY {θ' : ℝ} {p : ℝ × ℝ} (hθ : HasDerivAt θ θ' p.1) :
    HasFDerivAt (turnY θ) (turnY' θ θ' p) p := by
  have h1 : HasDerivAt (fun t => -Real.cos (Real.pi * t)) (Real.pi * Real.sin (Real.pi * p.1))
      p.1 := by simpa using hasDerivAt_neg_cos_pi 1 p.1
  exact hasFDerivAt_add_mul_fst_snd h1 (hθ.cos.neg.mul (hasDerivAt_cos_pi p.1))
    (hasDerivAt_rho_sub_one p.2)

/-- Where the angle is differentiable, the height of a turned band has the derivative `turnZ'`. -/
theorem hasFDerivAt_turnZ {θ' : ℝ} {p : ℝ × ℝ} (hθ : HasDerivAt θ θ' p.1) :
    HasFDerivAt (turnZ θ) (turnZ' θ θ' p) p :=
  hasFDerivAt_mul_fst_snd hθ.sin (hasDerivAt_rho_sub_one p.2)

/-- The differential of a turned band is injective wherever its polar radius does not vanish. -/
theorem turn_deriv_injective {θ' : ℝ} {p : ℝ × ℝ}
    (hp : 1 + (rho p.2 - 1) * Real.cos (θ p.1) ≠ 0) (v : ℝ × ℝ)
    (h1 : turnX' θ θ' p v = 0) (h2 : turnY' θ θ' p v = 0) (h3 : turnZ' θ θ' p v = 0) : v = 0 := by
  simp only [turnX', turnY', turnZ', add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2 h3
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have hsc' := Real.sin_sq_add_cos_sq (θ p.1)
  have key : Real.pi * v.1 * (1 + (rho p.2 - 1) * Real.cos (θ p.1)) = 0 := by
    linear_combination Real.cos (Real.pi * p.1) * h1 + Real.sin (Real.pi * p.1) * h2 -
      Real.pi * v.1 * (1 + (rho p.2 - 1) * Real.cos (θ p.1)) * hsc
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h Real.pi_ne_zero
      · exact h
    · exact absurd h hp
  rw [hv1] at h1 h2 h3
  have hv2 : v.2 = 0 := by
    linear_combination 4 * Real.cos (θ p.1) * Real.sin (Real.pi * p.1) * h1 -
      4 * Real.cos (θ p.1) * Real.cos (Real.pi * p.1) * h2 + 4 * Real.sin (θ p.1) * h3 -
      v.2 * Real.cos (θ p.1) ^ 2 * hsc - v.2 * hsc'
  exact Prod.ext hv1 hv2

/-- The first coordinate of a turned band is as smooth as the angle. -/
theorem contDiff_turnX {n : WithTop ℕ∞} (hθ : ContDiff ℝ n θ) : ContDiff ℝ n (turnX θ) := by
  unfold turnX rho
  fun_prop

/-- The second coordinate of a turned band is as smooth as the angle. -/
theorem contDiff_turnY {n : WithTop ℕ∞} (hθ : ContDiff ℝ n θ) : ContDiff ℝ n (turnY θ) := by
  unfold turnY rho
  fun_prop

/-- The height of a turned band is as smooth as the angle. -/
theorem contDiff_turnZ {n : WithTop ℕ∞} (hθ : ContDiff ℝ n θ) : ContDiff ℝ n (turnZ θ) := by
  unfold turnZ rho
  fun_prop

/-- A turned band is smooth on the rectangle. -/
theorem contMDiffOn_turnBand (hθ : ContDiff ℝ ∞ θ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (turnBand θ) bandRect :=
  contMDiffOn_band (contDiff_turnX hθ).contDiffOn (contDiff_turnY hθ).contDiffOn
    (contDiff_turnZ hθ).contDiffOn fun _ hq => turnX_nonneg θ hq

/-- A turned band is an embedded rectangle meeting the boundary in its two ends. -/
theorem isBandSystem_turnBand (hθ : ContDiff ℝ ∞ θ) :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => turnBand θ) := by
  refine isBandSystem_single (contMDiffOn_turnBand hθ) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun p hp => ?_)
  · have hd : HasDerivAt θ (deriv θ p.1) p.1 :=
      (hθ.differentiable (by simp) p.1).hasDerivAt
    exact injective_mfderivWithin_band hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_turnX hd).hasFDerivWithinAt (hasFDerivAt_turnY hd).hasFDerivWithinAt
      (hasFDerivAt_turnZ hd).hasFDerivWithinAt (fun _ hq => turnX_nonneg θ hq)
      (fun v h1 h2 h3 => turn_deriv_injective (turn_radius_pos θ hp).ne' v h1 h2 h3)
  · obtain ⟨h1, h2, h3⟩ := (band_eq_iff (turnX_nonneg θ hp) (turnX_nonneg θ hq)).1 h
    rw [turnX_eq, turnX_eq] at h1
    rw [turnY_eq, turnY_eq, neg_inj] at h2
    obtain ⟨hR, ht⟩ := polar_injective (turn_radius_pos θ hp) (turn_radius_pos θ hq)
      (bandRect_fst hp) (bandRect_fst hq) h1 h2
    refine Prod.ext ht ?_
    simp only [turnZ] at h3
    rw [← ht] at hR h3
    have hsc := Real.sin_sq_add_cos_sq (θ p.1)
    have hδ : rho p.2 - 1 = rho q.2 - 1 := by
      linear_combination Real.cos (θ p.1) * hR + Real.sin (θ p.1) * h3 -
        (rho p.2 - rho q.2) * hsc
    unfold rho at hδ
    linarith
  · rw [turnBand, band_mem_boundary_iff, ← turnX_eq_zero_iff θ hp]
    exact ⟨fun h => le_antisymm h (turnX_nonneg θ hp), fun h => h.le⟩

/-- The end `t = 0` of a turned band whose angle vanishes there is the end of the semicircular
band. -/
theorem turnBand_zero (h0 : θ 0 = 0) (s : ℝ) : turnBand θ (0, s) = (pt 0 (-rho s), 0) := by
  have hx : turnX θ (0, s) = 0 := by simp [turnX]
  have hy : turnY θ (0, s) = -rho s := by simp [turnY, h0]; ring
  have hz : turnZ θ (0, s) = 0 := by simp [turnZ, h0]
  rw [turnBand, band, hx, hy, hz]

/-- The end `t = 1` of a turned band whose angle vanishes there is the end of the semicircular
band. -/
theorem turnBand_one (h1 : θ 1 = 0) (s : ℝ) : turnBand θ (1, s) = (pt 0 (rho s), 0) := by
  have hx : turnX θ (1, s) = 0 := by simp [turnX]
  have hy : turnY θ (1, s) = rho s := by simp [turnY, h1]
  have hz : turnZ θ (1, s) = 0 := by simp [turnZ, h1]
  rw [turnBand, band, hx, hy, hz]

/-- The two ends of a turned band whose angle vanishes at both ends are horizontal, at height
`0`. -/
theorem turnBand_snd_of_end (h0 : θ 0 = 0) (h1 : θ 1 = 0) {p : ℝ × ℝ}
    (hp : p.1 = 0 ∨ p.1 = 1) : (turnBand θ p).2 = 0 := by
  obtain ⟨t, s⟩ := p
  rcases hp with h | h
  · obtain rfl : t = 0 := h
    rw [turnBand_zero h0]
  · obtain rfl : t = 1 := h
    rw [turnBand_one h1]

/-- Each end of a turned band whose angle vanishes at both ends has exactly one point over the
marked points `(0, -1)` and `(0, 1)`. -/
theorem existsUnique_turnBand_end_markedPair (h0 : θ 0 = 0) (h1 : θ 1 = 0) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (turnBand θ p).1 ∈ markedPair := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨(t, 1 / 2), ⟨mk_half_mem_bandRect ht', rfl, ?_⟩, ?_⟩
  · rcases ht with rfl | rfl
    · rw [turnBand_zero h0, rho_half]
      exact Or.inl rfl
    · rw [turnBand_one h1, rho_half]
      exact Or.inr rfl
  · rintro ⟨t', s⟩ ⟨hq, rfl, hqB⟩
    have hs := bandRect_snd hq
    have hρ := rho_ge hs.1
    have : s = 1 / 2 := by
      rcases ht with h | h
      · obtain rfl : t' = 0 := h
        rw [turnBand_zero h0] at hqB
        simp only [markedPair, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at hqB
        rcases hqB with h | h
        · exact rho_eq_one_iff.1 (neg_inj.1 h)
        · linarith
      · obtain rfl : t' = 1 := h
        rw [turnBand_one h1] at hqB
        simp only [markedPair, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at hqB
        rcases hqB with h | h
        · linarith
        · exact rho_eq_one_iff.1 h
    rw [this]

/-- The projection to the half-plane of a turned band has injective differential wherever the
band is not upright. -/
theorem turn_proj_deriv_injective {θ' : ℝ} {p : ℝ × ℝ}
    (hp : 1 + (rho p.2 - 1) * Real.cos (θ p.1) ≠ 0) (hc : Real.cos (θ p.1) ≠ 0) (v : ℝ × ℝ)
    (h1 : turnX' θ θ' p v = 0) (h2 : turnY' θ θ' p v = 0) : v = 0 := by
  simp only [turnX', turnY', add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have key : Real.pi * v.1 * (1 + (rho p.2 - 1) * Real.cos (θ p.1)) = 0 := by
    linear_combination Real.cos (Real.pi * p.1) * h1 + Real.sin (Real.pi * p.1) * h2 -
      Real.pi * v.1 * (1 + (rho p.2 - 1) * Real.cos (θ p.1)) * hsc
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h Real.pi_ne_zero
      · exact h
    · exact absurd h hp
  rw [hv1] at h1 h2
  have hv2 : Real.cos (θ p.1) * v.2 = 0 := by
    linear_combination 4 * Real.sin (Real.pi * p.1) * h1 - 4 * Real.cos (Real.pi * p.1) * h2 -
      Real.cos (θ p.1) * v.2 * hsc
  exact Prod.ext hv1 ((mul_eq_zero.1 hv2).resolve_left hc)

/-- The projection to the half-plane of a turned band is not an immersion at a point where the
band is upright. -/
theorem not_injective_mfderivWithin_turnBand (hθ : ContDiff ℝ ∞ θ) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (hc : Real.cos (θ p.1) = 0) :
    ¬ Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (turnBand θ q).1) bandRect p) := by
  have hd : HasDerivAt θ (deriv θ p.1) p.1 := (hθ.differentiable (by simp) p.1).hasDerivAt
  have h : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => pt (turnX θ q) (turnY θ q)) bandRect p =
      planeMap (turnX' θ (deriv θ p.1) p) (turnY' θ (deriv θ p.1) p) :=
    (hasMFDerivWithinAt_pt hp (hasFDerivAt_turnX hd).hasFDerivWithinAt
      (hasFDerivAt_turnY hd).hasFDerivWithinAt
      (fun _ hq => turnX_nonneg θ hq)).mfderivWithin (uniqueMDiffOn_bandRect p hp)
  intro hinj
  have h0 : planeMap (turnX' θ (deriv θ p.1) p) (turnY' θ (deriv θ p.1) p) ((0 : ℝ), (1 : ℝ)) =
      planeMap (turnX' θ (deriv θ p.1) p) (turnY' θ (deriv θ p.1) p) 0 := by
    rw [map_zero]
    ext i
    fin_cases i
    · show turnX' θ (deriv θ p.1) p ((0 : ℝ), (1 : ℝ)) = 0
      simp [turnX', hc]
    · show turnY' θ (deriv θ p.1) p ((0 : ℝ), (1 : ℝ)) = 0
      simp [turnY', hc]
  have hv : ((0 : ℝ), (1 : ℝ)) = (0 : ℝ × ℝ) := hinj (by
    show mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => pt (turnX θ q) (turnY θ q)) bandRect p _ =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => pt (turnX θ q) (turnY θ q)) bandRect p _
    rw [h]
    exact h0)
  exact one_ne_zero (congrArg Prod.snd hv)

/-- A family of turned bands whose angle depends smoothly on a parameter is a smooth
deformation. -/
theorem isSmoothBandDeformation_turnBand {Θ : ℝ → ℝ → ℝ}
    (hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 q.2) :
    IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ => (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ))
      (fun u (_ : Fin 1) => turnBand (Θ u)) := by
  refine ⟨fun i => i.elim0, fun _ => ?_⟩
  have hΘ' : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Θ p.1 p.2.1) :=
    hΘ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.sin (Real.pi * p.2.1)) := by fun_prop
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => Real.cos (Real.pi * p.2.1)) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => rho p.2.2 - 1) := by
    unfold rho
    fun_prop
  have hX : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => turnX (Θ p.1) p.2) :=
    hs.add ((hΘ'.cos.mul hs).mul hr)
  have hY : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => turnY (Θ p.1) p.2) :=
    hc.neg.add ((hΘ'.cos.neg.mul hc).mul hr)
  have hZ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => turnZ (Θ p.1) p.2) :=
    hΘ'.sin.mul hr
  exact contMDiffOn_band hX.contDiffOn hY.contDiffOn hZ.contDiffOn
    fun p hp => turnX_nonneg _ hp.2

/-- A band turned by an angle which vanishes at both ends can be turned back, with its ends
fixed, into the semicircular band, whose projection to the half-plane is an immersion. -/
theorem exists_flat_deformation_turnBand (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0) (h1 : θ 1 = 0) :
    ∃ G : ℝ → Fin 1 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ,
      IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun _ => (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)) G ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (G u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u 0 p = turnBand θ p) ∧
      (∀ p ∈ bandRect, G 0 0 p = turnBand θ p) ∧
      ∀ p ∈ bandRect, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (G 1 0 q).1) bandRect p) := by
  have hΘ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (1 - q.1) * θ q.2) :=
    (contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)
  have hsys : ∀ u : ℝ, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => turnBand fun t => (1 - u) * θ t) :=
    fun u => isBandSystem_turnBand (contDiff_const.mul hθ)
  have hend : ∀ u : ℝ, ∀ p : ℝ × ℝ, p.1 = 0 ∨ p.1 = 1 →
      turnBand (fun t => (1 - u) * θ t) p = turnBand θ p := by
    rintro u ⟨t, s⟩ he
    rcases he with h | h
    · obtain rfl : t = 0 := h
      rw [turnBand_zero (θ := fun t => (1 - u) * θ t) (by rw [h0, mul_zero]), turnBand_zero h0]
    · obtain rfl : t = 1 := h
      rw [turnBand_one (θ := fun t => (1 - u) * θ t) (by rw [h1, mul_zero]), turnBand_one h1]
  have hzero : turnBand (fun t => (1 - 0) * θ t) = turnBand θ := by
    simp only [sub_zero, one_mul]
  have hflat : ∀ p ∈ bandRect, Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
      (fun q => (turnBand (fun t => (1 - 1) * θ t) q).1) bandRect p) := by
    intro p hp
    have hd : HasDerivAt (fun t => (1 - 1) * θ t) ((1 - 1) * deriv θ p.1) p.1 :=
      ((hθ.differentiable (by simp) p.1).hasDerivAt).const_mul _
    have hc : Real.cos ((fun t => (1 - 1) * θ t) p.1) = 1 := by simp
    refine injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_turnX hd).hasFDerivWithinAt (hasFDerivAt_turnY hd).hasFDerivWithinAt
      (fun _ hq => turnX_nonneg _ hq) fun v hv1 hv2 => ?_
    exact turn_proj_deriv_injective (turn_radius_pos _ hp).ne' (by rw [hc]; exact one_ne_zero) v
      hv1 hv2
  refine ⟨fun u _ => turnBand fun t => (1 - u) * θ t, ?_, ?_, ?_, ?_, ?_⟩
  · exact isSmoothBandDeformation_turnBand (Θ := fun u t => (1 - u) * θ t) hΘ
  · exact fun u _ => hsys u
  · exact fun u _ p _ he => hend u p he
  · exact fun p _ => congrFun hzero p
  · exact hflat

end Turn

/-! ### Heights of the ends over a marked point -/

section EndHeights

variable {F : Type*} [TopologicalSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H F]

/-- A point of a system of bands on the boundary of the thickened surface lies on an end of a
rectangle. -/
theorem exists_end_of_mem_boundary {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {q : F × ℝ}
    (hq : q ∈ bandSystemSet c a) (hbd : q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) :
    ∃ j, ∃ p ∈ bandRect, (p.1 = 0 ∨ p.1 = 1) ∧ a j p = q := by
  rcases hq with hq | hq
  · exact absurd hbd (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint q).1
      (bandSet_subset_interior h.1 hq))
  · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hq
    exact ⟨j, p, hp, (h.2.2.2.2.1 j p hp).1 hbd, rfl⟩

/-- A continuous rectangle all of whose points have height `h` or `k` has constant height. -/
theorem snd_eq_of_forall_eq_or_eq {g : ℝ × ℝ → F × ℝ} (hg : ContinuousOn g bandRect) {h k : ℝ}
    (hsub : ∀ p ∈ bandRect, (g p).2 = h ∨ (g p).2 = k) {p q : ℝ × ℝ} (hp : p ∈ bandRect)
    (hq : q ∈ bandRect) : (g p).2 = (g q).2 := by
  by_contra hne
  have hconn : IsPreconnected ((fun p => (g p).2) '' bandRect) :=
    convex_bandRect.isPreconnected.image _ (continuous_snd.comp_continuousOn hg)
  have hmid : ((g p).2 + (g q).2) / 2 ∈ (fun p => (g p).2) '' bandRect := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hconn.Icc_subset ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨by linarith, by linarith⟩
    · exact hconn.Icc_subset ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hre⟩ := hmid
  have hre' : (g r).2 = ((g p).2 + (g q).2) / 2 := hre
  rcases hsub p hp with h1 | h1 <;> rcases hsub q hq with h2 | h2 <;>
    rcases hsub r hr with h3 | h3 <;> rw [h1, h2] at hne hre' <;> rw [h3] at hre' <;>
    first | exact hne rfl | exact hne (by linarith)

/-- Along a deformation through systems of bands with horizontal ends, each end having exactly
one point over the finite set `B`, two different ends over the same point of `B` keep the
order of their heights: if the first lies below the second at time `0`, it does at time `1`. -/
theorem end_height_lt_of_deformation [T1Space F] {B : Set F} (hB : B.Finite) {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem (I.prod 𝓘(ℝ, ℝ)) (c u) (a u))
    (hhor : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 →
      p.1 = 0 ∨ p.1 = 1 → (a u j p).2 = (a u j q).2)
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a u j p).1 ∈ B)
    {b : F} (hb : b ∈ B) {j j' : Fin m} {t t' : ℝ} (ht : t ∈ ({0, 1} : Set ℝ))
    (ht' : t' ∈ ({0, 1} : Set ℝ)) (hne : j ≠ j' ∨ t ≠ t')
    (h0 : ∃ p ∈ bandRect, p.1 = t ∧ (a 0 j p).1 = b)
    (h0' : ∃ p ∈ bandRect, p.1 = t' ∧ (a 0 j' p).1 = b)
    (hlt : (a 0 j (t, 1 / 2)).2 < (a 0 j' (t', 1 / 2)).2) :
    (a 1 j (t, 1 / 2)).2 < (a 1 j' (t', 1 / 2)).2 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have htI : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have hcont : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => a x.1 j x.2) (univ ×ˢ bandRect) :=
    fun j => (hsm.2 j).continuousOn
  have hcontF : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => (a x.1 j x.2).1) (univ ×ˢ bandRect) :=
    fun j => continuous_fst.comp_continuousOn (hcont j)
  -- the height of an end is a continuous function of the time
  have hheight : ∀ (j : Fin m) {t : ℝ}, t ∈ ({0, 1} : Set ℝ) →
      Continuous fun u : ℝ => (a u j (t, 1 / 2)).2 := by
    intro j t ht
    have hmap : Continuous fun u : ℝ => ((u, ((t, 1 / 2) : ℝ × ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    exact continuous_snd.comp ((hcont j).comp_continuous hmap
      fun u => ⟨mem_univ _, mk_half_mem_bandRect (htI ht)⟩)
  by_contra hge
  rw [not_lt] at hge
  -- at some time the two ends have the same height
  obtain ⟨u, hu, hueq⟩ : ∃ u ∈ Icc (0 : ℝ) 1,
      (a u j (t, 1 / 2)).2 - (a u j' (t', 1 / 2)).2 = 0 := by
    have hf : ContinuousOn (fun u : ℝ => (a u j (t, 1 / 2)).2 - (a u j' (t', 1 / 2)).2)
        (Icc 0 1) := ((hheight j ht).sub (hheight j' ht')).continuousOn
    exact intermediate_value_Icc zero_le_one hf ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, hpt, hpb⟩ := exists_end_over_of_deformation hB (hcontF j)
    (fun v hv => hend v hv j t ht) hb h01 h0 hu
  obtain ⟨p', hp', hpt', hpb'⟩ := exists_end_over_of_deformation hB (hcontF j')
    (fun v hv => hend v hv j' t' ht') hb h01 h0' hu
  have e : a u j p = a u j' p' := by
    refine Prod.ext (hpb.trans hpb'.symm) ?_
    rw [hhor u hu j p hp (t, 1 / 2) (mk_half_mem_bandRect (htI ht)) hpt (by rw [hpt]; exact ht),
      hhor u hu j' p' hp' (t', 1 / 2) (mk_half_mem_bandRect (htI ht')) hpt'
        (by rw [hpt']; exact ht')]
    linarith
  obtain ⟨rfl, rfl⟩ := (hsys u hu).2.2.2.1 j j' p hp p' hp' e
  rcases hne with h | h
  · exact h rfl
  · exact h (hpt.symm.trans hpt')

end EndHeights

/-! ### Two semicircular bands ending over the same marked point -/

section TwoArcs

/-- Three marked points on the boundary line of the closed half-plane: `(0, -3/4)`,
`(0, -3/2)` and `(0, 1)`. -/
noncomputable def markedThree : Set (EuclideanHalfSpace 2) :=
  {pt 0 (-(3 / 4)), pt 0 (-(3 / 2)), pt 0 1}

/-- The set of the three marked points is finite. -/
theorem finite_markedThree : markedThree.Finite := by
  unfold markedThree
  exact toFinite _

/-- Each end of the semicircular band of scale `lam` has exactly one point over a set `B` of
points of the half-plane, when on each end exactly one parameter gives a point of `B`. -/
theorem existsUnique_arcBand_end_of {lam : ℝ} (ζ : ℝ × ℝ → ℝ) {B : Set (EuclideanHalfSpace 2)}
    {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ Icc (-1 : ℝ) 1) (hs₁ : s₁ ∈ Icc (-1 : ℝ) 1)
    (h0 : pt 0 (-(lam * rho s₀)) ∈ B) (h1 : pt 0 (lam * rho s₁) ∈ B)
    (hB0 : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → pt 0 (-(lam * rho s)) ∈ B → s = s₀)
    (hB1 : ∀ s : ℝ, -1 ≤ s → s ≤ 1 → pt 0 (lam * rho s) ∈ B → s = s₁)
    {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand lam ζ p).1 ∈ B := by
  rcases ht with rfl | rfl
  · refine ⟨(0, s₀), ⟨⟨⟨le_rfl, zero_le_one⟩, hs₀⟩, rfl, ?_⟩, ?_⟩
    · rw [arcBand_zero_fst]
      exact h0
    · rintro ⟨t', s⟩ ⟨hq, ht', hqB⟩
      obtain rfl : t' = 0 := ht'
      rw [arcBand_zero_fst] at hqB
      rw [hB0 s (bandRect_snd hq).1 (bandRect_snd hq).2 hqB]
  · refine ⟨(1, s₁), ⟨⟨⟨zero_le_one, le_rfl⟩, hs₁⟩, rfl, ?_⟩, ?_⟩
    · rw [arcBand_one_fst]
      exact h1
    · rintro ⟨t', s⟩ ⟨hq, ht', hqB⟩
      obtain rfl : t' = 1 := ht'
      rw [arcBand_one_fst] at hqB
      rw [hB1 s (bandRect_snd hq).1 (bandRect_snd hq).2 hqB]

/-- The value of `rho` at `-1/2` is `3/4`. -/
theorem rho_neg_half : rho (-(1 / 2)) = 3 / 4 := by
  unfold rho; norm_num

/-- The value of `rho` at `-5/6` is `2/3`. -/
theorem rho_neg_five_sixths : rho (-(5 / 6)) = 2 / 3 := by
  unfold rho; norm_num

/-- Each end of the semicircular band of scale `1` has exactly one point over the three marked
points: it runs from `(0, -3/4)` to `(0, 1)`. -/
theorem existsUnique_arcBand_one_end_markedThree (ζ : ℝ × ℝ → ℝ) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand 1 ζ p).1 ∈ markedThree := by
  refine existsUnique_arcBand_end_of ζ (s₀ := -(1 / 2)) (s₁ := 1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ?_ ?_ (fun s hs hs' h => ?_) (fun s hs hs' h => ?_) ht
  · rw [rho_neg_half, one_mul]
    exact Or.inl rfl
  · rw [rho_half, one_mul]
    exact Or.inr (Or.inr rfl)
  · have hr := rho_ge hs
    have hr' := rho_le hs'
    simp only [markedThree, one_mul, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at h
    unfold rho at *
    rcases h with h | h | h <;> linarith
  · have hr := rho_ge hs
    have hr' := rho_le hs'
    simp only [markedThree, one_mul, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at h
    unfold rho at *
    rcases h with h | h | h <;> linarith

/-- Each end of the semicircular band of scale `3/2` has exactly one point over the three
marked points: it runs from `(0, -3/2)` to `(0, 1)`. -/
theorem existsUnique_arcBand_three_halves_end_markedThree (ζ : ℝ × ℝ → ℝ) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (arcBand (3 / 2) ζ p).1 ∈ markedThree := by
  refine existsUnique_arcBand_end_of ζ (s₀ := 1 / 2) (s₁ := -(5 / 6)) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ?_ ?_ (fun s hs hs' h => ?_) (fun s hs hs' h => ?_) ht
  · rw [rho_half, mul_one]
    exact Or.inr (Or.inl rfl)
  · rw [rho_neg_five_sixths]
    norm_num
    exact Or.inr (Or.inr rfl)
  · have hr := rho_ge hs
    have hr' := rho_le hs'
    simp only [markedThree, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at h
    unfold rho at *
    rcases h with h | h | h <;> linarith
  · have hr := rho_ge hs
    have hr' := rho_le hs'
    simp only [markedThree, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at h
    unfold rho at *
    rcases h with h | h | h <;> linarith

/-- The end `t = 1` of the semicircular band of scale `3/2` lies over the marked point
`(0, 1)`. -/
theorem arcBand_three_halves_fst (ζ : ℝ × ℝ → ℝ) :
    (arcBand (3 / 2) ζ (1, -(5 / 6))).1 = pt 0 1 := by
  rw [arcBand_one_fst, rho_neg_five_sixths]
  norm_num

/-- No point of the semicircular band of scale `1` lies over the marked point `(0, -3/2)`. -/
theorem arcBand_one_fst_ne (ζ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (arcBand 1 ζ p).1 ≠ pt 0 (-(3 / 2)) := by
  intro h
  rw [arcBand_fst, pt_eq_iff, max_eq_left (arcX_nonneg_of_mem one_pos hp), max_self] at h
  obtain ⟨h1, h2⟩ := h
  have hr := rho_ge (bandRect_snd hp).1
  have hr' := rho_le (bandRect_snd hp).2
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  simp only [arcX, arcY] at h1 h2
  have e : (rho p.2) ^ 2 = 9 / 4 := by
    have : (1 * Real.sin (Real.pi * p.1) * rho p.2) ^ 2 +
        (-(1 * Real.cos (Real.pi * p.1)) * rho p.2) ^ 2 = 9 / 4 := by rw [h1, h2]; norm_num
    nlinarith [this, hsc]
  nlinarith [e, hr, hr']

/-- No point of the semicircular band of scale `3/2` lies over the marked point
`(0, -3/4)`. -/
theorem arcBand_three_halves_fst_ne (ζ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (arcBand (3 / 2) ζ p).1 ≠ pt 0 (-(3 / 4)) := by
  intro h
  rw [arcBand_fst, pt_eq_iff, max_eq_left (arcX_nonneg_of_mem (by norm_num) hp), max_self] at h
  obtain ⟨h1, h2⟩ := h
  have hr := rho_ge (bandRect_snd hp).1
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  simp only [arcX, arcY] at h1 h2
  have e : (3 / 2 * rho p.2) ^ 2 = 9 / 16 := by
    have : (3 / 2 * Real.sin (Real.pi * p.1) * rho p.2) ^ 2 +
        (-(3 / 2 * Real.cos (Real.pi * p.1)) * rho p.2) ^ 2 = 9 / 16 := by
      rw [h1, h2]; norm_num
    nlinarith [this, hsc]
  nlinarith [e, hr]

end TwoArcs

/-! ### The order of the heights of two bands over a marked point cannot be exchanged -/

section Swap

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
  {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}

/-- In a system of bands which sweeps out the semicircular bands of scales `1` and `3/2` at
constant heights, each rectangle has constant height. -/
private theorem snd_eq_of_two {h k : ℝ} (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (e : bandSystemSet c a =
      (arcBand 1 fun _ => h) '' bandRect ∪ (arcBand (3 / 2) fun _ => k) '' bandRect)
    (j : Fin m) {p q : ℝ × ℝ} (hp : p ∈ bandRect) (hq : q ∈ bandRect) :
    (a j p).2 = (a j q).2 := by
  refine snd_eq_of_forall_eq_or_eq (h := h) (k := k) (hsys.2.1 j).continuousOn
    (fun r hr => ?_) hp hq
  have hmem := arc_mem_bandSystemSet c a j hr
  rw [e] at hmem
  rcases hmem with ⟨r', -, hr'⟩ | ⟨r', -, hr'⟩
  · exact Or.inl (by rw [← hr']; rfl)
  · exact Or.inr (by rw [← hr']; rfl)

/-- A rectangle with a point over `(0, -3/4)` has the height of the band of scale `1`. -/
private theorem snd_eq_of_over_fst {h k : ℝ} (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (e : bandSystemSet c a =
      (arcBand 1 fun _ => h) '' bandRect ∪ (arcBand (3 / 2) fun _ => k) '' bandRect)
    (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ bandRect) (hb : (a j p).1 = pt 0 (-(3 / 4)))
    {q : ℝ × ℝ} (hq : q ∈ bandRect) : (a j q).2 = h := by
  have hmem := arc_mem_bandSystemSet c a j hp
  rw [e] at hmem
  rcases hmem with ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩
  · rw [snd_eq_of_two hsys e j hq hp, ← hr']
    rfl
  · exact absurd (by rw [hr']; exact hb) (arcBand_three_halves_fst_ne _ hr)

/-- A rectangle with a point over `(0, -3/2)` has the height of the band of scale `3/2`. -/
private theorem snd_eq_of_over_snd {h k : ℝ} (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (e : bandSystemSet c a =
      (arcBand 1 fun _ => h) '' bandRect ∪ (arcBand (3 / 2) fun _ => k) '' bandRect)
    (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ bandRect) (hb : (a j p).1 = pt 0 (-(3 / 2)))
    {q : ℝ × ℝ} (hq : q ∈ bandRect) : (a j q).2 = k := by
  have hmem := arc_mem_bandSystemSet c a j hp
  rw [e] at hmem
  rcases hmem with ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩
  · exact absurd (by rw [hr']; exact hb) (arcBand_one_fst_ne _ hr)
  · rw [snd_eq_of_two hsys e j hq hp, ← hr']
    rfl

/-- For `t` equal to `0` or `1`, the number `1 - t` is `0` or `1`. -/
private theorem one_sub_mem {t : ℝ} (ht : t = 0 ∨ t = 1) : 1 - t ∈ ({0, 1} : Set ℝ) := by
  rcases ht with rfl | rfl <;> norm_num

/-- For `t` equal to `0` or `1`, the number `1 - t` differs from `t`. -/
private theorem one_sub_ne {t : ℝ} (ht : t = 0 ∨ t = 1) : 1 - t ≠ t := by
  rcases ht with rfl | rfl <;> norm_num

/-- In a system of bands which sweeps out the semicircular bands of scales `1` and `3/2` at
different heights, some rectangle has an end over `(0, 1)` at the height of the band of scale
`1`, and its other end over `(0, -3/4)`. -/
private theorem exists_end_fst {h k : ℝ} (hhk : h ≠ k)
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a j p).1 ∈ markedThree)
    (e : bandSystemSet c a =
      (arcBand 1 fun _ => h) '' bandRect ∪ (arcBand (3 / 2) fun _ => k) '' bandRect) :
    ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), (∃ p ∈ bandRect, p.1 = t ∧ (a j p).1 = pt 0 1) ∧
      (∀ q ∈ bandRect, (a j q).2 = h) ∧
      ∃ p₂ ∈ bandRect, p₂.1 = 1 - t ∧ (a j p₂).1 = pt 0 (-(3 / 4)) := by
  have hmem : arcBand 1 (fun _ => h) (1, 1 / 2) ∈ bandSystemSet c a := by
    rw [e]
    exact Or.inl ⟨_, mk_half_mem_bandRect ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hbd : arcBand 1 (fun _ => h) (1, 1 / 2) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
    rw [arcBand, band_mem_boundary_iff, arcX]
    simp
  obtain ⟨j, p, hp, hpe, hpq⟩ := exists_end_of_mem_boundary hsys hmem hbd
  have hh : ∀ q ∈ bandRect, (a j q).2 = h := fun q hq => by
    rw [snd_eq_of_two hsys e j hq hp, hpq]
    rfl
  obtain ⟨p₂, ⟨hp₂, hp₂t, hp₂B⟩, -⟩ := hend j (1 - p.1) (one_sub_mem hpe)
  refine ⟨j, p.1, hpe, ⟨p, hp, rfl, by rw [hpq]; exact arcBand_one_fst_half _⟩, hh, p₂, hp₂,
    hp₂t, ?_⟩
  have hmem₂ := arc_mem_bandSystemSet c a j hp₂
  rw [e] at hmem₂
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ bandRect, arcBand 1 (fun _ => h) r = a j p₂ := by
    rcases hmem₂ with ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩
    · exact ⟨r, hr, hr'⟩
    · exact absurd ((hh p₂ hp₂).symm.trans (by rw [← hr']; rfl)) hhk
  have hp₂B' : (a j p₂).1 = pt 0 (-(3 / 4)) ∨ (a j p₂).1 = pt 0 (-(3 / 2)) ∨
      (a j p₂).1 = pt 0 1 := hp₂B
  rcases hp₂B' with hB | hB | hB
  · exact hB
  · exact absurd (by rw [hr']; exact hB) (arcBand_one_fst_ne _ hr)
  · have heq : a j p₂ = a j p :=
      Prod.ext (hB.trans (by rw [hpq]; exact (arcBand_one_fst_half _).symm))
        ((hh p₂ hp₂).trans (hh p hp).symm)
    obtain ⟨-, rfl⟩ := hsys.2.2.2.1 j j p₂ hp₂ p hp heq
    exact absurd hp₂t.symm (one_sub_ne hpe)

/-- In a system of bands which sweeps out the semicircular bands of scales `1` and `3/2` at
different heights, some rectangle has an end over `(0, 1)` at the height of the band of scale
`3/2`, and its other end over `(0, -3/2)`. -/
private theorem exists_end_snd {h k : ℝ} (hhk : h ≠ k)
    (hsys : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a j p).1 ∈ markedThree)
    (e : bandSystemSet c a =
      (arcBand 1 fun _ => h) '' bandRect ∪ (arcBand (3 / 2) fun _ => k) '' bandRect) :
    ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), (∃ p ∈ bandRect, p.1 = t ∧ (a j p).1 = pt 0 1) ∧
      (∀ q ∈ bandRect, (a j q).2 = k) ∧
      ∃ p₂ ∈ bandRect, p₂.1 = 1 - t ∧ (a j p₂).1 = pt 0 (-(3 / 2)) := by
  have hmemR : ((1 : ℝ), (-(5 / 6) : ℝ)) ∈ bandRect :=
    ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩
  have hmem : arcBand (3 / 2) (fun _ => k) (1, -(5 / 6)) ∈ bandSystemSet c a := by
    rw [e]
    exact Or.inr ⟨_, hmemR, rfl⟩
  have hbd : arcBand (3 / 2) (fun _ => k) (1, -(5 / 6)) ∈
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
    rw [arcBand, band_mem_boundary_iff, arcX]
    simp
  obtain ⟨j, p, hp, hpe, hpq⟩ := exists_end_of_mem_boundary hsys hmem hbd
  have hh : ∀ q ∈ bandRect, (a j q).2 = k := fun q hq => by
    rw [snd_eq_of_two hsys e j hq hp, hpq]
    rfl
  obtain ⟨p₂, ⟨hp₂, hp₂t, hp₂B⟩, -⟩ := hend j (1 - p.1) (one_sub_mem hpe)
  refine ⟨j, p.1, hpe, ⟨p, hp, rfl, by rw [hpq]; exact arcBand_three_halves_fst _⟩, hh, p₂,
    hp₂, hp₂t, ?_⟩
  have hmem₂ := arc_mem_bandSystemSet c a j hp₂
  rw [e] at hmem₂
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ bandRect, arcBand (3 / 2) (fun _ => k) r = a j p₂ := by
    rcases hmem₂ with ⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩
    · exact absurd ((by rw [← hr']; rfl : h = (a j p₂).2).trans (hh p₂ hp₂)) hhk
    · exact ⟨r, hr, hr'⟩
  have hp₂B' : (a j p₂).1 = pt 0 (-(3 / 4)) ∨ (a j p₂).1 = pt 0 (-(3 / 2)) ∨
      (a j p₂).1 = pt 0 1 := hp₂B
  rcases hp₂B' with hB | hB | hB
  · exact absurd (by rw [hr']; exact hB) (arcBand_three_halves_fst_ne _ hr)
  · exact hB
  · have heq : a j p₂ = a j p :=
      Prod.ext (hB.trans (by rw [hpq]; exact (arcBand_three_halves_fst _).symm))
        ((hh p₂ hp₂).trans (hh p hp).symm)
    obtain ⟨-, rfl⟩ := hsys.2.2.2.1 j j p₂ hp₂ p hp heq
    exact absurd hp₂t.symm (one_sub_ne hpe)

/-- The semicircular bands of scales `1` and `3/2` both end over the marked point `(0, 1)`.
No deformation through systems of bands with horizontal ends, each end having exactly one
point over the three marked points, leads from the two bands with the first below the second
to the two bands with the first above the second. -/
theorem false_of_deformation_swap {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsm : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c u) (a u))
    (hhor : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 →
      p.1 = 0 ∨ p.1 = 1 → (a u j p).2 = (a u j q).2)
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a u j p).1 ∈ markedThree)
    {h₀ k₀ h₁ k₁ : ℝ} (hlt₀ : h₀ < k₀) (hlt₁ : k₁ < h₁)
    (e₀ : bandSystemSet (c 0) (a 0) =
      (arcBand 1 fun _ => h₀) '' bandRect ∪ (arcBand (3 / 2) fun _ => k₀) '' bandRect)
    (e₁ : bandSystemSet (c 1) (a 1) =
      (arcBand 1 fun _ => h₁) '' bandRect ∪ (arcBand (3 / 2) fun _ => k₁) '' bandRect) :
    False := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htI : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have := t2Space_euclideanHalfSpace 2
  have hcontF : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => (a x.1 j x.2).1) (univ ×ˢ bandRect) :=
    fun j => continuous_fst.comp_continuousOn (hsm.2 j).continuousOn
  obtain ⟨j, t, ht, hb, hh, p₂, hp₂, hp₂t, hp₂b⟩ :=
    exists_end_fst hlt₀.ne (hsys 0 h01) (hend 0 h01) e₀
  obtain ⟨j', t', ht', hb', hh', p₂', hp₂', hp₂t', hp₂b'⟩ :=
    exists_end_snd hlt₀.ne (hsys 0 h01) (hend 0 h01) e₀
  have hne : j ≠ j' ∨ t ≠ t' := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨rfl, -⟩ := hcon
    exact hlt₀.ne ((hh _ hp₂).symm.trans (hh' _ hp₂))
  have hlt := end_height_lt_of_deformation finite_markedThree hsm hsys hhor hend
    (b := pt 0 1) (Or.inr (Or.inr rfl)) ht ht' hne hb hb'
    (by rw [hh _ (mk_half_mem_bandRect (htI ht)), hh' _ (mk_half_mem_bandRect (htI ht'))]
        exact hlt₀)
  -- the other ends stay over their marked points
  obtain ⟨q, hq, -, hqb⟩ := exists_end_over_of_deformation finite_markedThree (hcontF j)
    (fun v hv => hend v hv j (1 - t) (one_sub_mem ht)) (b := pt 0 (-(3 / 4))) (Or.inl rfl) h01
    ⟨p₂, hp₂, hp₂t, hp₂b⟩ h11
  obtain ⟨q', hq', -, hqb'⟩ := exists_end_over_of_deformation finite_markedThree (hcontF j')
    (fun v hv => hend v hv j' (1 - t') (one_sub_mem ht')) (b := pt 0 (-(3 / 2)))
    (Or.inr (Or.inl rfl)) h01 ⟨p₂', hp₂', hp₂t', hp₂b'⟩ h11
  rw [snd_eq_of_over_fst (hsys 1 h11) e₁ j hq hqb (mk_half_mem_bandRect (htI ht)),
    snd_eq_of_over_snd (hsys 1 h11) e₁ j' hq' hqb' (mk_half_mem_bandRect (htI ht'))] at hlt
  exact lt_asymm hlt hlt₁

end Swap

/-! ### The order in which two bands arrive at a marked point -/

section Order

section General

variable {F : Type*} [TopologicalSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H F]

/-- A connected subset of a system of bands lies in every rectangle that it meets. -/
theorem subset_arc_of_isPreconnected [T2Space F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {S : Set (F × ℝ)}
    (hS : IsPreconnected S) (hsub : S ⊆ bandSystemSet c a) {j : Fin m} {x : F × ℝ} (hx : x ∈ S)
    (hxj : x ∈ a j '' bandRect) : S ⊆ a j '' bandRect := by
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  let C : Fin n ⊕ Fin m → Set (F × ℝ) := Sum.elim (Skein.band c) fun j => a j '' bandRect
  have hcl : ∀ i, IsClosed (C i) := by
    rintro (i | j)
    · exact (h.1.isCompact_band i).isClosed
    · exact (hrect.image_of_continuousOn (h.2.1 j).continuousOn).isClosed
  have hd : Pairwise (Function.onFun Disjoint C) := by
    rintro (i | j) (i' | j') hne
    · exact h.1.pairwise_disjoint_band fun e => hne (by rw [e])
    · refine (h.2.2.2.2.2.mono ?_ ?_)
      · rw [bandSet_eq_iUnion]
        exact subset_iUnion (Skein.band c) i
      · exact subset_iUnion (fun j => a j '' bandRect) j'
    · refine (h.2.2.2.2.2.mono ?_ ?_).symm
      · rw [bandSet_eq_iUnion]
        exact subset_iUnion (Skein.band c) i'
      · exact subset_iUnion (fun j => a j '' bandRect) j
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
      exact hne (by rw [(h.2.2.2.1 j' j p' hp' p hp e).1])
  have hcover : S ⊆ ⋃ i, C i := by
    intro y hy
    rcases hsub hy with hy' | hy'
    · rw [bandSet_eq_iUnion] at hy'
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨Sum.inr j, hj⟩
  exact FinitePieces.subset_of_inter_nonempty hcl hd hS hcover (i := Sum.inr j) ⟨x, hx, hxj⟩

/-- A connected set all of whose points have height `h` or `k` has constant height. -/
theorem snd_eq_of_isPreconnected {S : Set (F × ℝ)} (hS : IsPreconnected S) {h k : ℝ}
    (hsub : ∀ p ∈ S, p.2 = h ∨ p.2 = k) {p q : F × ℝ} (hp : p ∈ S) (hq : q ∈ S) :
    p.2 = q.2 := by
  by_contra hne
  have hconn : IsPreconnected (Prod.snd '' S) := hS.image _ continuous_snd.continuousOn
  have hmid : (p.2 + q.2) / 2 ∈ Prod.snd '' S := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hconn.Icc_subset ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ ⟨by linarith, by linarith⟩
    · exact hconn.Icc_subset ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hre⟩ := hmid
  rcases hsub p hp with h1 | h1 <;> rcases hsub q hq with h2 | h2 <;>
    rcases hsub r hr with h3 | h3 <;> rw [h1, h2] at hne hre <;> rw [h3] at hre <;>
    first | exact hne rfl | exact hne (by linarith)

end General

/-- In the subset `L` of the thickened half-plane, the piece which joins the marked point
`(0, -3/4)` to the marked point `(0, 1)` arrives there below the piece which joins the marked
point `(0, -3/2)` to `(0, 1)`: there are heights `z₁ < z₂` such that a connected subset of `L`
contains `((0, 1), z₁)` and a point over `(0, -3/4)`, and a connected subset of `L` contains
`((0, 1), z₂)` and a point over `(0, -3/2)`. -/
def ArrivesBelow (L : Set (EuclideanHalfSpace 2 × ℝ)) : Prop :=
  ∃ z₁ z₂ : ℝ, z₁ < z₂ ∧
    (∃ S ⊆ L, IsPreconnected S ∧ (pt 0 1, z₁) ∈ S ∧ ∃ q ∈ S, q.1 = pt 0 (-(3 / 4))) ∧
    ∃ S ⊆ L, IsPreconnected S ∧ (pt 0 1, z₂) ∈ S ∧ ∃ q ∈ S, q.1 = pt 0 (-(3 / 2))

/-- The semicircular band of a positive scale at a constant height is a preconnected set. -/
theorem isPreconnected_arcBand {lam : ℝ} (hlam : 0 < lam) (h : ℝ) :
    IsPreconnected ((arcBand lam fun _ => h) '' bandRect) :=
  convex_bandRect.isPreconnected.image _ (contMDiffOn_arcBand hlam contDiffOn_const).continuousOn

/-- For the semicircular bands of scales `1` and `3/2` at constant heights `h` and `k`, the
first arrives at `(0, 1)` below the second exactly when `h < k`. -/
theorem arrivesBelow_two_arcs_iff {h k : ℝ} :
    ArrivesBelow ((arcBand 1 fun _ => h) '' bandRect ∪ (arcBand (3 / 2) fun _ => k) '' bandRect) ↔
      h < k := by
  have hheights : ∀ q ∈ (arcBand 1 fun _ => h) '' bandRect ∪
      (arcBand (3 / 2) fun _ => k) '' bandRect, q.2 = h ∨ q.2 = k := by
    rintro _ (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  constructor
  · rintro ⟨z₁, z₂, hlt, ⟨S, hS, hSc, hz₁, q, hq, hqb⟩, S', hS', hSc', hz₂, q', hq', hqb'⟩
    have e1 : z₁ = h := by
      have := snd_eq_of_isPreconnected hSc (fun r hr => hheights r (hS hr)) hz₁ hq
      rw [show z₁ = q.2 from this]
      rcases hS hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rfl
      · exact absurd hqb (arcBand_three_halves_fst_ne _ hp)
    have e2 : z₂ = k := by
      have := snd_eq_of_isPreconnected hSc' (fun r hr => hheights r (hS' hr)) hz₂ hq'
      rw [show z₂ = q'.2 from this]
      rcases hS' hq' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact absurd hqb' (arcBand_one_fst_ne _ hp)
      · rfl
    rw [← e1, ← e2]
    exact hlt
  · intro hlt
    refine ⟨h, k, hlt, ⟨_, subset_union_left, isPreconnected_arcBand one_pos h, ?_, ?_⟩,
      _, subset_union_right, isPreconnected_arcBand (by norm_num) k, ?_, ?_⟩
    · exact ⟨(1, 1 / 2), mk_half_mem_bandRect ⟨zero_le_one, le_rfl⟩,
        Prod.ext (arcBand_one_fst_half _) rfl⟩
    · refine ⟨_, ⟨(0, -(1 / 2)), ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩, rfl⟩, ?_⟩
      rw [arcBand_zero_fst, rho_neg_half, one_mul]
    · exact ⟨(1, -(5 / 6)), ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩,
        Prod.ext (arcBand_three_halves_fst _) rfl⟩
    · refine ⟨_, ⟨(0, 1 / 2), mk_half_mem_bandRect ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
      rw [arcBand_zero_fst, rho_half, mul_one]

/-- A point of the thickened half-plane over the boundary line is a boundary point. -/
theorem mem_boundary_of_fst_eq {q : EuclideanHalfSpace 2 × ℝ} {y : ℝ} (hq : q.1 = pt 0 y) :
    q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨by rw [hq]; exact pt_mem_boundary_iff.2 le_rfl, mem_univ _⟩

/-- The order in which the two pieces arrive at the marked point `(0, 1)` does not change
along a deformation through systems of bands with horizontal ends, each end having exactly one
point over the three marked points. -/
theorem arrivesBelow_of_deformation {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsm : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c u) (a u))
    (hhor : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 →
      p.1 = 0 ∨ p.1 = 1 → (a u j p).2 = (a u j q).2)
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a u j p).1 ∈ markedThree)
    (h : ArrivesBelow (bandSystemSet (c 0) (a 0))) :
    ArrivesBelow (bandSystemSet (c 1) (a 1)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htI : ∀ {t : ℝ}, t = 0 ∨ t = 1 → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have := t2Space_euclideanHalfSpace 2
  have hcontF : ∀ j, ContinuousOn (fun x : ℝ × ℝ × ℝ => (a x.1 j x.2).1) (univ ×ˢ bandRect) :=
    fun j => continuous_fst.comp_continuousOn (hsm.2 j).continuousOn
  have hb1 : pt 0 1 ∈ markedThree := Or.inr (Or.inr rfl)
  -- the end of a rectangle at time `0` under a piece of the set, and its other end
  have key : ∀ (z y : ℝ), pt 0 y ∈ markedThree → y ≠ 1 →
      (∃ S ⊆ bandSystemSet (c 0) (a 0), IsPreconnected S ∧ (pt 0 1, z) ∈ S ∧
        ∃ q ∈ S, q.1 = pt 0 y) →
      ∃ j, ∃ t, (t = 0 ∨ t = 1) ∧ (∃ p ∈ bandRect, p.1 = t ∧ a 0 j p = (pt 0 1, z)) ∧
        ∃ p₂ ∈ bandRect, p₂.1 = 1 - t ∧ (a 0 j p₂).1 = pt 0 y := by
    rintro z y hy hy1 ⟨S, hS, hSc, hz, q, hq, hqb⟩
    obtain ⟨j, p, hp, hpe, hpq⟩ := exists_end_of_mem_boundary (hsys 0 h01) (hS hz)
      (mem_boundary_of_fst_eq (y := 1) rfl)
    have hSj := subset_arc_of_isPreconnected (hsys 0 h01) hSc hS hz ⟨p, hp, hpq⟩
    obtain ⟨p₂, hp₂, rfl⟩ := hSj hq
    have hp₂e : p₂.1 = 0 ∨ p₂.1 = 1 :=
      ((hsys 0 h01).2.2.2.2.1 j p₂ hp₂).1 (mem_boundary_of_fst_eq hqb)
    refine ⟨j, p.1, hpe, ⟨p, hp, rfl, hpq⟩, p₂, hp₂, ?_, hqb⟩
    have hne : p₂.1 ≠ p.1 := by
      intro e
      have hu := (hend 0 h01 j p.1 hpe).unique ⟨hp, rfl, by rw [hpq]; exact hb1⟩
        ⟨hp₂, e, by rw [hqb]; exact hy⟩
      rw [← hu, hpq] at hqb
      exact hy1 (pt_zero_eq_iff.1 hqb).symm
    rcases hpe with e | e <;> rcases hp₂e with e' | e'
    · exact absurd (e'.trans e.symm) hne
    · rw [e', e]
      norm_num
    · rw [e', e]
      norm_num
    · exact absurd (e'.trans e.symm) hne
  obtain ⟨z₁, z₂, hlt, hS₁, hS₂⟩ := h
  obtain ⟨j, t, ht, ⟨p, hp, hpt, hpq⟩, p₂, hp₂, hp₂t, hp₂b⟩ :=
    key z₁ (-(3 / 4)) (Or.inl rfl) (by norm_num) hS₁
  obtain ⟨j', t', ht', ⟨p', hp', hpt', hpq'⟩, p₂', hp₂', hp₂t', hp₂b'⟩ :=
    key z₂ (-(3 / 2)) (Or.inr (Or.inl rfl)) (by norm_num) hS₂
  have hbase : (a 0 j (t, 1 / 2)).2 = z₁ := by
    rw [← hhor 0 h01 j p hp (t, 1 / 2) (mk_half_mem_bandRect (htI ht)) hpt (by rw [hpt]; exact ht),
      hpq]
  have hbase' : (a 0 j' (t', 1 / 2)).2 = z₂ := by
    rw [← hhor 0 h01 j' p' hp' (t', 1 / 2) (mk_half_mem_bandRect (htI ht')) hpt'
      (by rw [hpt']; exact ht'), hpq']
  have hne : j ≠ j' ∨ t ≠ t' := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨rfl, rfl⟩ := hcon
    exact hlt.ne (hbase.symm.trans hbase')
  have hlt1 := end_height_lt_of_deformation finite_markedThree hsm hsys hhor hend hb1 ht ht' hne
    ⟨p, hp, hpt, by rw [hpq]⟩ ⟨p', hp', hpt', by rw [hpq']⟩ (by rw [hbase, hbase']; exact hlt)
  -- the witnesses at time `1`
  have wit : ∀ (j : Fin m) (t y : ℝ), (t = 0 ∨ t = 1) → pt 0 y ∈ markedThree →
      (∃ p ∈ bandRect, p.1 = t ∧ (a 0 j p).1 = pt 0 1) →
      (∃ p₂ ∈ bandRect, p₂.1 = 1 - t ∧ (a 0 j p₂).1 = pt 0 y) →
      ∃ S ⊆ bandSystemSet (c 1) (a 1), IsPreconnected S ∧
        (pt 0 1, (a 1 j (t, 1 / 2)).2) ∈ S ∧ ∃ q ∈ S, q.1 = pt 0 y := by
    intro j t y ht hy h1 h2
    obtain ⟨q, hq, hqt, hqb⟩ := exists_end_over_of_deformation finite_markedThree (hcontF j)
      (fun v hv => hend v hv j t ht) hb1 h01 h1 h11
    obtain ⟨q₂, hq₂, -, hq₂b⟩ := exists_end_over_of_deformation finite_markedThree (hcontF j)
      (fun v hv => hend v hv j (1 - t) (one_sub_mem ht)) hy h01 h2 h11
    refine ⟨a 1 j '' bandRect, ?_, convex_bandRect.isPreconnected.image _
      ((hsys 1 h11).2.1 j).continuousOn, ⟨q, hq, Prod.ext hqb ?_⟩, _, ⟨q₂, hq₂, rfl⟩, hq₂b⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact arc_mem_bandSystemSet _ _ j hr
    · exact hhor 1 h11 j q hq (t, 1 / 2) (mk_half_mem_bandRect (htI ht)) hqt
        (by rw [hqt]; exact ht)
  exact ⟨_, _, hlt1, wit j t _ ht (Or.inl rfl) ⟨p, hp, hpt, by rw [hpq]⟩ ⟨p₂, hp₂, hp₂t, hp₂b⟩,
    wit j' t' _ ht' (Or.inr (Or.inl rfl)) ⟨p', hp', hpt', by rw [hpq']⟩
      ⟨p₂', hp₂', hp₂t', hp₂b'⟩⟩

/-- The order in which the two pieces arrive at the marked point `(0, 1)` is the same at both
ends of a deformation through systems of bands with horizontal ends, each end having exactly
one point over the three marked points. -/
theorem arrivesBelow_iff_of_deformation {n m : ℕ}
    {c : ℝ → Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hsm : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hsys : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c u) (a u))
    (hhor : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 →
      p.1 = 0 ∨ p.1 = 1 → (a u j p).2 = (a u j q).2)
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (a u j p).1 ∈ markedThree) :
    ArrivesBelow (bandSystemSet (c 0) (a 0)) ↔ ArrivesBelow (bandSystemSet (c 1) (a 1)) := by
  refine ⟨arrivesBelow_of_deformation hsm hsys hhor hend, fun h => ?_⟩
  have hrev : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h' := arrivesBelow_of_deformation (c := fun u => c (1 - u)) (a := fun u => a (1 - u))
    (isSmoothBandDeformation_reverse hsm) (fun u hu => hsys _ (hrev u hu))
    (fun u hu => hhor _ (hrev u hu)) (fun u hu => hend _ (hrev u hu))
    (by simpa only [sub_zero] using h)
  simpa only [sub_self] using h'

end Order

/-! ### A band with a curl -/

section Curl

/-- The first coordinate of the band with a curl. -/
noncomputable def curlX (p : ℝ × ℝ) : ℝ :=
  7 / 4 * Real.sin (Real.pi * p.1) ^ 2 + Real.sin (3 * (Real.pi * p.1)) * rho p.2

/-- The second coordinate of the band with a curl. -/
noncomputable def curlY (p : ℝ × ℝ) : ℝ :=
  -Real.cos (3 * (Real.pi * p.1)) * rho p.2

/-- The band with a curl in the thickened closed half-plane.  The point of parameter `(t, s)`
lies over the point `(7/4 sin² (π t), 0) + rho s • (sin (3π t), -cos (3π t))` of the half-plane,
at height `t`.  It leaves the boundary line around the point `(0, -1)`, turns one and a half
times around a centre which moves into the half-plane and back, and arrives on the boundary
line around the point `(0, 1)`.  Over the half-plane it crosses itself, at different
heights. -/
noncomputable def curlBand : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band curlX curlY Prod.fst

/-- The point of the half-plane under a point of the band with a curl has the coordinates `curlX`
and `curlY`. -/
theorem curlBand_fst (p : ℝ × ℝ) : (curlBand p).1 = pt (curlX p) (curlY p) := rfl

/-- The derivative of `sin (3π t)` is `3π cos (3π t)`. -/
theorem hasDerivAt_sin_three_pi (t : ℝ) :
    HasDerivAt (fun t => Real.sin (3 * (Real.pi * t)))
      (3 * Real.pi * Real.cos (3 * (Real.pi * t))) t := by
  refine ((hasDerivAt_pi_mul t).const_mul 3).sin.congr_deriv ?_
  ring

/-- The derivative of `-cos (3π t)` is `3π sin (3π t)`. -/
theorem hasDerivAt_neg_cos_three_pi (t : ℝ) :
    HasDerivAt (fun t => -Real.cos (3 * (Real.pi * t)))
      (3 * Real.pi * Real.sin (3 * (Real.pi * t))) t := by
  refine ((hasDerivAt_pi_mul t).const_mul 3).cos.neg.congr_deriv ?_
  ring

/-- The derivative of `7/4 sin² (π t)` is `7/4 (2 sin (π t) (π cos (π t)))`. -/
theorem hasDerivAt_sin_pi_sq (t : ℝ) :
    HasDerivAt (fun t => 7 / 4 * Real.sin (Real.pi * t) ^ 2)
      (7 / 4 * (2 * Real.sin (Real.pi * t) * (Real.pi * Real.cos (Real.pi * t)))) t := by
  refine (((hasDerivAt_sin_pi' t).pow 2).const_mul (7 / 4)).congr_deriv ?_
  norm_num

/-- The derivative of the first coordinate of the band with a curl. -/
noncomputable def curlX' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (7 / 4 * (2 * Real.sin (Real.pi * p.1) * (Real.pi * Real.cos (Real.pi * p.1))) +
      3 * Real.pi * Real.cos (3 * (Real.pi * p.1)) * rho p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (Real.sin (3 * (Real.pi * p.1)) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of the second coordinate of the band with a curl. -/
noncomputable def curlY' (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (3 * Real.pi * Real.sin (3 * (Real.pi * p.1)) * rho p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-Real.cos (3 * (Real.pi * p.1)) * (1 / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The first coordinate of the band with a curl has the derivative `curlX'`. -/
theorem hasFDerivAt_curlX (p : ℝ × ℝ) : HasFDerivAt curlX (curlX' p) p :=
  hasFDerivAt_add_mul_fst_snd (hasDerivAt_sin_pi_sq p.1) (hasDerivAt_sin_three_pi p.1)
    (hasDerivAt_rho p.2)

/-- The second coordinate of the band with a curl has the derivative `curlY'`. -/
theorem hasFDerivAt_curlY (p : ℝ × ℝ) : HasFDerivAt curlY (curlY' p) p :=
  hasFDerivAt_mul_fst_snd (hasDerivAt_neg_cos_three_pi p.1) (hasDerivAt_rho p.2)

/-- The first coordinate of the band with a curl is smooth. -/
theorem contDiff_curlX {n : WithTop ℕ∞} : ContDiff ℝ n curlX := by
  unfold curlX rho
  fun_prop

/-- The second coordinate of the band with a curl is smooth. -/
theorem contDiff_curlY {n : WithTop ℕ∞} : ContDiff ℝ n curlY := by
  unfold curlY rho
  fun_prop

/-- The projection of the band with a curl to the half-plane is an immersion: its Jacobian
determinant is `-(π / 4) (7/2 sin (π t) cos (π t) cos (3π t) + 3 rho s)`, which does not
vanish. -/
theorem curl_deriv_injective {p : ℝ × ℝ} (hp : 5 / 8 ≤ rho p.2) (v : ℝ × ℝ)
    (h1 : curlX' p v = 0) (h2 : curlY' p v = 0) : v = 0 := by
  simp only [curlX', curlY', add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * p.1)
  have hSC := Real.sin_sq_add_cos_sq (3 * (Real.pi * p.1))
  set σ := Real.sin (Real.pi * p.1)
  set κ := Real.cos (Real.pi * p.1)
  set S := Real.sin (3 * (Real.pi * p.1))
  set C := Real.cos (3 * (Real.pi * p.1))
  have hC1 : C ≤ 1 := Real.cos_le_one _
  have hC2 : -1 ≤ C := Real.neg_one_le_cos _
  have hw1 : σ * κ ≤ 1 / 2 := by nlinarith [sq_nonneg (σ - κ)]
  have hw2 : -(1 / 2) ≤ σ * κ := by nlinarith [sq_nonneg (σ + κ)]
  have hpos : 0 < 7 / 2 * (σ * κ) * C + 3 * rho p.2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 hC1),
      mul_nonneg (sub_nonneg.2 hw2) (sub_nonneg.2 hC2)]
  have key : Real.pi * (7 / 2 * (σ * κ) * C + 3 * rho p.2) * v.1 = 0 := by
    linear_combination C * h1 + S * h2 - 3 * Real.pi * rho p.2 * v.1 * hSC
  have hv1 : v.1 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h Real.pi_ne_zero
      · exact absurd h hpos.ne'
    · exact h
  rw [hv1] at h1 h2
  have hv2 : v.2 = 0 := by
    linear_combination 4 * S * h1 - 4 * C * h2 - v.2 * hSC
  exact Prod.ext hv1 hv2

/-- The first coordinate of the band with a curl is `sin (π t)` times a positive factor. -/
theorem curlX_eq (p : ℝ × ℝ) :
    curlX p = Real.sin (Real.pi * p.1) *
      (7 / 4 * Real.sin (Real.pi * p.1) + rho p.2 * (3 - 4 * Real.sin (Real.pi * p.1) ^ 2)) := by
  rw [curlX, Real.sin_three_mul]
  ring

/-- On the rectangle the factor `7/4 sin (π t) + rho s (3 - 4 sin² (π t))` of the first coordinate
of the band with a curl is positive. -/
theorem curl_factor_pos {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 < 7 / 4 * Real.sin (Real.pi * p.1) + rho p.2 * (3 - 4 * Real.sin (Real.pi * p.1) ^ 2) := by
  have h0 := sin_pi_mul_nonneg (bandRect_fst hp)
  have h1 := Real.sin_le_one (Real.pi * p.1)
  have hr1 := rho_ge (bandRect_snd hp).1
  have hr2 := rho_le (bandRect_snd hp).2
  set σ := Real.sin (Real.pi * p.1)
  rcases le_total 0 (3 - 4 * σ ^ 2) with h | h
  · nlinarith [mul_nonneg h (sub_nonneg.2 hr1), mul_nonneg h0 (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hr2), mul_nonneg h0 (sub_nonneg.2 h1)]

/-- The first coordinate of the band with a curl is nonnegative on the rectangle. -/
theorem curlX_nonneg {p : ℝ × ℝ} (hp : p ∈ bandRect) : 0 ≤ curlX p := by
  rw [curlX_eq]
  exact mul_nonneg (sin_pi_mul_nonneg (bandRect_fst hp)) (curl_factor_pos hp).le

/-- On the rectangle the first coordinate of the band with a curl vanishes exactly at the two ends
`t = 0` and `t = 1`. -/
theorem curlX_eq_zero_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    curlX p = 0 ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [curlX_eq, mul_eq_zero, sin_pi_mul_eq_zero_iff (bandRect_fst hp)]
  have := (curl_factor_pos hp).ne'
  tauto

/-- Two points of the rectangle with the same first parameter and the same image under the
projection of the band with a curl are equal. -/
theorem curl_injective {p q : ℝ × ℝ} (h1 : curlX p = curlX q) (h2 : curlY p = curlY q)
    (h3 : p.1 = q.1) : p = q := by
  have hSC := Real.sin_sq_add_cos_sq (3 * (Real.pi * p.1))
  simp only [curlX, curlY, ← h3] at h1 h2
  have hr : rho p.2 = rho q.2 := by
    linear_combination Real.sin (3 * (Real.pi * p.1)) * h1 -
      Real.cos (3 * (Real.pi * p.1)) * h2 - (rho p.2 - rho q.2) * hSC
  refine Prod.ext h3 ?_
  unfold rho at hr
  linarith

/-- The end `t = 0` of the band with a curl lies over the points `(0, -rho s)` of the boundary
line. -/
theorem curlBand_zero_fst (s : ℝ) : (curlBand (0, s)).1 = pt 0 (-rho s) := by
  rw [curlBand_fst, curlX, curlY]
  simp

/-- The end `t = 1` of the band with a curl lies over the points `(0, rho s)` of the boundary
line. -/
theorem curlBand_one_fst (s : ℝ) : (curlBand (1, s)).1 = pt 0 (rho s) := by
  rw [curlBand_fst, curlX, curlY]
  simp only [mul_one, Real.sin_pi]
  rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.cos_add_two_pi,
    Real.sin_pi, Real.cos_pi]
  simp

/-- At its two ends the band with a curl lies over the same points as the semicircular band of
scale `1`. -/
theorem curlBand_fst_of_end (ζ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 = 0 ∨ p.1 = 1) :
    (curlBand p).1 = (arcBand 1 ζ p).1 := by
  obtain ⟨t, s⟩ := p
  rcases hp with h | h
  · obtain rfl : t = 0 := h
    rw [curlBand_zero_fst, arcBand_zero_fst, one_mul]
  · obtain rfl : t = 1 := h
    rw [curlBand_one_fst, arcBand_one_fst, one_mul]

/-- Each end of the band with a curl has exactly one point over the marked points `(0, -1)` and
`(0, 1)`. -/
theorem existsUnique_curlBand_end_markedPair {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (curlBand p).1 ∈ markedPair := by
  refine (existsUnique_congr fun p => ?_).1
    (existsUnique_arcBand_end_markedPair (fun _ => 0) ht)
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [curlBand_fst_of_end (fun _ => 0) (p := p) (by rw [h]; exact ht)]

/-- The band with a curl is smooth on the rectangle. -/
theorem contMDiffOn_curlBand :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ curlBand bandRect :=
  contMDiffOn_band contDiff_curlX.contDiffOn contDiff_curlY.contDiffOn contDiff_fst.contDiffOn
    fun _ hq => curlX_nonneg hq

/-- The projection of the band with a curl to the half-plane is an immersion. -/
theorem injective_mfderivWithin_fst_curlBand {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (curlBand q).1) bandRect p) :=
  injective_mfderivWithin_pt hp (uniqueMDiffOn_bandRect p hp)
    (hasFDerivAt_curlX p).hasFDerivWithinAt (hasFDerivAt_curlY p).hasFDerivWithinAt
    (fun _ hq => curlX_nonneg hq)
    (fun v h1 h2 => curl_deriv_injective (rho_ge (bandRect_snd hp).1) v h1 h2)

/-- The band with a curl is an embedded rectangle meeting the boundary in its two ends. -/
theorem isBandSystem_curlBand :
    IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => curlBand) := by
  refine isBandSystem_single contMDiffOn_curlBand (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun p hp => ?_)
  · exact injective_mfderivWithin_band hp (uniqueMDiffOn_bandRect p hp)
      (hasFDerivAt_curlX p).hasFDerivWithinAt (hasFDerivAt_curlY p).hasFDerivWithinAt
      (hasFDerivAt_fst (p := p)).hasFDerivWithinAt
      (fun _ hq => curlX_nonneg hq)
      (fun v h1 h2 _ => curl_deriv_injective (rho_ge (bandRect_snd hp).1) v h1 h2)
  · obtain ⟨h1, h2, h3⟩ := (band_eq_iff (curlX_nonneg hp) (curlX_nonneg hq)).1 h
    exact curl_injective h1 h2 h3
  · rw [curlBand, band_mem_boundary_iff, ← curlX_eq_zero_iff hp]
    exact ⟨fun h => le_antisymm h (curlX_nonneg hp), fun h => h.le⟩

/-- The band with a curl is untwisted: its own projection to the half-plane is an immersion, so
the constant deformation does it. -/
theorem exists_flat_deformation_curlBand :
    ∃ G : ℝ → Fin 1 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ,
      IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun _ => (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)) G ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (G u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → G u 0 p = curlBand p) ∧
      (∀ p ∈ bandRect, G 0 0 p = curlBand p) ∧
      ∀ p ∈ bandRect, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (G 1 0 q).1) bandRect p) :=
  ⟨fun _ _ => curlBand,
    isSmoothBandDeformation_const (fun i => i.elim0) (fun _ => contMDiffOn_curlBand),
    fun _ _ => isBandSystem_curlBand, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ hp => injective_mfderivWithin_fst_curlBand hp⟩

/-- The band with a curl crosses itself over the half-plane: its points of parameters
`(1/6, s)` and `(5/6, s)` lie over the same point `(7/16 + rho s, 0)`. -/
theorem curlBand_fst_one_sixth (s : ℝ) :
    (curlBand (1 / 6, s)).1 = (curlBand (5 / 6, s)).1 := by
  have e1 : Real.pi * (1 / 6) = Real.pi / 6 := by ring
  have e2 : 3 * (Real.pi * (1 / 6)) = Real.pi / 2 := by ring
  have e3 : Real.pi * (5 / 6) = Real.pi - Real.pi / 6 := by ring
  have e4 : 3 * (Real.pi * (5 / 6)) = Real.pi / 2 + 2 * Real.pi := by ring
  rw [curlBand_fst, curlBand_fst, curlX, curlX, curlY, curlY]
  simp only [e2, e4, Real.sin_add_two_pi, Real.cos_add_two_pi]
  simp only [e1, e3, Real.sin_pi_sub]

end Curl

end Skein.HalfPlaneBand
