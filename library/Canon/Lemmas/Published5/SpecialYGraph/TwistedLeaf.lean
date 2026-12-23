/-
The cores of the leaves of the Y-clasper with twisted leaves.
-/
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.Clasper.TwistedY
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedBoxY
import Canon.Lemmas.Published5.SpecialYGraph.Ribbon
import Canon.Lemmas.Published5.SpecialYGraph.StarMap
import Canon.Lemmas.Skein.SmoothTransitionHalf
import Canon.Manifold3.FiniteType

/-!
# Knots in the twisted leaves of a Y-clasper

The twist `Clasper.leafTwist` turns the half planes about the axis of a leaf, all together once,
and so gives the leaf one twist.  The twisted circle of radius `2` is a core of the twisted leaf.
In the coordinates `Published5.SpecialLeaf.starMap` it is a round circle, and the leaf contains a
ribbon that turns once about it.

* `Published5.SpecialLeaf.spaceY`: the Y-clasper with three twisted leaves in Euclidean space.
* `Published5.SpecialLeaf.exists_twistedKnot`: in a chart of an oriented 3-manifold the core of each
  twisted leaf has framing `1` and bounds a disc that meets the clasper in this leaf only.
* `Published5.SpecialLeaf.exists_spaceKnot`: the same in Euclidean space.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SpecialLeaf

open Clasper FiniteTypeFoundations

/-- The number by which the twist of a leaf multiplies the half plane in the direction `e`. -/
def leafTurn (e : ℂ) : ℂ := if e.re < 0 then twistMultiplier e.im else 1

/-- The height of the twisted circle of radius `2` in the direction `e`. -/
def leafHeight (e : ℂ) : ℝ := (leafTwist (0, 2 * e)).1

/-- The distance from the axis of the twisted circle of radius `2` in the direction `e`. -/
def leafRadius (e : ℂ) : ℝ := ‖(leafTwist (0, 2 * e)).2‖

/-- The points at distance between `1` and `2` from the axis lie in the chart domain. -/
theorem mem_leafDomain_ray {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    ((0 : ℝ), (r : ℂ) * e) ∈ leafDomain := by
  have h : ‖(r : ℂ) * e‖ = r := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
  refine ⟨Or.inl ⟨by norm_num, ?_⟩, ?_⟩
  · show ‖(r : ℂ) * e‖ < 3
    rw [h]
    linarith [hr.2]
  · show 2 / 5 < ‖(r : ℂ) * e‖
    rw [h]
    linarith [hr.1]

/-- The points at distance between `1` and `2` from the axis lie in the standard annulus. -/
theorem mem_stdAnnulus_ray {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    ((0 : ℝ), (r : ℂ) * e) ∈ stdAnnulus := by
  have h : ‖(r : ℂ) * e‖ = r := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1])]
  refine ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩
  · show ‖(r : ℂ) * e‖ ≤ 29 / 10
    rw [h]
    linarith [hr.2]
  · refine (Complex.re_le_norm _).trans ?_
    show ‖(starRingEnd ℂ) (slotDir k) * ((r : ℂ) * e)‖ ≤ 2
    rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul, h]
    exact hr.2
  · show 1 / 2 ≤ ‖(r : ℂ) * e‖
    rw [h]
    linarith [hr.1]

/-- On the half line in the direction `e` the twist is affine. -/
theorem leafTwist_ray {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    leafTwist (0, (r : ℂ) * e) = (leafHeight e + (r - 2) * (leafTurn e).im,
      ((leafRadius e + (r - 2) * (leafTurn e).re : ℝ) : ℂ) * e) := by
  rcases lt_or_ge e.re 0 with hre | hre
  · have key : ∀ r : ℝ, r ∈ Icc (1 : ℝ) 2 → leafTwist (0, (r : ℂ) * e) =
        (rayHeight e + (twistMultiplier e.im * ⟨r - rayRadius e, 0 - rayHeight e⟩).im,
          ((rayRadius e + (twistMultiplier e.im * ⟨r - rayRadius e, 0 - rayHeight e⟩).re : ℝ) :
            ℂ) * e) ∧
        2 / 5 < rayRadius e + (twistMultiplier e.im * ⟨r - rayRadius e, 0 - rayHeight e⟩).re := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have h1 : ((r : ℂ) * e).re < 0 := by
        rw [Complex.re_ofReal_mul]
        exact mul_neg_of_pos_of_neg hr0 hre
      have h2 : planeDirection ((r : ℂ) * e) = e := planeDirection_mul he hr0
      have h3 : ‖(r : ℂ) * e‖ = r := by
        rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have h4 : rayDisplacement (0, (r : ℂ) * e) = ⟨r - rayRadius e, 0 - rayHeight e⟩ := by
        simp only [rayDisplacement, h2, h3]
      have h5 := (twist_bounds (mem_leafDomain_ray he hr) h1).2.1
      simp only [h2, h4] at h5
      refine ⟨?_, h5⟩
      rw [leafTwist, if_pos h1, fibrewiseMul]
      simp only [h2, h4]
    obtain ⟨h1, h2⟩ := key 2 ⟨by norm_num, le_rfl⟩
    have h3 : leafHeight e = rayHeight e +
        (twistMultiplier e.im * ⟨2 - rayRadius e, 0 - rayHeight e⟩).im := by
      rw [leafHeight]
      rw [Complex.ofReal_ofNat] at h1
      rw [h1]
    have h4 : leafRadius e = rayRadius e +
        (twistMultiplier e.im * ⟨2 - rayRadius e, 0 - rayHeight e⟩).re := by
      rw [leafRadius]
      rw [Complex.ofReal_ofNat] at h1
      rw [h1]
      show ‖((_ : ℝ) : ℂ) * e‖ = _
      rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [(key r hr).1, h3, h4, leafTurn, if_pos hre]
    refine Prod.ext ?_ ?_
    · simp only [Complex.mul_im]
      ring
    · refine congrArg (fun x : ℝ => (x : ℂ) * e) ?_
      simp only [Complex.mul_re]
      ring
  · have hr0 : 0 < r := by linarith [hr.1]
    have h1 : ∀ r : ℝ, 0 < r → leafTwist (0, (r : ℂ) * e) = (0, (r : ℂ) * e) := fun r hr0 => by
      refine leafTwist_of_re_nonneg ?_
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg hr0.le hre
    have h2 := h1 2 two_pos
    rw [Complex.ofReal_ofNat] at h2
    rw [h1 r hr0, leafHeight, leafRadius, h2, leafTurn, if_neg (not_lt.2 hre)]
    refine Prod.ext ?_ ?_
    · simp
    · simp [he]

/-- The twisted circle in polar coordinates. -/
theorem leafTwist_two {e : ℂ} (he : ‖e‖ = 1) :
    leafTwist (0, 2 * e) = (leafHeight e, (leafRadius e : ℂ) * e) := by
  simpa using leafTwist_ray he (r := 2) ⟨by norm_num, le_rfl⟩

/-- The twisted circle of radius `2` is smooth. -/
theorem contDiffAt_leafTwist_two {e : ℂ} (he : ‖e‖ = 1) :
    ContDiffAt ℝ ∞ (fun z : ℂ => leafTwist (0, 2 * z)) e := by
  have h : ((0 : ℝ), 2 * e) ∈ leafDomain := by
    simpa using mem_leafDomain_ray he (r := 2) ⟨by norm_num, le_rfl⟩
  exact (contDiffAt_leafTwist h).comp e
    (contDiffAt_const.prodMk (contDiffAt_const.mul contDiffAt_id))

/-- The bounds for the distance from the axis and for the height of the twisted circle. -/
theorem leafRadius_mem {e : ℂ} (he : ‖e‖ = 1) : 2 / 5 < leafRadius e ∧ leafRadius e < 3 ∧
    |leafHeight e| < 1 := by
  have h : ((0 : ℝ), 2 * e) ∈ leafDomain := by
    simpa using mem_leafDomain_ray he (r := 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨h1, h2⟩ := (leafTwist_mem h).1
  rcases h1 with ⟨h3, h4⟩ | h3
  · exact ⟨h2, h4, h3⟩
  · have h4 : 0 ≤ (2 * e).re :=
      not_lt.1 fun h5 => lt_asymm ((leafTwist_mem h).2.2 h5) h3.2.1
    rw [leafRadius, leafHeight, leafTwist_of_re_nonneg h4]
    norm_num [he]

/-- The height of the twisted circle is smooth. -/
theorem contDiffAt_leafHeight {e : ℂ} (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ leafHeight e :=
  contDiffAt_fst.comp e (contDiffAt_leafTwist_two he)

/-- The distance of the twisted circle from the axis is smooth. -/
theorem contDiffAt_leafRadius {e : ℂ} (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ leafRadius e := by
  refine (contDiffAt_snd.comp e (contDiffAt_leafTwist_two he)).norm ℝ ?_
  show (leafTwist (0, 2 * e)).2 ≠ 0
  rw [← norm_ne_zero_iff]
  exact ne_of_gt ((by norm_num : (0 : ℝ) < 2 / 5).trans (leafRadius_mem he).1)

/-- The number by which the twist multiplies the half planes is smooth. -/
theorem contDiffAt_leafTurn {e : ℂ} (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ leafTurn e := by
  rcases lt_trichotomy e.re 0 with h | h | h
  · have hev : leafTurn =ᶠ[𝓝 e] fun z => twistMultiplier z.im := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with z hz
      exact if_pos hz
    exact (contDiff_twistMultiplier.contDiffAt.comp e
      Complex.imCLM.contDiff.contDiffAt).congr_of_eventuallyEq hev
  · have hi : 1 / 2 < |e.im| := by
      have := re_sq_add_im_sq he
      rw [h] at this
      nlinarith [sq_abs e.im, abs_nonneg e.im]
    have hev : leafTurn =ᶠ[𝓝 e] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp
        Complex.continuous_im)).mem_nhds hi] with z hz
      rw [leafTurn, twistMultiplier_eq_one (le_of_lt hz), ite_self]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : leafTurn =ᶠ[𝓝 e] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with z hz
      exact if_neg (not_lt.2 (le_of_lt hz))
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The number by which the twist multiplies a half plane is not zero. -/
theorem leafTurn_ne_zero (e : ℂ) : leafTurn e ≠ 0 := by
  rw [leafTurn]
  split_ifs
  exacts [twistMultiplier_ne_zero _, one_ne_zero]

/-- The number by which the twist multiplies a half plane has norm at most `1`. -/
theorem norm_leafTurn_le (e : ℂ) : ‖leafTurn e‖ ≤ 1 := by
  rw [leafTurn]
  split_ifs
  · rw [norm_twistMultiplier]
    exact (twistFactor_mem _).2
  · simp

/-- The direction of the leaf, seen from the twisted circle, in the coordinates of
`starMap`. -/
def leafSlope (e : ℂ) : ℂ := ⟨2 * (leafTurn e).re / leafRadius e, (leafTurn e).im⟩

/-- The direction of a ribbon about the twisted circle which runs in the twisted leaf. -/
def leafRibbon (e : ℂ) : ℂ := -((1 / 32 : ℝ) * (starRingEnd ℂ) (leafSlope e))

/-- The twisted leaf turns once about its core: the product of its direction at `e` and `e` is
nowhere a negative real number or zero. -/
theorem leafSlope_mul_mem {e : ℂ} (he : ‖e‖ = 1) : leafSlope e * e ∈ Complex.slitPlane := by
  have hR := (leafRadius_mem he).1
  have hR0 : 0 < leafRadius e := by linarith
  have hu := re_sq_add_im_sq he
  by_contra hcon
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hcon
  obtain ⟨h1, h2⟩ := hcon
  -- the slope is a nonpositive multiple of the conjugate of `e`
  set X := (leafSlope e * e).re with hX
  have h3 : leafSlope e = (X : ℂ) * (starRingEnd ℂ) e := by
    have h4 : leafSlope e * e = (X : ℂ) := Complex.ext (by simp [hX]) (by simpa using h2)
    have h5 : e * (starRingEnd ℂ) e = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
      simp
    calc leafSlope e = leafSlope e * e * (starRingEnd ℂ) e := by rw [mul_assoc, h5, mul_one]
      _ = _ := by rw [h4]
  have h4 : 2 * (leafTurn e).re / leafRadius e = X * e.re := by
    have := congrArg Complex.re h3
    simpa [leafSlope] using this
  have h5 : (leafTurn e).im = -(X * e.im) := by
    have := congrArg Complex.im h3
    simpa [leafSlope] using this
  have hX0 : X < 0 := by
    refine lt_of_le_of_ne h1 fun h0 => leafTurn_ne_zero e (Complex.ext ?_ ?_)
    · rw [h0, zero_mul, div_eq_zero_iff, or_iff_left hR0.ne'] at h4
      simpa using h4
    · rw [h5, h0, zero_mul, neg_zero]
      rfl
  rcases lt_or_ge e.re 0 with hre | hre
  · have h6 : leafTurn e =
        (twistFactor e.im : ℂ) * Complex.exp ((twistAngle e.im : ℂ) * Complex.I) := if_pos hre
    have hf : 0 < twistFactor e.im := by linarith [(twistFactor_mem e.im).1]
    have hcos : 0 < Real.cos (twistAngle e.im) := by
      have h7 : 0 < 2 * (leafTurn e).re / leafRadius e := h4 ▸ mul_pos_of_neg_of_neg hX0 hre
      rw [h6, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h7
      have h8 := (div_pos_iff_of_pos_right hR0).1 h7
      exact (mul_pos_iff_of_pos_left hf).1 (by linarith)
    have hsin : twistFactor e.im * Real.sin (twistAngle e.im) = -(X * e.im) := by
      rw [← h5, h6, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hpi := Real.pi_pos
    rcases lt_trichotomy e.im 0 with hi | hi | hi
    · -- the angle lies between `-2π` and `-π`
      have h7 : 1 / 2 ≤ Real.smoothTransition ((1 / 4 - e.im) * 2) :=
        Skein.smoothTransition_half ▸ Real.smoothTransition.monotone (by linarith)
      have h8 := Real.smoothTransition.le_one ((1 / 4 - e.im) * 2)
      have h9 : 0 ≤ Real.sin (twistAngle e.im) := by
        rw [← Real.sin_add_two_pi]
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> rw [twistAngle] <;> nlinarith
      nlinarith [mul_nonneg hf.le h9, mul_pos_of_neg_of_neg hX0 hi]
    · have h7 : twistAngle e.im = -Real.pi := by
        rw [twistAngle, hi, show ((1 : ℝ) / 4 - 0) * 2 = 1 / 2 by norm_num,
          Skein.smoothTransition_half]
        ring
      rw [h7, Real.cos_neg, Real.cos_pi] at hcos
      linarith
    · -- the angle lies between `-π` and `0`
      have h7 : Real.smoothTransition ((1 / 4 - e.im) * 2) ≤ 1 / 2 :=
        Skein.smoothTransition_half ▸ Real.smoothTransition.monotone (by linarith)
      have h8 := Real.smoothTransition.nonneg ((1 / 4 - e.im) * 2)
      have h9 : Real.sin (twistAngle e.im) ≤ 0 := by
        refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;> rw [twistAngle] <;> nlinarith
      nlinarith [mul_nonneg hf.le (neg_nonneg.2 h9), mul_neg_of_neg_of_pos hX0 hi]
  · have h6 : leafTurn e = 1 := if_neg (not_lt.2 hre)
    rw [h6, Complex.one_im, eq_comm, neg_eq_zero, mul_eq_zero, or_iff_right hX0.ne] at h5
    rw [h5] at hu
    have h7 : e.re = 1 := by nlinarith
    rw [h6, h7, Complex.one_re, mul_one] at h4
    have h8 : 0 < 2 * 1 / leafRadius e := by positivity
    linarith

/-- The direction of the ribbon is smooth. -/
theorem contDiffAt_leafRibbon {e : ℂ} (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ leafRibbon e := by
  have h1 := contDiffAt_leafTurn he
  have h2 : ContDiffAt ℝ ∞ (fun z => (leafTurn z).re) e :=
    Complex.reCLM.contDiff.contDiffAt.comp e h1
  have h3 : ContDiffAt ℝ ∞ (fun z => (leafTurn z).im) e :=
    Complex.imCLM.contDiff.contDiffAt.comp e h1
  have hR : leafRadius e ≠ 0 := by linarith [(leafRadius_mem he).1]
  have h4 : ContDiffAt ℝ ∞ leafSlope e := by
    have h : leafSlope = fun z => ((2 * (leafTurn z).re / leafRadius z : ℝ) : ℂ) +
        ((leafTurn z).im : ℂ) * Complex.I := by
      funext z
      exact Complex.mk_eq_add_mul_I _ _
    rw [h]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp e ((contDiffAt_const.mul h2).div
      (contDiffAt_leafRadius he) hR)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp e h3).mul contDiffAt_const)
  exact (contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp e h4)).neg

/-- The ribbon turns once about the twisted circle. -/
theorem leafRibbon_mul_mem {e : ℂ} (he : ‖e‖ = 1) :
    -(leafRibbon e * e ^ (-((1 : ℤˣ) : ℤ))) ∈ Complex.slitPlane := by
  have h1 : e⁻¹ = (starRingEnd ℂ) e := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, he]
    simp
  have h2 : -(leafRibbon e * e ^ (-((1 : ℤˣ) : ℤ))) =
      ((1 / 32 : ℝ) : ℂ) * (starRingEnd ℂ) (leafSlope e * e) := by
    rw [leafRibbon, Units.val_one, zpow_neg_one, h1, map_mul]
    ring
  have h3 := leafSlope_mul_mem he
  rw [Complex.mem_slitPlane_iff] at h3
  rw [h2, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.conj_re,
    Complex.conj_im]
  exact h3.imp (fun h => mul_pos (by norm_num) h)
    fun h => mul_ne_zero (by norm_num) (neg_ne_zero.2 h)

/-- The direction of the ribbon is nowhere zero. -/
theorem leafRibbon_ne_zero {e : ℂ} (he : ‖e‖ = 1) : leafRibbon e ≠ 0 := fun h => by
  have := leafRibbon_mul_mem he
  rw [h] at this
  simp at this

/-- The ribbon is narrow. -/
theorem norm_leafRibbon_le {e : ℂ} (he : ‖e‖ = 1) : ‖leafRibbon e‖ ≤ 1 / 4 := by
  have hR := (leafRadius_mem he).1
  have hR0 : 0 < leafRadius e := by linarith
  have h1 := (Complex.abs_re_le_norm (leafTurn e)).trans (norm_leafTurn_le e)
  have h2 := (Complex.abs_im_le_norm (leafTurn e)).trans (norm_leafTurn_le e)
  have h3 : |2 * (leafTurn e).re / leafRadius e| ≤ 5 := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hR0, div_le_iff₀ hR0]
    linarith
  have h4 := Complex.norm_le_abs_re_add_abs_im (leafSlope e)
  have h5 : |(leafSlope e).re| ≤ 5 := h3
  have h6 : |(leafSlope e).im| ≤ 1 := h2
  rw [leafRibbon, norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The ribbon runs in the twisted leaf. -/
theorem starMap_leafRibbon {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    starMap (2 / 5) leafHeight leafRadius
        (roundTube (t, leafRibbon (Complex.exp (t * Complex.I)) * s)) =
      leafTwist (0, ((2 - s / 32 : ℝ) : ℂ) * Complex.exp (t * Complex.I)) := by
  set e := Complex.exp (t * Complex.I) with he'
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hR := (leafRadius_mem he).1
  have hR0 : 0 < leafRadius e := by linarith
  have h1 := abs_le.1 ((Complex.abs_re_le_norm (leafTurn e)).trans (norm_leafTurn_le e))
  have hre : (leafRibbon e * s).re = -(s * (leafTurn e).re / (16 * leafRadius e)) := by
    rw [mul_comm, Complex.re_ofReal_mul, leafRibbon, Complex.neg_re, Complex.re_ofReal_mul,
      Complex.conj_re, leafSlope]
    field_simp
    ring
  have him : (leafRibbon e * s).im = s * (leafTurn e).im / 32 := by
    rw [mul_comm, Complex.im_ofReal_mul, leafRibbon, Complex.neg_im, Complex.im_ofReal_mul,
      Complex.conj_im, leafSlope]
    ring
  have h2 : 1 ≤ 2 + (leafRibbon e * s).re := by
    have h3 : s * (leafTurn e).re / (16 * leafRadius e) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [hs.1, hs.2]
    rw [hre]
    linarith
  rw [roundTube, ← he', starMap_of_one_le _ _ _ _ he h2,
    leafTwist_ray he ⟨by linarith [hs.2], by linarith [hs.1]⟩, hre, him]
  refine Prod.ext ?_ ?_
  · show -(s * (leafTurn e).im / 32) + leafHeight e = _
    ring
  · refine congrArg (fun x : ℝ => (x : ℂ) * e) ?_
    field_simp
    ring

/-! ### The place of a leaf in the flat Y-clasper -/

/-- The map that carries the chart of the leaf at slot `k` to its place in the flat Y-clasper. -/
def leafPlace (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := slotRot k (stdFlip false p)

/-- The map that places a leaf is smooth. -/
theorem contDiff_leafPlace (k : Fin 3) : ContDiff ℝ ∞ (leafPlace k) :=
  (contDiff_slotRot k).comp contDiff_stdFlip_false

/-- The map that places a leaf is injective. -/
theorem injective_leafPlace (k : Fin 3) : Function.Injective (leafPlace k) :=
  (slotRot_injective k).comp stdFlip_false_injective

/-- The place of the leaf at slot `0`. -/
theorem leafPlace_zero (q : ℝ × ℂ) : leafPlace 0 q = (q.1, 26 / 5 - q.2) := by
  simp [leafPlace, slotRot, stdFlip, slotDir]

/-- The map that places a leaf preserves orientation. -/
theorem preservesAt_leafPlace (k : Fin 3) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (leafPlace k) p :=
  (preservesAt_slotRot k _).comp (preservesAt_stdFlip_false p)
    ((contDiff_slotRot k).contMDiff.mdifferentiable (by simp) _)
    (contDiff_stdFlip_false.contMDiff.mdifferentiable (by simp) _)

/-- On the side of the band the twist changes nothing. -/
theorem leafRadius_of_re_nonneg {e : ℂ} (he : ‖e‖ = 1) (h : 0 ≤ e.re) : leafRadius e = 2 := by
  rw [leafRadius, leafTwist_of_re_nonneg (by simpa using h)]
  simp [he]

/-- The disc bounded by the twisted circle stays on the far side of the end of the band and
touches it in one point. -/
theorem re_starMap_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    (starMap (2 / 5) leafHeight leafRadius (0, ζ)).2.re ≤ 2 ∧
      ((starMap (2 / 5) leafHeight leafRadius (0, ζ)).2.re = 2 → ζ = 2) := by
  have hc : ∀ e : ℂ, ‖e‖ = 1 → (2 / 5 : ℝ) ≤ leafRadius e := fun e he => (leafRadius_mem he).1.le
  have hg := starFactor_pos (by norm_num) hc ζ
  have h1 : (starMap (2 / 5) leafHeight leafRadius (0, ζ)).2.re =
      starFactor (2 / 5) leafRadius ζ * ζ.re := Complex.re_ofReal_mul _ _
  rw [h1]
  rcases le_or_gt ζ.re 0 with hre | hre
  · have h2 := mul_nonpos_of_nonneg_of_nonpos hg.le hre
    exact ⟨by linarith, fun h => by linarith⟩
  · have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hre
    have h2 : leafRadius (planeDirection ζ) = 2 :=
      leafRadius_of_re_nonneg (norm_planeDirection hζ0) (by
        rw [planeDirection_re]
        positivity)
    have h3 : starFactor (2 / 5) leafRadius ζ ≤ 1 := by
      have := cutOff_mem ‖ζ‖
      rw [starFactor, radial, h2]
      linarith
    have h4 := (le_abs_self _).trans ((Complex.abs_re_le_norm ζ).trans hζ)
    have h5 : starFactor (2 / 5) leafRadius ζ * ζ.re ≤ ζ.re := by nlinarith
    refine ⟨h5.trans h4, fun h => ?_⟩
    have h6 : ζ.re = 2 := by linarith
    have h7 : ζ.im = 0 := by
      have h8 := Complex.sq_norm ζ
      rw [Complex.normSq_apply, h6] at h8
      nlinarith [norm_nonneg ζ, mul_self_nonneg ζ.im]
    exact Complex.ext h6 h7

/-- The point of the twisted circle at the end of the band stays in place. -/
theorem starMap_two : starMap (2 / 5) leafHeight leafRadius (0, 2) = (0, 2) := by
  have h := starMap_leafRibbon (t := 0) (s := 0) ⟨le_rfl, zero_le_one⟩
  rw [leafTwist_of_re_nonneg (by simp)] at h
  simpa [roundTube] using h

/-! ### The clasper -/

/-- The coordinates about the leaf at slot `k`, in which its twisted circle is round. -/
def leafCoord (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  leafPlace k (starMap (2 / 5) leafHeight leafRadius p)

/-- The leaves, the node and the edges of a Y-clasper in the model space, whose leaves are the
standard annuli changed by the map `θ`. -/
def pieces (θ : ℝ × ℂ → ℝ × ℂ) : Set (ℝ × ℂ) :=
  (⋃ k : Fin 3, leafPlace k '' (θ '' stdAnnulus)) ∪ stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand

/-- The surface of the Y-clasper with twisted leaves. -/
theorem carrier_twistedYModel : twistedYModel.carrier = pieces leafTwist := by
  have h : (⋃ d : Fin twistedYModel.numDiskLeaves, twistedYModel.diskLeaf d) = ∅ :=
    iUnion_of_empty (ι := Fin 0) _
  have h' : (⋃ v : Fin twistedYModel.numNodes, twistedYModel.node v) = stdDisc :=
    iUnion_const (ι := Fin 1) stdDisc
  rw [GraphClasper.carrier, h, union_empty, h']
  rfl

/-- The Y-clasper with twisted leaves in Euclidean 3-space. -/
def spaceY : GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  twistedYModel.map _ ∅ modelToEuclidean modelToEuclidean.contDiff.contMDiff
    modelToEuclidean.injective preserves_modelToEuclidean
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ => Iff.rfl

/-- A point on the far side of the end of a band lies in the leaf at this band if it lies on the
clasper at all. -/
theorem mem_leaf_of_mem_pieces {θ : ℝ × ℂ → ℝ × ℂ} (hθ : ∀ p ∈ stdAnnulus, θ p ∈ leafDomain)
    (hθ2 : θ (0, 2) = (0, 2)) {q : ℝ × ℂ} (hq : q.2.re ≤ 2) (hq' : q.2.re = 2 → q = (0, 2))
    {l : Fin 3} (hmem : leafPlace l q ∈ pieces θ) :
    leafPlace l q ∈ leafPlace l '' (θ '' stdAnnulus) := by
  have hz : (stdFlip false q).2.re = 26 / 5 - q.2.re := by norm_num [stdFlip]
  -- the other edges and leaves lie on the other side
  have hne : ∀ k : Fin 3, k ≠ l → ∀ (x : ℝ) (y : ℝ × ℂ), ‖y.2 - x‖ < 16 / 5 + x / 2 →
      slotRot k y ≠ leafPlace l q := by
    intro k hk x y hy h
    have h1 : slotDir l * (stdFlip false q).2 = slotDir k * ((x : ℂ) + (y.2 - x)) := by
      rw [add_sub_cancel]
      exact (Prod.ext_iff.1 h).2.symm
    have h2 := re_le_of_slotDir_mul_eq hk.symm h1
    linarith
  rcases hmem with (hmem | hmem) | hmem
  · obtain ⟨k, _, ⟨y, hy, rfl⟩, hk⟩ := mem_iUnion.1 hmem
    obtain rfl : k = l := by
      by_contra hkl
      refine hne k hkl (26 / 5) (stdFlip false (θ y)) ?_ hk
      have h1 : (stdFlip false (θ y)).2 - ((26 / 5 : ℝ) : ℂ) = -(θ y).2 := by
        simp [stdFlip]
      rw [h1, norm_neg]
      obtain ⟨h2 | ⟨-, h2, h3, h4⟩, -⟩ := hθ y hy
      · linarith [h2.2]
      · have h5 := Complex.norm_le_abs_re_add_abs_im (θ y).2
        rw [abs_of_pos h2] at h5
        linarith
    exact ⟨_, ⟨y, hy, rfl⟩, hk⟩
  · have h2 : ‖(leafPlace l q).2‖ = ‖(stdFlip false q).2‖ := by
      rw [leafPlace, slotRot, norm_mul, norm_slotDir, one_mul]
    have h3 := hmem.2.1
    have h4 := Complex.re_le_norm (stdFlip false q).2
    linarith
  · obtain ⟨k, y, hy, hk⟩ := mem_iUnion.1 hmem
    obtain rfl : k = l := by
      by_contra hkl
      refine hne k hkl (13 / 5) y ?_ hk
      have h5 := Complex.norm_le_abs_re_add_abs_im (y.2 - ((13 / 5 : ℝ) : ℂ))
      have h6 : |(y.2 - ((13 / 5 : ℝ) : ℂ)).re| ≤ 3 / 5 := by
        rw [Complex.sub_re, Complex.ofReal_re, abs_le]
        exact ⟨by linarith [hy.2.1], by linarith [hy.2.2.1]⟩
      have h7 : |(y.2 - ((13 / 5 : ℝ) : ℂ)).im| ≤ 21 / 10 := by
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hy.2.2.2
      linarith
    -- the own edge touches the leaf in the end of the band
    have h1 : y = stdFlip false q := slotRot_injective k hk
    obtain rfl := hq' (by linarith [h1 ▸ hy.2.2.1])
    refine ⟨_, ⟨(0, 2), ?_, rfl⟩, by rw [hθ2]⟩
    simpa using mem_stdAnnulus_ray (e := 1) (by simp) (r := 2) ⟨by norm_num, le_rfl⟩

section Chart

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {j : ℝ × ℂ → M}

/-- **The twisted leaf.**  An orientation preserving embedding of the model space into a 3-manifold
carries each twisted leaf to an annulus that contains a ribbon of framing `1` about a knot, the
twisted circle, which touches the end of the edge and bounds a disc that meets the clasper in this
leaf only. -/
theorem exists_twistedKnot (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j) (hji : Function.Injective j)
    (hjo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o j) (l : Fin 3) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (T : Knot.Tube K) (D : Set M),
      (∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
        T 0 (t, (s : ℂ)) ∈ j '' (leafPlace l '' (leafTwist '' stdAnnulus))) ∧
      (∀ t, K 0 t = j (leafPlace l (leafTwist (0, 2 * Complex.exp (t * Complex.I))))) ∧
      K 0 0 ∈ j '' (slotRot l '' stdBand) ∧ T.PreservesOrientation o ∧ T.HasFraming 0 1 ∧
      Knot.IsSeifertSurface K D ∧ Surface.IsOfType D 0 1 0 ∧
      D ∩ j '' pieces leafTwist ⊆ j '' (leafPlace l '' (leafTwist '' stdAnnulus)) := by
  have hc0 : (0 : ℝ) < 2 / 5 := by norm_num
  have hc : ∀ e : ℂ, ‖e‖ = 1 → (2 / 5 : ℝ) ≤ leafRadius e := fun e he => (leafRadius_mem he).1.le
  have hb : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ leafHeight e := fun e he => contDiffAt_leafHeight he
  have hρ : ∀ e : ℂ, ‖e‖ = 1 → ContDiffAt ℝ ∞ leafRadius e := fun e he => contDiffAt_leafRadius he
  have hs : ContDiff ℝ ∞ (leafCoord l) := (contDiff_leafPlace l).comp (contDiff_starMap hb hρ)
  obtain ⟨K, T, hT, hK, hTo, hfr, hKD, hD⟩ := exists_ribbonKnot (F := j ∘ leafCoord l)
    (V := leafRibbon) (κ := 1) (o := o) (hj.comp hs.contMDiff)
    (hji.comp ((injective_leafPlace l).comp (injective_starMap hc0 hc)))
    (fun p => (hjo _).comp ((preservesAt_leafPlace l _).comp (preservesAt_starMap hb hρ hc0 hc p)
      ((contDiff_leafPlace l).contMDiff.mdifferentiable (by simp) _)
      ((contDiff_starMap hb hρ).contMDiff.mdifferentiable (by simp) _))
      (hj.mdifferentiable (by simp) _) (hs.contMDiff.mdifferentiable (by simp) _))
    (fun e he => contDiffAt_leafRibbon he) (fun e he => leafRibbon_ne_zero he)
    (fun e he => norm_leafRibbon_le he) fun e he => leafRibbon_mul_mem he
  refine ⟨K, T, _, fun t s hs => ?_, fun t => ?_, ?_, hTo, hfr, hKD, hD, ?_⟩
  · rw [hT t s hs, Function.comp_apply, leafCoord, starMap_leafRibbon hs]
    refine ⟨_, ⟨_, ⟨_, mem_stdAnnulus_ray (Complex.norm_exp_ofReal_mul_I t) ?_, rfl⟩, rfl⟩, rfl⟩
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have h := starMap_leafRibbon (t := t) (s := 0) ⟨le_rfl, zero_le_one⟩
    rw [hK, Function.comp_apply, leafCoord]
    simpa [roundTube] using congrArg (fun p => j (leafPlace l p)) h
  · rw [hK, Function.comp_apply, leafCoord, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, starMap_two]
    refine ⟨_, ⟨(0, 16 / 5), ⟨rfl, ?_, ?_, ?_⟩, rfl⟩, ?_⟩ <;> norm_num [leafPlace, stdFlip]
  · rw [image_comp, ← image_inter hji]
    refine image_mono ?_
    rintro _ ⟨⟨⟨h, ζ⟩, ⟨h0, hζ⟩, rfl⟩, hmem⟩
    obtain rfl : h = 0 := h0
    obtain ⟨hre, hre'⟩ := re_starMap_le hζ
    refine mem_leaf_of_mem_pieces (fun p hp => (leafTwist_mem
      (stdAnnulus_union_stdBand_subset_leafDomain (Or.inl hp))).1)
      (leafTwist_of_re_nonneg (by norm_num)) hre (fun h => ?_) hmem
    obtain rfl : ζ = 2 := hre' h
    exact starMap_two

end Chart

/-- The Y-clasper of space with twisted leaves is a Y-graph. -/
theorem isYGraph_spaceY : spaceY.IsYGraph := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [spaceY, GraphClasper.carrier_map]
  exact isConnected_twistedYModel_carrier.image _ modelToEuclidean.continuous.continuousOn

/-- Each leaf of the Y-clasper of space with twisted leaves contains a ribbon of framing `1` about a
knot, which touches the end of the edge and bounds a disc that meets the clasper in this leaf
only. -/
theorem exists_spaceKnot (l : Fin 3) :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K)
      (D : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ spaceY.leaf l) ∧
      K 0 0 ∈ spaceY.edge l ∧ T.PreservesOrientation (Manifold.Orientation.euclidean 3) ∧
      T.HasFraming 0 1 ∧ Knot.IsSeifertSurface K D ∧ Surface.IsOfType D 0 1 0 ∧
      D ∩ spaceY.carrier ⊆ spaceY.leaf l := by
  have h : spaceY.carrier = modelToEuclidean '' pieces leafTwist := by
    rw [spaceY, GraphClasper.carrier_map, carrier_twistedYModel]
  rw [h]
  obtain ⟨K, T, D, hT, -, hK⟩ := exists_twistedKnot modelToEuclidean.contDiff.contMDiff
    modelToEuclidean.injective preserves_modelToEuclidean l
  exact ⟨K, T, D, hT, hK⟩

end Published5.SpecialLeaf
