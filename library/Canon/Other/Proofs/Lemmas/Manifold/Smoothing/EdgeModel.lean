import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeCoordinates
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The rounded rectangle between two walls

In the strip between the vertical lines over `(0, 0)` and `(5, 0)` the level
`1 - a - b - ramp (|x₀| - 3)` vanishes on a rounded rectangle: here `a` and `b` are one on the
cylinders of radius `3/2` about the two lines, zero outside thin layers about these cylinders and
two inside. It is star-shaped about the middle point in every slice `x₂ = const` near the middle
one: along the rays from the middle the level decreases, strictly where it is less than one.

## Main definitions

* `Canon.Smoothing.ramp`: a smooth step from `0` to `2` through `1` at `1`.
* `Canon.Smoothing.wallTerm`, `Canon.Smoothing.edgeLevel`
* `Canon.Smoothing.edgeRadial`: the vector from the middle point of the slice.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The smooth step from `0` to `2` along `[0, 2]`. -/
def ramp (s : ℝ) : ℝ := 2 * smoothTransition (s / 2)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.div_const 2))

theorem ramp_of_nonpos {s : ℝ} (h : s ≤ 0) : ramp s = 0 := by
  rw [ramp, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem ramp_of_two_le {s : ℝ} (h : 2 ≤ s) : ramp s = 2 := by
  rw [ramp, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem ramp_one : ramp 1 = 1 := by
  rw [ramp, smoothTransition_half]; norm_num

theorem ramp_nonneg (s : ℝ) : 0 ≤ ramp s :=
  mul_nonneg zero_le_two (smoothTransition.nonneg _)

theorem monotone_ramp : Monotone ramp := fun _ _ h =>
  mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) zero_le_two

theorem deriv_ramp_pos {s : ℝ} (h0 : 0 < s) (h2 : s < 2) : 0 < deriv ramp s := by
  have h : HasDerivAt ramp (2 * (deriv smoothTransition (s / 2) * (1 / 2))) s :=
    ((((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt).comp s
      ((hasDerivAt_id s).div_const 2)).const_mul 2
  rw [h.deriv]
  have := deriv_smoothTransition_pos (x := s / 2) (by linarith) (by linarith)
  positivity

theorem deriv_ramp_nonneg (s : ℝ) : 0 ≤ deriv ramp s := monotone_ramp.deriv_nonneg

theorem ramp_eq_one_iff {s : ℝ} : ramp s = 1 ↔ s = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ ramp_one⟩
  rcases le_or_gt s 0 with h0 | h0
  · rw [ramp_of_nonpos h0] at h; norm_num at h
  rcases le_or_gt 2 s with h2 | h2
  · rw [ramp_of_two_le h2] at h; norm_num at h
  have e : smoothTransition (s / 2) = smoothTransition (1 / 2) := by
    rw [smoothTransition_half]
    rw [ramp] at h
    linarith
  have := smoothTransition_strictMonoOn.injOn ⟨by linarith, by linarith⟩
    ⟨by norm_num, by norm_num⟩ e
  linarith

/-- The term of a wall of radius `3/2` with layer `η`, as a function of the radius. -/
def wallTerm (η r : ℝ) : ℝ := ramp (1 - (r - 3 / 2) / η)

theorem wallTerm_nonneg (η r : ℝ) : 0 ≤ wallTerm η r := ramp_nonneg _

theorem wallTerm_of_le {η r : ℝ} (hη : 0 < η) (h : 3 / 2 + η ≤ r) : wallTerm η r = 0 :=
  ramp_of_nonpos (sub_nonpos.2 ((one_le_div₀ hη).2 (by linarith)))

theorem wallTerm_of_ge {η r : ℝ} (hη : 0 < η) (h : r ≤ 3 / 2 - η) : wallTerm η r = 2 := by
  refine ramp_of_two_le ?_
  have : (r - 3 / 2) / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
  linarith

theorem hasDerivAt_wallTerm (η r : ℝ) :
    HasDerivAt (wallTerm η) (deriv ramp (1 - (r - 3 / 2) / η) * -(1 / η)) r :=
  ((contDiff_ramp.differentiable (by simp) _).hasDerivAt).comp r
    ((((hasDerivAt_id r).sub_const _).div_const η).const_sub 1)

/-- The term of the wall about the vertical line over `c`. -/
def wallTermAbout (η : ℝ) (c : E2) (x : E3) : ℝ := wallTerm η ‖Cone.planeProj x - c‖

theorem contDiff_wallTermAbout {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (c : E2) :
    ContDiff ℝ ∞ (wallTermAbout η c) := contDiff_iff_contDiffAt.2 fun x => by
  rcases lt_or_ge ‖Cone.planeProj x - c‖ 1 with h | h
  · refine (contDiffAt_const (c := (2 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y => ‖Cone.planeProj y - c‖)
      continuous_const).mem_nhds (show x ∈ {y | ‖Cone.planeProj y - c‖ < 1} from h)] with y hy
    exact wallTerm_of_ge hη (by linarith [show ‖Cone.planeProj y - c‖ < 1 from hy])
  · exact contDiff_ramp.contDiffAt.comp x (contDiffAt_const.sub
      ((((Cone.planeProj.contDiff.contDiffAt).sub contDiffAt_const).norm ℝ
        (norm_pos_iff.1 (lt_of_lt_of_le one_pos h))).sub contDiffAt_const |>.div_const η))

/-- The term of the two end planes. -/
def endTerm (x : E3) : ℝ := ramp (|x 0| - 3)

theorem contDiff_endTerm : ContDiff ℝ ∞ endTerm := contDiff_iff_contDiffAt.2 fun x => by
  rcases lt_or_ge |x 0| 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs continuous_const).mem_nhds
        (show |x 0| < 1 from h)] with y hy
    exact ramp_of_nonpos (by linarith [show |y 0| < 1 from hy])
  · exact contDiff_ramp.contDiffAt.comp x
      (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt.abs
        (abs_pos.1 (lt_of_lt_of_le one_pos h))).sub contDiffAt_const)

/-- The far line of the strip. -/
def farCentre : E2 := !₂[5, 0]

/-- The level whose zero set is the rounded rectangle between the two walls. -/
def edgeLevel (a b : ℝ) (x : E3) : ℝ :=
  1 - wallTermAbout a 0 x - wallTermAbout b farCentre x - endTerm x

theorem contDiff_edgeLevel {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b)
    (hb' : b ≤ 1 / 2) : ContDiff ℝ ∞ (edgeLevel a b) :=
  ((contDiff_const.sub (contDiff_wallTermAbout ha ha' 0)).sub
    (contDiff_wallTermAbout hb hb' farCentre)).sub contDiff_endTerm

theorem edgeLevel_le_one (a b : ℝ) (x : E3) : edgeLevel a b x ≤ 1 := by
  have h1 := wallTerm_nonneg a ‖Cone.planeProj x - 0‖
  have h2 := wallTerm_nonneg b ‖Cone.planeProj x - farCentre‖
  have h3 := ramp_nonneg (|x 0| - 3)
  simp only [edgeLevel, wallTermAbout, endTerm]
  linarith

/-- The middle point of the slice `x₂ = ζ`. -/
def edgeMiddle (ζ : ℝ) : E3 := !₂[0, 5 / 2, ζ]

/-- The vector from the middle point of the slice of a point to that point. -/
def edgeRadial (x : E3) : E3 := x - edgeMiddle (x 2)

theorem edgeRadial_apply (x : E3) : edgeRadial x = !₂[x 0, x 1 - 5 / 2, 0] := by
  ext i; fin_cases i <;> simp [edgeRadial, edgeMiddle]

/-- The derivative of the distance to the vertical line over `c` along a vector. -/
theorem hasFDerivAt_norm_planeProj_sub {c : E2} {x : E3} (h : Cone.planeProj x - c ≠ 0) :
    HasFDerivAt (fun y => ‖Cone.planeProj y - c‖)
      (‖Cone.planeProj x - c‖⁻¹ • (innerSL ℝ (Cone.planeProj x - c)).comp Cone.planeProj) x := by
  have hsq : HasFDerivAt (fun y => ‖Cone.planeProj y - c‖ ^ 2)
      (2 • (innerSL ℝ (Cone.planeProj x - c)).comp Cone.planeProj) x :=
    (Cone.planeProj.hasFDerivAt.sub_const c).norm_sq
  have := hsq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 h))
  simp only [Real.sqrt_sq (norm_nonneg _)] at this
  refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  field_simp

/-- The derivative of the term of a wall. -/
theorem fderiv_wallTermAbout {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) {c : E2} {x v : E3} :
    fderiv ℝ (wallTermAbout η c) x v =
      -(deriv ramp (1 - (‖Cone.planeProj x - c‖ - 3 / 2) / η) / η *
        (inner ℝ (Cone.planeProj x - c) (Cone.planeProj v) / ‖Cone.planeProj x - c‖)) := by
  rcases eq_or_ne (Cone.planeProj x - c) 0 with h | h
  · have : wallTermAbout η c =ᶠ[𝓝 x] fun _ => 2 := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun y => ‖Cone.planeProj y - c‖)
        continuous_const).mem_nhds (show ‖Cone.planeProj x - c‖ < 1 by simp [h])] with y hy
      exact wallTerm_of_ge hη (by linarith [hy.le])
    simp [this.fderiv_eq, h]
  rw [show fderiv ℝ (wallTermAbout η c) x = _ from
    ((hasDerivAt_wallTerm η _).comp_hasFDerivAt x (hasFDerivAt_norm_planeProj_sub h)).fderiv]
  simp [inner_sub_left]
  field_simp

/-- The derivative of the term of the end planes along the radial vector. -/
theorem fderiv_endTerm_edgeRadial (x : E3) :
    fderiv ℝ endTerm x (edgeRadial x) = deriv ramp (|x 0| - 3) * |x 0| := by
  rcases lt_or_ge |x 0| 3 with h | h
  · have e : endTerm =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.abs
        continuous_const).mem_nhds (show |x 0| < 3 from h)] with y hy
      exact ramp_of_nonpos (sub_nonpos.2 (le_of_lt hy))
    have e' : ramp =ᶠ[𝓝 (|x 0| - 3)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show |x 0| - 3 < 0 by linarith)] with s hs
        using ramp_of_nonpos hs.le
    simp [e.fderiv_eq, e'.deriv_eq]
  · have hne : x 0 ≠ 0 := abs_pos.1 (by linarith)
    have hd : HasFDerivAt endTerm (deriv ramp (|x 0| - 3) •
        ((SignType.sign (x 0) : ℝ) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ))) x :=
      ((contDiff_ramp.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
        (((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.abs hne).sub_const 3))
    rw [hd.fderiv]
    simp [edgeRadial_apply, sign_mul_self]

/-- The thin strip between the two vertical lines, where the level is more than `-1`. -/
def edgeDomain (a b : ℝ) : Set E3 :=
  {x | 0 < x 1 ∧ x 1 < 5 ∧ |x 2| < 1 / 4 ∧ -1 < edgeLevel a b x}

variable {a b : ℝ} {x : E3}

theorem norm_planeProj_sub (x : E3) (c : E2) :
    ‖Cone.planeProj x - c‖ ^ 2 = (x 1 - c 0) ^ 2 + (x 2 - c 1) ^ 2 := by
  simp [Cone.planeProj_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem inner_planeProj_sub_edgeRadial (x : E3) (c : E2) :
    inner ℝ (Cone.planeProj x - c) (Cone.planeProj (edgeRadial x)) =
      (x 1 - c 0) * (x 1 - 5 / 2) := by
  simp [Cone.planeProj_apply, edgeRadial_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- On the strip each term increases along the rays, strictly where it is strictly between its
two extreme values. -/
theorem radial_signs (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (h1 : 0 < x 1) (h5 : x 1 < 5) :
    (0 ≤ fderiv ℝ (wallTermAbout a 0) x (edgeRadial x) ∧
      (wallTermAbout a 0 x ∈ Ioo (0 : ℝ) 2 →
        0 < fderiv ℝ (wallTermAbout a 0) x (edgeRadial x))) ∧
    (0 ≤ fderiv ℝ (wallTermAbout b farCentre) x (edgeRadial x) ∧
      (wallTermAbout b farCentre x ∈ Ioo (0 : ℝ) 2 →
        0 < fderiv ℝ (wallTermAbout b farCentre) x (edgeRadial x))) ∧
    (0 ≤ fderiv ℝ endTerm x (edgeRadial x) ∧
      (endTerm x ∈ Ioo (0 : ℝ) 2 → 0 < fderiv ℝ endTerm x (edgeRadial x))) := by
  have key : ∀ {s : ℝ}, ramp s ∈ Ioo (0 : ℝ) 2 → 0 < deriv ramp s := fun {s} hs =>
    deriv_ramp_pos (not_le.1 fun h => by rw [ramp_of_nonpos h] at hs; exact lt_irrefl _ hs.1)
      (not_le.1 fun h => by rw [ramp_of_two_le h] at hs; exact lt_irrefl _ hs.2)
  have hwall : ∀ {η : ℝ}, 0 < η → η ≤ 1 / 2 → ∀ c : E2, Cone.planeProj x - c ≠ 0 →
      (‖Cone.planeProj x - c‖ < 2 → (x 1 - c 0) * (x 1 - 5 / 2) < 0) →
      0 ≤ fderiv ℝ (wallTermAbout η c) x (edgeRadial x) ∧
        (wallTermAbout η c x ∈ Ioo (0 : ℝ) 2 →
          0 < fderiv ℝ (wallTermAbout η c) x (edgeRadial x)) := by
    intro η hη hη' c hne hsign
    have hpos := norm_pos_iff.2 hne
    rw [fderiv_wallTermAbout hη hη', inner_planeProj_sub_edgeRadial]
    rcases lt_or_ge ‖Cone.planeProj x - c‖ 2 with hr | hr
    · refine ⟨?_, fun hin => ?_⟩
      · rw [neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (deriv_ramp_nonneg _) hη.le)
          (div_nonpos_of_nonpos_of_nonneg (hsign hr).le hpos.le)
      · rw [neg_pos]
        exact mul_neg_of_pos_of_neg (div_pos (key hin) hη) (div_neg_of_neg_of_pos (hsign hr) hpos)
    · have hd : deriv ramp (1 - (‖Cone.planeProj x - c‖ - 3 / 2) / η) = 0 := by
        have hmin : ∀ s, ramp (1 - (‖Cone.planeProj x - c‖ - 3 / 2) / η) ≤ ramp s := fun s =>
          (wallTerm_of_le hη (by linarith)).trans_le (ramp_nonneg s)
        exact (show IsLocalMin ramp _ from .of_forall hmin).deriv_eq_zero
      refine ⟨by simp [hd], fun hin => ?_⟩
      rw [show wallTermAbout η c x = 0 from wallTerm_of_le hη (by linarith)] at hin
      exact absurd hin.1 (lt_irrefl _)
  refine ⟨hwall ha ha' 0 ?_ ?_, hwall hb hb' farCentre ?_ ?_, ?_, fun hin => ?_⟩
  · intro h
    have := congrArg (fun v : E2 => v 0) h
    simp [Cone.planeProj_apply] at this
    linarith
  · intro hr
    have hsq := norm_planeProj_sub x 0
    have : x 1 < 2 := by
      rw [sub_zero] at hr
      simp only [PiLp.zero_apply, sub_zero] at hsq
      nlinarith [sq_nonneg (x 2), norm_nonneg (Cone.planeProj x)]
    simp only [PiLp.zero_apply, sub_zero]
    nlinarith
  · intro h
    have := congrArg (fun v : E2 => v 0) h
    simp [Cone.planeProj_apply, farCentre] at this
    linarith
  · intro hr
    have hsq := norm_planeProj_sub x farCentre
    have hc : (farCentre 0 : ℝ) = 5 := by simp [farCentre]
    rw [hc] at hsq ⊢
    have : 3 < x 1 := by
      nlinarith [sq_nonneg (x 2 - farCentre 1), norm_nonneg (Cone.planeProj x - farCentre)]
    nlinarith
  · rw [fderiv_endTerm_edgeRadial]
    exact mul_nonneg (deriv_ramp_nonneg _) (abs_nonneg _)
  · rw [fderiv_endTerm_edgeRadial]
    refine mul_pos (key hin) (lt_of_lt_of_le zero_lt_three ?_)
    by_contra h
    rw [show endTerm x = 0 from ramp_of_nonpos (by linarith)] at hin
    exact lt_irrefl _ hin.1

/-- Along the rays from the middle the level does not increase, and it decreases where it is
strictly between `-1` and `1`. -/
theorem fderiv_edgeLevel_edgeRadial (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (h1 : 0 < x 1) (h5 : x 1 < 5) :
    fderiv ℝ (edgeLevel a b) x (edgeRadial x) ≤ 0 ∧
      (edgeLevel a b x ∈ Ioo (-1 : ℝ) 1 →
        fderiv ℝ (edgeLevel a b) x (edgeRadial x) < 0) := by
  have hA := (contDiff_wallTermAbout ha ha' 0).differentiable (by simp) x
  have hB := (contDiff_wallTermAbout hb hb' farCentre).differentiable (by simp) x
  have hE := contDiff_endTerm.differentiable (by simp) x
  obtain ⟨⟨sA, tA⟩, ⟨sB, tB⟩, sE, tE⟩ := radial_signs ha ha' hb hb' h1 h5
  have hd : fderiv ℝ (edgeLevel a b) x (edgeRadial x) =
      -(fderiv ℝ (wallTermAbout a 0) x (edgeRadial x)) -
        fderiv ℝ (wallTermAbout b farCentre) x (edgeRadial x) -
        fderiv ℝ endTerm x (edgeRadial x) := by
    rw [show fderiv ℝ (edgeLevel a b) x = _ from
      (((hA.hasFDerivAt.const_sub 1).sub hB.hasFDerivAt).sub hE.hasFDerivAt).fderiv]
    simp
  refine ⟨by linarith, fun hlev => ?_⟩
  have hA0 : 0 ≤ wallTermAbout a 0 x := wallTerm_nonneg _ _
  have hB0 : 0 ≤ wallTermAbout b farCentre x := wallTerm_nonneg _ _
  have hE0 : 0 ≤ endTerm x := ramp_nonneg _
  simp only [edgeLevel, mem_Ioo] at hlev
  rcases hA0.lt_or_eq with hpA | hpA
  · linarith [tA ⟨hpA, by linarith⟩]
  rcases hB0.lt_or_eq with hpB | hpB
  · linarith [tB ⟨hpB, by linarith⟩]
  linarith [tE ⟨by linarith, by linarith⟩]

/-- The level is one near the middle points. -/
theorem edgeLevel_eq_one (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (h0 : |x 0| ≤ 3) (h1 : x 1 ∈ Icc (2 : ℝ) 3) : edgeLevel a b x = 1 := by
  have key : ∀ c : E2, 2 ≤ |x 1 - c 0| → 2 ≤ ‖Cone.planeProj x - c‖ := fun c hc => by
    nlinarith [norm_planeProj_sub x c, sq_nonneg (x 2 - c 1),
      norm_nonneg (Cone.planeProj x - c), sq_abs (x 1 - c 0), abs_nonneg (x 1 - c 0)]
  have hA := key 0 (by rw [PiLp.zero_apply, sub_zero]; exact h1.1.trans (le_abs_self _))
  have hB := key farCentre (by
    rw [show farCentre 0 = (5 : ℝ) by simp [farCentre], abs_sub_comm]
    exact (by linarith [h1.2] : (2 : ℝ) ≤ 5 - x 1).trans (le_abs_self _))
  rw [edgeLevel, wallTermAbout, wallTermAbout, endTerm, wallTerm_of_le ha (by linarith),
    wallTerm_of_le hb (by linarith), ramp_of_nonpos (by linarith)]
  norm_num

/-- At the sides of the strip the level is at most `-1`. -/
theorem edgeLevel_le_neg_one (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (h2 : |x 2| < 1 / 4) (h : x 1 ∈ Icc (-3 / 4 : ℝ) (3 / 4) ∨ x 1 ∈ Icc (17 / 4 : ℝ) (23 / 4) ∨
      5 ≤ |x 0|) : edgeLevel a b x ≤ -1 := by
  have h1 := wallTerm_nonneg a ‖Cone.planeProj x - 0‖
  have h1' := wallTerm_nonneg b ‖Cone.planeProj x - farCentre‖
  have h3 := ramp_nonneg (|x 0| - 3)
  simp only [edgeLevel, wallTermAbout, endTerm]
  have key : ∀ c : E2, c 1 = 0 → |x 1 - c 0| ≤ 3 / 4 → ‖Cone.planeProj x - c‖ ≤ 1 :=
    fun c hc hd => by
    have hsq := norm_planeProj_sub x c
    rw [hc, sub_zero] at hsq
    nlinarith [norm_nonneg (Cone.planeProj x - c), sq_abs (x 1 - c 0), sq_abs (x 2),
      abs_nonneg (x 1 - c 0), abs_nonneg (x 2)]
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ | h
  · rw [wallTerm_of_ge ha ((key 0 rfl (by
      rw [PiLp.zero_apply, sub_zero, abs_le]; constructor <;> linarith)).trans (by linarith))]
    linarith
  · rw [wallTerm_of_ge hb ((key farCentre (by simp [farCentre]) (by
      rw [show farCentre 0 = (5 : ℝ) by simp [farCentre], abs_le]
      constructor <;> linarith)).trans (by linarith))]
    linarith
  · rw [ramp_of_two_le (by linarith)]
    linarith

/-- The points of the segment from the middle point of the slice to a point. -/
theorem segment_edgeMiddle_apply (x : E3) (s : ℝ) :
    (edgeMiddle (x 2) + s • edgeRadial x) 0 = s * x 0 ∧
      (edgeMiddle (x 2) + s • edgeRadial x) 1 = 5 / 2 + s * (x 1 - 5 / 2) ∧
      (edgeMiddle (x 2) + s • edgeRadial x) 2 = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [edgeMiddle, edgeRadial_apply]

/-- Along the segment from the middle to a point of the strip the level does not increase. -/
theorem antitoneOn_edgeLevel (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hx : x ∈ edgeDomain a b) :
    AntitoneOn (fun s : ℝ => edgeLevel a b (edgeMiddle (x 2) + s • edgeRadial x)) (Icc 0 1) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => edgeLevel a b (edgeMiddle (x 2) + s • edgeRadial x))
      (fderiv ℝ (edgeLevel a b) (edgeMiddle (x 2) + s • edgeRadial x) (edgeRadial x)) s := fun s =>
    ((contDiff_edgeLevel ha ha' hb hb').differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const (edgeRadial x)).const_add _ |>.congr_deriv (one_smul ℝ _))
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ (fun s _ =>
    (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
  · exact fun s _ => (hd s).continuousAt.continuousWithinAt
  rw [interior_Icc] at hs
  rw [(hd s).deriv]
  set y := edgeMiddle (x 2) + s • edgeRadial x with hy
  obtain ⟨-, e1, e2⟩ := segment_edgeMiddle_apply x s
  have hyr : edgeRadial y = s • edgeRadial x := by
    rw [edgeRadial, hy, e2, add_sub_cancel_left]
  have h := (fderiv_edgeLevel_edgeRadial (x := y) ha ha' hb hb'
    (by rw [hy, e1]; nlinarith [hs.1, hs.2, hx.1]) (by rw [hy, e1]; nlinarith [hs.1, hs.2, hx.2.1])
    ).1
  rw [hyr, map_smul, smul_eq_mul] at h
  exact nonpos_of_mul_nonpos_right h hs.1

/-- A segment from the middle to a point of the strip lies in the strip. -/
theorem segment_subset_edgeDomain (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hx : x ∈ edgeDomain a b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeMiddle (x 2) + s • edgeRadial x ∈ edgeDomain a b := by
  obtain ⟨-, e1, e2⟩ := segment_edgeMiddle_apply x s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; nlinarith [hs.1, hs.2, hx.1, mul_nonneg hs.1 hx.1.le]
  · rw [e1]; nlinarith [hs.1, hs.2, hx.2.1, mul_nonneg hs.1 (sub_nonneg.2 hx.2.1.le)]
  · rw [e2]; exact hx.2.2.1
  · have h1 : edgeMiddle (x 2) + (1 : ℝ) • edgeRadial x = x := by simp [edgeRadial]
    have := antitoneOn_edgeLevel ha ha' hb hb' hx hs (right_mem_Icc.2 zero_le_one) hs.2
    simp only [h1] at this
    exact hx.2.2.2.trans_le this

/-- Two points of the strip on one ray with one level less than one are equal. -/
theorem eq_of_edgeLevel_eq (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hx : x ∈ edgeDomain a b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (heq : edgeLevel a b (edgeMiddle (x 2) + s • edgeRadial x) = edgeLevel a b x)
    (hlt : edgeLevel a b x < 1) : s = 1 := by
  by_contra hne
  have hslt : s < 1 := lt_of_le_of_ne hs.2 hne
  set φ := fun s : ℝ => edgeLevel a b (edgeMiddle (x 2) + s • edgeRadial x) with hφ
  have h1 : edgeMiddle (x 2) + (1 : ℝ) • edgeRadial x = x := by simp [edgeRadial]
  have hconst : ∀ u ∈ Icc s 1, φ u = edgeLevel a b x := fun u hu => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    have l1 := antitoneOn_edgeLevel ha ha' hb hb' hx hu' (right_mem_Icc.2 zero_le_one) hu.2
    have l2 := antitoneOn_edgeLevel ha ha' hb hb' hx hs hu' hu.1
    simp only [h1] at l1
    simp only [hφ]
    linarith
  set u := (s + 1) / 2 with hu
  have huI : u ∈ Ioo s 1 := ⟨by linarith, by linarith⟩
  have huI' : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], huI.2.le⟩
  set y := edgeMiddle (x 2) + u • edgeRadial x with hy
  have hlev : edgeLevel a b y = edgeLevel a b x := hconst u (Ioo_subset_Icc_self huI)
  have hyQ : y ∈ edgeDomain a b := segment_subset_edgeDomain ha ha' hb hb' hx huI'
  have hneg := (fderiv_edgeLevel_edgeRadial ha ha' hb hb' hyQ.1 hyQ.2.1).2
    ⟨hyQ.2.2.2, by rw [hlev]; exact hlt⟩
  have hd : HasDerivAt φ (fderiv ℝ (edgeLevel a b) y (edgeRadial x)) u :=
    ((contDiff_edgeLevel ha ha' hb hb').differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (((hasDerivAt_id u).smul_const (edgeRadial x)).const_add _ |>.congr_deriv (one_smul ℝ _))
  have h0 : fderiv ℝ (edgeLevel a b) y (edgeRadial x) = 0 :=
    hd.unique ((hasDerivAt_const u (edgeLevel a b x)).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds huI.1 huI.2) hconst))
  have hyr : edgeRadial y = u • edgeRadial x := by
    rw [edgeRadial, hy, (segment_edgeMiddle_apply x u).2.2, add_sub_cancel_left]
  rw [hyr, map_smul, smul_eq_mul, h0, mul_zero] at hneg
  exact lt_irrefl _ hneg

end Canon.Smoothing

end
