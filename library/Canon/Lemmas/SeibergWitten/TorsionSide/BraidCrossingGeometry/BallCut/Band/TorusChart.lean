/-
A solid torus less a point of its core as space less a circle around the axis.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.BallSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Toroidal coordinates with the origin and infinity on the core

For `c ^ 2 + s ^ 2 = 1`, `0 < s`, the open solid torus less the point of the core at angle `2 h`,
`c + s i = exp (i h)`, is `ℝ × ℂ` less the circle `x = -c`, `‖v‖ = s`, by an algebraic map which
commutes with the rotations about the core, sends the core point of angle `0` to the origin and in
which the exchange of the two core points is the inversion.  It is the lift of a Moebius map of
the disc to the half plane.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.torusChart`: the map.

## Main results

* `SeibergWitten.TorsionSide.BallCut.invertBall_torusChartMap`: the exchange of the two points.
* `SeibergWitten.TorsionSide.BallCut.complex_torusChartMap`: the Moebius map of the disc.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

/-- The radius `√(1 + ‖v‖ ^ 2)`. -/
def coreRadius (v : ℂ) : ℝ :=
  √(1 + ‖v‖ ^ 2)

theorem coreRadius_sq (v : ℂ) : coreRadius v ^ 2 = 1 + ‖v‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_coreRadius (v : ℂ) : 1 ≤ coreRadius v :=
  Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖v‖])

theorem contDiff_coreRadius : ContDiff ℝ ∞ coreRadius :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => by positivity

variable (c s : ℝ)

/-- The denominator: zero at the core point of angle `2 h` alone. -/
def torusChartDen (q : Circle × ℂ) : ℝ :=
  coreRadius q.2 - ((q.1 : ℂ).re * (c ^ 2 - s ^ 2) + (q.1 : ℂ).im * (2 * c * s))

/-- The map. -/
def torusChartMap (q : Circle × ℂ) : ℝ × ℂ :=
  ((c * (q.1 : ℂ).re + s * (q.1 : ℂ).im - c * coreRadius q.2) / torusChartDen c s q,
    (s / torusChartDen c s q) • q.2)

/-- Half the sum of the squares of the distances to the two points of the missing circle in a
half plane. -/
def torusChartSum (X : ℝ × ℂ) : ℝ :=
  (sizeSq X + 1) / 2 + c * X.1

/-- The product of the squares of the two distances: zero on the missing circle alone. -/
def torusChartDisc (X : ℝ × ℂ) : ℝ :=
  torusChartSum c X ^ 2 - s ^ 2 * ‖X.2‖ ^ 2

/-- The point of the plane under the circle coordinate of the inverse. -/
def torusChartAngle (X : ℝ × ℂ) : ℂ :=
  let D := s ^ 2 / √(torusChartDisc c s X)
  let A := X.1 * D + c * (D * torusChartSum c X / s ^ 2)
  let B := (sizeSq X - 1) * D / (2 * s)
  ⟨A * c - B * s, B * c + A * s⟩

/-- The inverse. -/
def torusChartInv (X : ℝ × ℂ) : Circle × ℂ :=
  (Circle.exp (torusChartAngle c s X).arg, ((s ^ 2 / √(torusChartDisc c s X)) / s) • X.2)

variable {c s}

theorem re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := a.normSq_coe
  rw [Complex.normSq_apply] at h
  linarith

/-- The denominator is positive but at one point of the core. -/
theorem torusChartDen_eq_zero_iff (hcs : c ^ 2 + s ^ 2 = 1) (q : Circle × ℂ) :
    0 ≤ torusChartDen c s q ∧ (torusChartDen c s q = 0 ↔
      q.2 = 0 ∧ (q.1 : ℂ) = ⟨c ^ 2 - s ^ 2, 2 * c * s⟩) := by
  have ha := re_sq_add_im_sq q.1
  have hR := one_le_coreRadius q.2
  have hb : (c ^ 2 - s ^ 2) ^ 2 + (2 * c * s) ^ 2 = 1 := by
    linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
  set x := (q.1 : ℂ).re
  set y := (q.1 : ℂ).im
  set C := c ^ 2 - s ^ 2
  set S := 2 * c * s
  have h1 : x * C + y * S ≤ 1 := by nlinarith [sq_nonneg (x - C), sq_nonneg (y - S)]
  refine ⟨by simp only [torusChartDen]; linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [torusChartDen] at h
    have hR1 : coreRadius q.2 = 1 := by linarith
    have hv : q.2 = 0 := by
      have := coreRadius_sq q.2
      rw [hR1] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    refine ⟨hv, Complex.ext ?_ ?_⟩ <;> nlinarith [sq_nonneg (x - C), sq_nonneg (y - S)]
  · obtain ⟨hv, hq⟩ := h
    have hx : x = C := congrArg Complex.re hq
    have hy : y = S := congrArg Complex.im hq
    show coreRadius q.2 - (x * C + y * S) = 0
    rw [hv, coreRadius, norm_zero, hx, hy]
    norm_num
    linarith

/-- The sum dominates and the missing circle is where the disc vanishes. -/
theorem torusChartDisc_eq_zero_iff (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) (X : ℝ × ℂ) :
    0 ≤ torusChartSum c X ∧ 0 ≤ torusChartDisc c s X ∧
      (torusChartDisc c s X = 0 ↔ X.1 = -c ∧ ‖X.2‖ = s) := by
  have hP : 2 * (torusChartSum c X - s * ‖X.2‖) = (X.1 + c) ^ 2 + (‖X.2‖ - s) ^ 2 := by
    simp only [torusChartSum, sizeSq]
    linear_combination -hcs
  have h0 : 0 ≤ torusChartSum c X - s * ‖X.2‖ := by
    nlinarith [sq_nonneg (X.1 + c), sq_nonneg (‖X.2‖ - s)]
  have hy : 0 ≤ s * ‖X.2‖ := mul_nonneg hs.le (norm_nonneg _)
  have hfac : torusChartDisc c s X =
      (torusChartSum c X - s * ‖X.2‖) * (torusChartSum c X + s * ‖X.2‖) := by
    rw [torusChartDisc]
    ring
  refine ⟨by linarith, hfac ▸ mul_nonneg h0 (by linarith), ?_⟩
  rw [hfac]
  constructor
  · intro h
    have h' : torusChartSum c X - s * ‖X.2‖ = 0 := by
      rcases mul_eq_zero.1 h with e | e
      · exact e
      · linarith
    rw [h', mul_zero] at hP
    constructor <;> nlinarith [sq_nonneg (X.1 + c), sq_nonneg (‖X.2‖ - s)]
  · rintro ⟨h1, h2⟩
    rw [h1, h2, neg_add_cancel, sub_self] at hP
    rw [show torusChartSum c X - s * ‖X.2‖ = 0 by rw [h2]; linarith, zero_mul]

/-- The identities of the map. -/
theorem torusChartMap_identities (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {q : Circle × ℂ}
    (hq : 0 < torusChartDen c s q) :
    sizeSq (torusChartMap c s q) * torusChartDen c s q = coreRadius q.2 - (q.1 : ℂ).re ∧
      torusChartSum c (torusChartMap c s q) * torusChartDen c s q = s ^ 2 * coreRadius q.2 ∧
      torusChartDisc c s (torusChartMap c s q) = (s ^ 2 / torusChartDen c s q) ^ 2 := by
  have ha := re_sq_add_im_sq q.1
  have hR := coreRadius_sq q.2
  set D := torusChartDen c s q with hD
  set x := (q.1 : ℂ).re
  set y := (q.1 : ℂ).im
  set R := coreRadius q.2
  have hDe : D = R - (x * (c ^ 2 - s ^ 2) + y * (2 * c * s)) := rfl
  have hsd : 0 < s / D := div_pos hs hq
  have hX : sizeSq (torusChartMap c s q) =
      ((c * x + s * y - c * R) / D) ^ 2 + (s / D) ^ 2 * ‖q.2‖ ^ 2 := by
    rw [sizeSq, torusChartMap, norm_smul, Real.norm_of_nonneg hsd.le, mul_pow]
  have hN : sizeSq (torusChartMap c s q) * D = R - x := by
    rw [hX, add_mul, div_pow, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_eq_iff (by positivity), hDe]
    linear_combination
      ((R - (x * (c ^ 2 - s ^ 2) + y * (2 * c * s))) * (R ^ 2 - R * x)) * hcs +
      ((R - (x * (c ^ 2 - s ^ 2) + y * (2 * c * s))) * s ^ 2) * ha -
      ((R - (x * (c ^ 2 - s ^ 2) + y * (2 * c * s))) * s ^ 2) * hR
  have hP : torusChartSum c (torusChartMap c s q) * D = s ^ 2 * R := by
    have h1 : (torusChartMap c s q).1 * D = c * x + s * y - c * R := by
      rw [torusChartMap]
      exact div_mul_cancel₀ _ hq.ne'
    rw [torusChartSum]
    linear_combination (1 / 2 : ℝ) * hN + c * h1 + (1 / 2 : ℝ) * hDe + (x / 2 - R) * hcs
  refine ⟨hN, hP, ?_⟩
  rw [torusChartDisc, show (torusChartMap c s q).2 = (s / D) • q.2 from rfl, norm_smul,
    Real.norm_of_nonneg hsd.le]
  field_simp
  linear_combination (torusChartSum c (torusChartMap c s q) * D + s ^ 2 * R) * hP + s ^ 4 * hR

private theorem torusChartAngle_norm (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {X : ℝ × ℂ}
    (hX : 0 < torusChartDisc c s X) : ‖torusChartAngle c s X‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, one_pow,
    Complex.normSq_apply, torusChartAngle]
  have hr := Real.sq_sqrt hX.le
  have hrpos := Real.sqrt_pos.2 hX
  set r := √(torusChartDisc c s X)
  set P := torusChartSum c X with hP
  have hrP : r ^ 2 = P ^ 2 - s ^ 2 * ‖X.2‖ ^ 2 := hr
  have hPe : P = (X.1 ^ 2 + ‖X.2‖ ^ 2 + 1) / 2 + c * X.1 := rfl
  simp only [sizeSq]
  field_simp
  grind

/-- The left inverse. -/
theorem torusChartInv_torusChartMap (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {q : Circle × ℂ}
    (hq : 0 < torusChartDen c s q) : torusChartInv c s (torusChartMap c s q) = q := by
  obtain ⟨hN, hP, hd⟩ := torusChartMap_identities hs hcs hq
  set D := torusChartDen c s q with hD
  have hroot : s ^ 2 / √(torusChartDisc c s (torusChartMap c s q)) = D := by
    rw [hd, Real.sqrt_sq (by positivity), div_div_cancel₀ (by positivity)]
  refine Prod.ext ?_ ?_
  · have hangle : torusChartAngle c s (torusChartMap c s q) = (q.1 : ℂ) := by
      have h1 : (torusChartMap c s q).1 * D =
          c * (q.1 : ℂ).re + s * (q.1 : ℂ).im - c * coreRadius q.2 := by
        rw [torusChartMap]
        exact div_mul_cancel₀ _ hq.ne'
      have hA : (torusChartMap c s q).1 * D + c * (D * torusChartSum c (torusChartMap c s q) /
          s ^ 2) = c * (q.1 : ℂ).re + s * (q.1 : ℂ).im := by
        rw [mul_comm D, hP, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne'), h1]
        ring
      have hB : (sizeSq (torusChartMap c s q) - 1) * D / (2 * s) =
          c * (q.1 : ℂ).im - s * (q.1 : ℂ).re := by
        rw [sub_mul, hN, one_mul, hD, torusChartDen, div_eq_iff (by positivity)]
        linear_combination ((q.1 : ℂ).re) * hcs
      simp only [torusChartAngle, hroot, hA, hB]
      refine Complex.ext ?_ ?_
      · show _ = (q.1 : ℂ).re
        linear_combination (q.1 : ℂ).re * hcs
      · show _ = (q.1 : ℂ).im
        linear_combination (q.1 : ℂ).im * hcs
    show Circle.exp (torusChartAngle c s (torusChartMap c s q)).arg = q.1
    rw [hangle]
    exact Circle.exp_arg q.1
  · show (s ^ 2 / √(torusChartDisc c s (torusChartMap c s q)) / s) • (s / D) • q.2 = q.2
    rw [hroot, smul_smul, div_mul_div_cancel₀' hq.ne', div_self hs.ne', one_smul]

/-- The right inverse. -/
theorem torusChartMap_torusChartInv (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {X : ℝ × ℂ}
    (hX : 0 < torusChartDisc c s X) :
    0 < torusChartDen c s (torusChartInv c s X) ∧
      torusChartMap c s (torusChartInv c s X) = X := by
  have hr := Real.sqrt_pos.2 hX
  set D := s ^ 2 / √(torusChartDisc c s X) with hDdef
  set P := torusChartSum c X with hPdef
  have hD : 0 < D := by positivity
  have hP0 : 0 ≤ P := (torusChartDisc_eq_zero_iff hs hcs X).1
  have hn := torusChartAngle_norm hs hcs hX
  have ha : ((torusChartInv c s X).1 : ℂ) = torusChartAngle c s X := by
    show (Circle.exp (torusChartAngle c s X).arg : ℂ) = _
    rw [Circle.coe_exp]
    simpa [hn] using Complex.norm_mul_exp_arg_mul_I (torusChartAngle c s X)
  have hR : coreRadius (torusChartInv c s X).2 = D * P / s ^ 2 := by
    rw [coreRadius, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    show 1 + ‖(D / s) • X.2‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h2 := Real.sq_sqrt hX.le
    rw [torusChartDisc] at h2
    rw [hDdef]
    field_simp
    rw [torusChartDisc]
    linear_combination h2
  have hA : c * ((torusChartInv c s X).1 : ℂ).re + s * ((torusChartInv c s X).1 : ℂ).im =
      X.1 * D + c * (D * P / s ^ 2) := by
    rw [ha, torusChartAngle]
    linear_combination (X.1 * D + c * (D * P / s ^ 2)) * hcs
  have hden : torusChartDen c s (torusChartInv c s X) = D := by
    rw [torusChartDen, hR, ha, torusChartAngle]
    simp only [← hDdef, ← hPdef]
    have hPe : P = (sizeSq X + 1) / 2 + c * X.1 := rfl
    rw [hPe]
    field_simp
    grind
  refine ⟨hden.symm ▸ hD, Prod.ext ?_ ?_⟩
  · show (c * _ + s * _ - c * coreRadius _) / torusChartDen c s _ = X.1
    rw [hA, hR, hden, add_sub_cancel_right, mul_div_cancel_right₀ _ hD.ne']
  · show (s / torusChartDen c s _) • (D / s) • X.2 = X.2
    rw [hden, smul_smul, div_mul_div_cancel₀' hs.ne', div_self hD.ne', one_smul]

variable (c s) in
theorem continuous_torusChartDen : Continuous (torusChartDen c s) :=
  (contDiff_coreRadius.continuous.comp continuous_snd).sub
    ((((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))).mul
      continuous_const).add ((Complex.continuous_im.comp
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const))

variable (c s) in
theorem contDiff_torusChartDisc : ContDiff ℝ ∞ (torusChartDisc c s) :=
  (((((contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)).add
    contDiff_const).div_const 2).add (contDiff_const.mul contDiff_fst)).pow 2 |>.sub
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))

/-- **The solid torus less a point of its core as space less a circle around the axis.** -/
def torusChart (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) :
    PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) (Circle × ℂ) (ℝ × ℂ) ∞ where
  toFun := torusChartMap c s
  invFun := torusChartInv c s
  source := {q | 0 < torusChartDen c s q}
  target := {X | 0 < torusChartDisc c s X}
  map_source' q hq := by
    show 0 < torusChartDisc c s _
    rw [(torusChartMap_identities hs hcs hq).2.2]
    have : 0 < torusChartDen c s q := hq
    positivity
  map_target' X hX := (torusChartMap_torusChartInv hs hcs hX).1
  left_inv' q hq := torusChartInv_torusChartMap hs hcs hq
  right_inv' X hX := (torusChartMap_torusChartInv hs hcs hX).2
  open_source := isOpen_lt continuous_const (continuous_torusChartDen c s)
  open_target := isOpen_lt continuous_const (contDiff_torusChartDisc c s).continuous
  contMDiffOn_toFun q hq := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
        (((c * p.1.re + s * p.1.im - c * coreRadius p.2) /
          (coreRadius p.2 - (p.1.re * (c ^ 2 - s ^ 2) + p.1.im * (2 * c * s))),
        (s / (coreRadius p.2 - (p.1.re * (c ^ 2 - s ^ 2) + p.1.im * (2 * c * s)))) • p.2) :
          ℝ × ℂ)) ((q.1 : ℂ), q.2) := by
      have hre : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
      have him : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
      have hR : ContDiff ℝ ∞ fun p : ℂ × ℂ => coreRadius p.2 :=
        contDiff_coreRadius.comp contDiff_snd
      have hD := (hR.sub ((hre.mul (contDiff_const (c := c ^ 2 - s ^ 2))).add
        (him.mul (contDiff_const (c := 2 * c * s))))).contDiffAt (x := ((q.1 : ℂ), q.2))
      have hne : coreRadius q.2 - ((q.1 : ℂ).re * (c ^ 2 - s ^ 2) +
          (q.1 : ℂ).im * (2 * c * s)) ≠ 0 := ne_of_gt hq
      exact ((((contDiff_const.mul hre).add (contDiff_const.mul him)).sub
        (contDiff_const.mul hR)).contDiffAt.div hD hne).prodMk
          ((contDiffAt_const.div hD hne).smul contDiffAt_snd)
    have hfst : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ (Prod.fst : Circle × ℂ → Circle) :=
      contMDiff_fst
    have hsnd : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (Prod.snd : Circle × ℂ → ℂ) :=
      contMDiff_snd
    exact h.contMDiffAt.comp q ((contMDiff_coe_sphere.comp hfst).prodMk_space hsnd).contMDiffAt
  contMDiffOn_invFun X hX := by
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_)
    · let U : TopologicalSpace.Opens (ℝ × ℂ) :=
        ⟨{X | 0 < torusChartDisc c s X}, isOpen_lt continuous_const
          (contDiff_torusChartDisc c s).continuous⟩
      have hs' : ∀ u : U, torusChartAngle c s u ∈ sphere (0 : ℂ) 1 := fun u =>
        mem_sphere_zero_iff_norm.2 (torusChartAngle_norm hs hcs u.2)
      have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ fun u : U => torusChartAngle c s u := by
        intro u
        refine (contMDiffAt_subtype_iff (f := torusChartAngle c s) (x := u)).2 ?_
        refine ContDiffAt.contMDiffAt ?_
        have hr : ContDiffAt ℝ ∞ (fun X => s ^ 2 / √(torusChartDisc c s X)) (u : ℝ × ℂ) :=
          contDiffAt_const.div ((contDiff_torusChartDisc c s).contDiffAt.sqrt (ne_of_gt u.2))
            (Real.sqrt_pos.2 u.2).ne'
        have hN : ContDiff ℝ ∞ (sizeSq : ℝ × ℂ → ℝ) :=
          (contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)
        have hP : ContDiff ℝ ∞ (torusChartSum c) :=
          ((hN.add (contDiff_const (c := (1 : ℝ)))).div_const 2).add
            ((contDiff_const (c := c)).mul contDiff_fst)
        have hA : ContDiffAt ℝ ∞ (fun X : ℝ × ℂ => X.1 * (s ^ 2 / √(torusChartDisc c s X)) +
            c * (s ^ 2 / √(torusChartDisc c s X) * torusChartSum c X / s ^ 2)) (u : ℝ × ℂ) :=
          (contDiffAt_fst.mul hr).add
            (contDiffAt_const.mul ((hr.mul hP.contDiffAt).div_const (s ^ 2)))
        have hB : ContDiffAt ℝ ∞ (fun X : ℝ × ℂ =>
            (sizeSq X - 1) * (s ^ 2 / √(torusChartDisc c s X)) / (2 * s)) (u : ℝ × ℂ) :=
          ((hN.contDiffAt.sub contDiffAt_const).mul hr).div_const (2 * s)
        exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (u : ℝ × ℂ)
          (((hA.mul contDiffAt_const).sub (hB.mul contDiffAt_const)).prodMk
            ((hB.mul contDiffAt_const).add (hA.mul contDiffAt_const)))
      have h' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 1) ∞ fun u : U => (torusChartInv c s u).1 := by
        refine (hsm.codRestrict_sphere hs').congr fun u => Subtype.ext ?_
        show (Circle.exp (torusChartAngle c s u).arg : ℂ) = torusChartAngle c s u
        rw [Circle.coe_exp]
        simpa [mem_sphere_zero_iff_norm.1 (hs' u)] using
          Complex.norm_mul_exp_arg_mul_I (torusChartAngle c s u)
      exact (contMDiffAt_subtype_iff (U := U) (f := fun Y => (torusChartInv c s Y).1)
        (x := ⟨X, hX⟩)).1 (h' ⟨X, hX⟩)
    · refine ContDiffAt.contMDiffAt ?_
      exact ((contDiffAt_const.div ((contDiff_torusChartDisc c s).contDiffAt.sqrt (ne_of_gt hX))
        (Real.sqrt_pos.2 hX).ne').div_const s).smul contDiffAt_snd

/-- **The exchange of the two core points is the inversion.** -/
theorem invertBall_torusChartMap (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {q : Circle × ℂ}
    (hq : 0 < torusChartDen c s q) {a : Circle} (ha : (a : ℂ) * ⟨c ^ 2 - s ^ 2, 2 * c * s⟩ = q.1)
    (hq' : 0 < torusChartDen (-c) s (a, q.2)) :
    invertBall (torusChartMap c s q) = torusChartMap (-c) s (a, q.2) := by
  obtain ⟨hN, -, -⟩ := torusChartMap_identities hs hcs hq
  have hre : (q.1 : ℂ).re = (a : ℂ).re * (c ^ 2 - s ^ 2) - (a : ℂ).im * (2 * c * s) := by
    rw [← ha, Complex.mul_re]
  have him : (q.1 : ℂ).im = (a : ℂ).re * (2 * c * s) + (a : ℂ).im * (c ^ 2 - s ^ 2) := by
    rw [← ha, Complex.mul_im]
  have hden : torusChartDen (-c) s (a, q.2) = coreRadius q.2 - (q.1 : ℂ).re := by
    rw [torusChartDen, hre]
    ring
  rw [hden] at hq'
  have hN0 : sizeSq (torusChartMap c s q) ≠ 0 := fun h => by
    rw [h, zero_mul] at hN
    linarith
  have hinv : (sizeSq (torusChartMap c s q))⁻¹ =
      torusChartDen c s q / (coreRadius q.2 - (q.1 : ℂ).re) := by
    rw [← hN, ← div_div, div_eq_mul_inv]
    field_simp
  rw [invertBall, hinv]
  refine Prod.ext ?_ ?_
  · show _ * -((c * _ + s * _ - c * _) / torusChartDen c s q) = _ / torusChartDen (-c) s (a, q.2)
    have hnum : c * (q.1 : ℂ).re + s * (q.1 : ℂ).im = c * (a : ℂ).re - s * (a : ℂ).im := by
      rw [hre, him]
      linear_combination (c * (a : ℂ).re - s * (a : ℂ).im) * hcs
    rw [hden, hnum]
    field_simp
    ring
  · show _ • (s / torusChartDen c s q) • q.2 = (s / torusChartDen (-c) s (a, q.2)) • q.2
    rw [hden, smul_smul]
    congr 1
    field_simp

/-- **The Moebius map of the disc**: in the half plane of `x` and `‖v‖` it is
`u ↦ (u - 1) / (w - conj w * u)` of the disc coordinate `u = (√(1 + ‖v‖ ^ 2) - ‖v‖) a`, with
`w = c + s i`. -/
theorem complex_torusChartMap (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) {q : Circle × ℂ}
    (hq : 0 < torusChartDen c s q) :
    (⟨(torusChartMap c s q).1, ‖(torusChartMap c s q).2‖⟩ : ℂ) *
        ((⟨c, s⟩ : ℂ) - ⟨c, -s⟩ * ((coreRadius q.2 - ‖q.2‖ : ℝ) * q.1)) =
      (coreRadius q.2 - ‖q.2‖ : ℝ) * q.1 - 1 := by
  have ha := re_sq_add_im_sq q.1
  have hR := coreRadius_sq q.2
  have hD : torusChartDen c s q = coreRadius q.2 -
      ((q.1 : ℂ).re * (c ^ 2 - s ^ 2) + (q.1 : ℂ).im * (2 * c * s)) := rfl
  have hv : ‖(torusChartMap c s q).2‖ = s / torusChartDen c s q * ‖q.2‖ := by
    rw [torusChartMap, norm_smul, Real.norm_of_nonneg (div_pos hs hq).le]
  rw [hv]
  refine Complex.ext ?_ ?_ <;>
  · simp only [torusChartMap, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    field_simp
    grind

end SeibergWitten.TorsionSide.BallCut

end
