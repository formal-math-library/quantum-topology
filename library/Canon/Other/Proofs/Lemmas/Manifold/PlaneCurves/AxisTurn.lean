import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StarCurve
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Circles with centres on an axis seen from a point of that axis

A circle with centre on the first axis is star-shaped about each point of the axis inside it.
Along this parameter its turn about the centre increases strictly, and its distance from the
point is a monotone function of the cosine of the angle.

## Main definitions

* `planeAngle x`: the angle of `x` in turns, in `(0, 1]`.

## Main results

* `strictMonoOn_planeAngle_rayRadius`: the turn about the centre increases;
* `strictMonoOn_planeAngle_neg_rayRadius`: the same on the period about the other end;
* `rayRadius_axis_le`: two radius functions cross at one height of the cosine.
-/

noncomputable section

open Set Function Metric Filter Topology
open Complex (orthonormalBasisOneI)
open scoped Manifold ContDiff RealInnerProductSpace Real

namespace Canon

/-- The angle of a point of the plane in turns, in `(0, 1]`. -/
def planeAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-(orthonormalBasisOneI.repr.symm x)).arg / (2 * π) + 1 / 2

/-- The complex number of a point given by polar coordinates. -/
theorem repr_symm_turnPolar (t r : ℝ) :
    orthonormalBasisOneI.repr.symm (turnPolar (t, r)) =
      ⟨r * Real.cos (2 * π * t), r * Real.sin (2 * π * t)⟩ := by
  rw [turnPolar, LinearIsometryEquiv.symm_apply_apply]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- Points of the axis add as their coordinates. -/
theorem turnPolar_sub_turnPolar (t a b : ℝ) :
    turnPolar (t, a) - turnPolar (t, b) = turnPolar (t, a - b) := by
  rw [turnPolar_smul t a, turnPolar_smul t b, turnPolar_smul t (a - b), sub_smul]

/-- Half a turn is a change of sign. -/
theorem turnPolar_add_half (t r : ℝ) : turnPolar (t + 1 / 2, r) = -turnPolar (t, r) := by
  apply orthonormalBasisOneI.repr.symm.injective
  rw [map_neg, repr_symm_turnPolar, repr_symm_turnPolar,
    show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, Real.cos_add_pi, Real.sin_add_pi]
  apply Complex.ext <;> simp

/-- A point is given by its turn and length. -/
theorem turnPolar_planeAngle (x : EuclideanSpace ℝ (Fin 2)) :
    turnPolar (planeAngle x, ‖x‖) = x := by
  set w := orthonormalBasisOneI.repr.symm x
  have h1 : 2 * π * ((-w).arg / (2 * π) + 1 / 2) = (-w).arg + π := by field_simp
  have h2 : ‖x‖ = ‖-w‖ := by rw [norm_neg]; exact (LinearIsometryEquiv.norm_map _ x).symm
  simp only [turnPolar, planeAngle]
  rw [h1, h2]
  simp only [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.norm_mul_exp_arg_mul_I, mul_neg, mul_one, neg_neg]
  exact LinearIsometryEquiv.apply_symm_apply _ x

/-- The turn lies in one period. -/
theorem planeAngle_mem_Ioc (x : EuclideanSpace ℝ (Fin 2)) : planeAngle x ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := Complex.arg_mem_Ioc (-(orthonormalBasisOneI.repr.symm x))
  have hπ := Real.pi_pos
  have h3 : -(1 / 2) < (-(orthonormalBasisOneI.repr.symm x)).arg / (2 * π) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have h4 : (-(orthonormalBasisOneI.repr.symm x)).arg / (2 * π) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact ⟨by simp only [planeAngle]; linarith, by simp only [planeAngle]; linarith⟩

/-- The turn of a point given by polar coordinates. -/
theorem planeAngle_turnPolar {t r : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hr : 0 < r) :
    planeAngle (turnPolar (t, r)) = t := by
  have hn : ‖turnPolar (t, r)‖ = r := by rw [norm_turnPolar, abs_of_pos hr]
  obtain ⟨-, m, hm⟩ := turnPolar_eq (p := (t, r))
    (q := (planeAngle (turnPolar (t, r)), ‖turnPolar (t, r)‖)) hr (hn.symm ▸ hr)
    (turnPolar_planeAngle _).symm
  have h := planeAngle_mem_Ioc (turnPolar (t, r))
  have h0 : (m : ℝ) < 1 ∧ -1 < (m : ℝ) := by
    simp only at hm
    constructor <;> linarith [h.1, h.2, ht.1, ht.2]
  have : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast h0.1
    have h2 : (-1 : ℤ) < m := by exact_mod_cast h0.2
    omega
  simpa [this] using hm

/-- The turn is smooth off the positive half of the axis. -/
theorem differentiableAt_planeAngle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (h1 : planeAngle x < 1) : DifferentiableAt ℝ planeAngle x := by
  have hs : -(orthonormalBasisOneI.repr.symm x) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => h1.ne ?_,
      neg_ne_zero.2 ((map_ne_zero_iff _ (LinearIsometryEquiv.injective _)).2 hx)⟩
    simp only [planeAngle, h]
    field_simp
    norm_num
  have harg : DifferentiableAt ℝ Complex.arg (-(orthonormalBasisOneI.repr.symm x)) := by
    rw [show Complex.arg = fun z => (Complex.log z).im from funext fun z => (Complex.log_im z).symm]
    exact Complex.imCLM.differentiableAt.comp _
      ((Complex.differentiableAt_log hs).restrictScalars ℝ)
  have hg : DifferentiableAt ℝ (fun y => -orthonormalBasisOneI.repr.symm y) x :=
    orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.differentiableAt.neg
  have hc : DifferentiableAt ℝ (fun y => (-orthonormalBasisOneI.repr.symm y).arg) x :=
    DifferentiableAt.comp x (g := Complex.arg) harg hg
  exact (hc.mul_const (2 * π)⁻¹).add_const (1 / 2)

variable {c τ ρ : ℝ}

/-- The radius function of a circle about a point of its axis depends on the cosine alone. -/
theorem rayRadius_axis (c τ ρ t : ℝ) :
    rayRadius (turnPolar (0, c)) (turnPolar (0, τ)) ρ t = (c - τ) * Real.cos (2 * π * t) +
      √(((c - τ) * Real.cos (2 * π * t)) ^ 2 + (ρ ^ 2 - (c - τ) ^ 2)) := by
  have hi : ⟪turnPolar (0, c - τ), turnPolar (t, 1)⟫ = (c - τ) * Real.cos (2 * π * t) := by
    rw [← orthonormalBasisOneI.repr.symm.inner_map_map, repr_symm_turnPolar, repr_symm_turnPolar,
      Complex.inner]
    simp
    ring
  rw [rayRadius, turnPolar_sub_turnPolar, hi, norm_turnPolar, sq_abs]

/-- Two radius functions about one point, of circles with centres on either side of it on the
axis, compare according to the cosine. -/
theorem rayRadius_axis_le {c' ρ' t t' : ℝ} (h : |c - τ| < ρ) (h' : |c' - τ| < ρ') (hc : τ < c)
    (hc' : c' < τ) (hcos : Real.cos (2 * π * t') ≤ Real.cos (2 * π * t))
    (hle : rayRadius (turnPolar (0, c)) (turnPolar (0, τ)) ρ t ≤
      rayRadius (turnPolar (0, c')) (turnPolar (0, τ)) ρ' t) :
    rayRadius (turnPolar (0, c)) (turnPolar (0, τ)) ρ t' ≤
      rayRadius (turnPolar (0, c')) (turnPolar (0, τ)) ρ' t' := by
  -- the radius of a circle is monotone in the cosine
  have key : ∀ {a A u v : ℝ}, 0 < A → 0 ≤ a → u ≤ v →
      a * u + √((a * u) ^ 2 + A) ≤ a * v + √((a * v) ^ 2 + A) := fun {a A u v} hA ha huv => by
    have hu : |a * u| < √((a * u) ^ 2 + A) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
    have hv : |a * v| < √((a * v) ^ 2 + A) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
    have hsu := Real.sq_sqrt (show (0 : ℝ) ≤ (a * u) ^ 2 + A by positivity)
    have hsv := Real.sq_sqrt (show (0 : ℝ) ≤ (a * v) ^ 2 + A by positivity)
    have hS : 0 < √((a * u) ^ 2 + A) + √((a * v) ^ 2 + A) := by
      linarith [abs_nonneg (a * u), abs_nonneg (a * v)]
    have hpos : 0 < √((a * u) ^ 2 + A) + √((a * v) ^ 2 + A) + (a * u + a * v) := by
      linarith [neg_abs_le (a * u), neg_abs_le (a * v)]
    have hprod : 0 ≤ (a * v + √((a * v) ^ 2 + A) - (a * u + √((a * u) ^ 2 + A))) *
        (√((a * u) ^ 2 + A) + √((a * v) ^ 2 + A)) := by
      have : (a * v + √((a * v) ^ 2 + A) - (a * u + √((a * u) ^ 2 + A))) *
          (√((a * u) ^ 2 + A) + √((a * v) ^ 2 + A)) = (a * v - a * u) *
            (√((a * u) ^ 2 + A) + √((a * v) ^ 2 + A) + (a * u + a * v)) := by
        linear_combination hsv - hsu
      rw [this]
      exact mul_nonneg (by nlinarith) hpos.le
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left hprod hS)
  have hA : 0 < ρ ^ 2 - (c - τ) ^ 2 := by nlinarith [abs_nonneg (c - τ), sq_abs (c - τ)]
  have hA' : 0 < ρ' ^ 2 - (c' - τ) ^ 2 := by nlinarith [abs_nonneg (c' - τ), sq_abs (c' - τ)]
  rw [rayRadius_axis, rayRadius_axis] at hle ⊢
  have h1 := key hA (sub_nonneg.2 hc.le) hcos
  have h2 := key hA' (sub_nonneg.2 hc'.le) (neg_le_neg hcos)
  rw [show (τ - c') * -Real.cos (2 * π * t) = (c' - τ) * Real.cos (2 * π * t) by ring,
    show (τ - c') * -Real.cos (2 * π * t') = (c' - τ) * Real.cos (2 * π * t') by ring] at h2
  linarith

/-- About the centre the turn of a circle increases strictly from `0` to `1`, is a half exactly
in the middle, and is differentiable. -/
theorem strictMonoOn_planeAngle_rayRadius (h : |c - τ| < ρ) :
    let x := fun t => starPoint (turnPolar (0, τ))
      (rayRadius (turnPolar (0, c)) (turnPolar (0, τ)) ρ) t - turnPolar (0, c)
    StrictMonoOn (fun t => planeAngle (x t)) (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, planeAngle (x t) ∈ Ioo (0 : ℝ) 1 ∧
        turnPolar (planeAngle (x t), ρ) = x t ∧ (planeAngle (x t) < 1 / 2 ↔ t < 1 / 2) ∧
        DifferentiableAt ℝ (fun t => planeAngle (x t)) t := by
  intro x
  set r := rayRadius (turnPolar (0, c)) (turnPolar (0, τ)) ρ with hr
  have hz : ‖turnPolar (0, c) - turnPolar (0, τ)‖ < ρ := by
    rwa [turnPolar_sub_turnPolar, norm_turnPolar]
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt h
  have hn : ∀ t, ‖x t‖ = ρ := norm_starPoint_rayRadius_sub hz
  have hrp : ∀ t, 0 < r t := rayRadius_pos hz
  have hx : ∀ t, orthonormalBasisOneI.repr.symm (x t) =
      ⟨τ - c + r t * Real.cos (2 * π * t), r t * Real.sin (2 * π * t)⟩ := fun t => by
    simp only [x, starPoint, map_sub, map_add, repr_symm_turnPolar]
    apply Complex.ext <;> simp [r, sub_add_eq_add_sub]
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, (t < 1 / 2 → 0 < Real.sin (2 * π * t)) ∧
      (1 / 2 < t → Real.sin (2 * π * t) < 0) := fun t ht => by
    refine ⟨fun h2 => Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
      (by nlinarith [Real.pi_pos]), fun h2 => ?_⟩
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, ht.2])
      (by nlinarith [Real.pi_pos])
  -- the sign of the turn
  have hsign : ∀ t ∈ Ioo (0 : ℝ) 1, planeAngle (x t) < 1 ∧
      (planeAngle (x t) < 1 / 2 ↔ t < 1 / 2) := by
    intro t ht
    have him : (-(orthonormalBasisOneI.repr.symm (x t))).im =
        -(r t * Real.sin (2 * π * t)) := by rw [hx]; rfl
    have hlt : planeAngle (x t) < 1 / 2 ↔ t < 1 / 2 := by
      simp only [planeAngle, add_lt_iff_neg_right, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π),
        zero_mul, Complex.arg_neg_iff, him, neg_lt_zero]
      refine ⟨fun hp => not_le.1 fun h2 => ?_, fun h2 => mul_pos (hrp t) ((hsin t ht).1 h2)⟩
      rcases h2.lt_or_eq with h2 | h2
      · nlinarith [(hsin t ht).2 h2, hrp t]
      · rw [← h2, show 2 * π * (1 / 2) = π by ring, Real.sin_pi, mul_zero] at hp
        exact lt_irrefl _ hp
    refine ⟨(planeAngle_mem_Ioc _).2.lt_of_ne fun h1 => ?_, hlt⟩
    have hpol := turnPolar_planeAngle (x t)
    rw [h1, hn, ← sub_add_cancel (1 : ℝ) 1, turnPolar_add_one, sub_self] at hpol
    have hre := congrArg orthonormalBasisOneI.repr.symm hpol
    rw [hx, repr_symm_turnPolar, Complex.ext_iff] at hre
    obtain ⟨hre, him'⟩ := hre
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one] at hre him'
    have ht2 : t = 1 / 2 := by
      rcases lt_trichotomy t (1 / 2) with h2 | h2 | h2
      · exact absurd him'.symm (mul_pos (hrp t) ((hsin t ht).1 h2)).ne'
      · exact h2
      · exact absurd him'.symm (mul_neg_of_pos_of_neg (hrp t) ((hsin t ht).2 h2)).ne
    rw [ht2, show 2 * π * (1 / 2) = π by ring, Real.cos_pi, mul_neg, mul_one] at hre
    rw [ht2] at *
    linarith [hrp (1 / 2), neg_abs_le (c - τ)]
  have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, planeAngle (x t) ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨(planeAngle_mem_Ioc _).1, (hsign t ht).1⟩
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (fun t => planeAngle (x t)) t := fun t ht =>
    (differentiableAt_planeAngle (fun h0 => hρ.ne (by rw [← hn t, h0, norm_zero]))
      (hsign t ht).1).comp t (((contDiff_const.add (contDiff_turnPolar.comp
        (contDiff_id.prodMk (contDiff_rayRadius hz)))).sub contDiff_const).differentiable
          (by simp) t)
  have hrec : ∀ t, turnPolar (planeAngle (x t), ρ) = x t := fun t => by
    conv_rhs => rw [← turnPolar_planeAngle (x t), hn t]
  have hinj : InjOn (fun t => planeAngle (x t)) (Ioo 0 1) := fun s hs t ht hst => by
    have h1 : x s = x t := by rw [← hrec s, ← hrec t,
      show planeAngle (x s) = planeAngle (x t) from hst]
    obtain ⟨-, m, hm⟩ := turnPolar_eq (p := (s, r s)) (q := (t, r t)) (hrp s) (hrp t)
      (add_left_cancel (sub_left_injective h1))
    simp only at hm
    have h2 : m < 1 ∧ -1 < m := by
      constructor
      · exact_mod_cast (show (m : ℝ) < 1 by linarith [hs.1, ht.2])
      · exact_mod_cast (show (-1 : ℝ) < m by linarith [hs.2, ht.1])
    obtain rfl : m = 0 := by omega
    simpa using hm.symm
  refine ⟨(ContinuousOn.strictMonoOn_of_injOn_Ioo zero_lt_one
    (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) hinj).resolve_right fun hanti => ?_,
    fun t ht => ⟨hmem t ht, hrec t, (hsign t ht).2, hdiff t ht⟩⟩
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have := hanti h14 h34 (by norm_num)
  simp only at this
  linarith [(hsign _ h14).2.2 (by norm_num),
    not_lt.1 ((hsign _ h34).2.not.2 (by norm_num))]

/-- Seen backwards from the centre the turn increases strictly over the middle period, and is less
than a half exactly on its negative part. -/
theorem strictMonoOn_planeAngle_neg_rayRadius (h : |c - τ| < ρ) :
    let x := fun t => turnPolar (0, c) - starPoint (turnPolar (0, τ))
      (rayRadius (turnPolar (0, c)) (turnPolar (0, τ)) ρ) t
    StrictMonoOn (fun t => planeAngle (x t)) (Ioo (-(1 / 2)) (1 / 2)) ∧
      ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), planeAngle (x t) ∈ Ioo (0 : ℝ) 1 ∧
        turnPolar (planeAngle (x t), ρ) = x t ∧ (planeAngle (x t) < 1 / 2 ↔ t < 0) ∧
        DifferentiableAt ℝ (fun t => planeAngle (x t)) t := by
  intro x
  obtain ⟨hm, hp⟩ := strictMonoOn_planeAngle_rayRadius (c := -c) (τ := -τ)
    (by rwa [← abs_neg, show -(-c - -τ) = c - τ by ring])
  set y := fun t => starPoint (turnPolar (0, -τ))
    (rayRadius (turnPolar (0, -c)) (turnPolar (0, -τ)) ρ) t - turnPolar (0, -c) with hy
  have hxy : ∀ t, x t = y (t + 1 / 2) := fun t => by
    have hn : ∀ a : ℝ, turnPolar (0, -a) = -turnPolar (0, a) := fun a => by
      rw [turnPolar_smul, turnPolar_smul 0 a, neg_smul]
    have hr : rayRadius (turnPolar (0, -c)) (turnPolar (0, -τ)) ρ (t + 1 / 2) =
        rayRadius (turnPolar (0, c)) (turnPolar (0, τ)) ρ t := by
      rw [rayRadius_axis, rayRadius_axis,
        show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, Real.cos_add_pi]
      ring_nf
    simp only [x, hy, starPoint]
    rw [hr, turnPolar_add_half, hn, hn]
    abel
  have hsub : ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), t + 1 / 2 ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun s hs t ht hst => ?_, fun t ht => ?_⟩
  · simpa only [hxy] using hm (hsub s hs) (hsub t ht) (by linarith)
  · obtain ⟨h1, h2, h3, h4⟩ := hp _ (hsub t ht)
    refine ⟨by rw [hxy]; exact h1, by rw [hxy]; exact h2,
      by rw [hxy]; exact h3.trans ⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
    rw [show (fun t => planeAngle (x t)) = fun t => planeAngle (y (t + 1 / 2)) from
      funext fun t => by rw [hxy]]
    exact DifferentiableAt.comp t (g := fun t => planeAngle (y t)) (f := fun t => t + 1 / 2) h4
      (differentiableAt_id.add_const _)

end Canon

end
