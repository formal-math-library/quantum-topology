/-
A bent chart of ℂ × ℝ whose unit disc meets the axis in two points.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A bent chart

In the plane of `x = re z` and `t` the points off the half-line `x ≤ 0`, `t = 0` have the
coordinates `p > 0` and `v` with `x = p (1 - v²)` and `t = - 2 p v`.  Both `v = 1` and `v = -1` give
a half of the line `x = 0`.  With `y = im z` as third coordinate this is a chart of an open part of
`ℂ × ℝ` onto `ℂ × ℝ` that takes a half of the axis `z = 0` to the axis, and the other half to a line
through the unit disc.  The unit circle of the chart goes around both halves and is null-homotopic
off the axis.

## Main definition

* `BranchedCover.bentChart`: the chart.

## Main results

* `BranchedCover.fst_eq_zero_of_bentChart`: the axis of the chart lies in the axis.
* `BranchedCover.exists_bentChart_loop`: its unit circle is null-homotopic off the axis.
-/

open Set

noncomputable section

namespace BranchedCover

/-- Twice the first coordinate of the bent chart: `x + √(x² + t²)`. -/
def bentRadius (q : ℂ × ℝ) : ℝ := q.1.re + √(q.1.re ^ 2 + q.2 ^ 2)

theorem continuous_bentRadius : Continuous bentRadius := by
  unfold bentRadius
  fun_prop

theorem bentRadius_eq (P v y : ℝ) (hP : 0 < P) :
    bentRadius (⟨P * (1 - v ^ 2), y⟩, -(2 * P * v)) = 2 * P := by
  have h : (P * (1 - v ^ 2)) ^ 2 + (-(2 * P * v)) ^ 2 = (P * (1 + v ^ 2)) ^ 2 := by ring
  show P * (1 - v ^ 2) + √((P * (1 - v ^ 2)) ^ 2 + (-(2 * P * v)) ^ 2) = 2 * P
  rw [h, Real.sqrt_sq (by positivity)]
  ring

theorem bentRadius_sq (q : ℂ × ℝ) :
    bentRadius q ^ 2 - q.2 ^ 2 = 2 * q.1.re * bentRadius q := by
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg q.1.re) (sq_nonneg q.2))
  unfold bentRadius
  nlinarith

/-- The bent chart: parabolic coordinates in the plane of `re z` and `t`, shifted so that a half of
the line `re z = 0` has the coordinate `0` and the other half the coordinate `1/2`. -/
def bentChart : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) where
  toFun q := (⟨(1 - q.2 / bentRadius q) / 4, q.1.im⟩, Real.log (bentRadius q / 2))
  invFun w := (⟨Real.exp w.2 * (1 - (4 * w.1.re - 1) ^ 2), w.1.im⟩,
    -(2 * Real.exp w.2 * (4 * w.1.re - 1)))
  source := {q | 0 < bentRadius q}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := by
    show 0 < bentRadius _
    rw [bentRadius_eq _ _ _ (Real.exp_pos _)]
    positivity
  left_inv' q hq := by
    have hr : 0 < bentRadius q := hq
    have h := bentRadius_sq q
    refine Prod.ext (Complex.ext ?_ rfl) ?_
    · show Real.exp (Real.log (bentRadius q / 2)) *
        (1 - (4 * ((1 - q.2 / bentRadius q) / 4) - 1) ^ 2) = q.1.re
      rw [Real.exp_log (by positivity)]
      field_simp
      linarith
    · show -(2 * Real.exp (Real.log (bentRadius q / 2)) *
        (4 * ((1 - q.2 / bentRadius q) / 4) - 1)) = q.2
      rw [Real.exp_log (by positivity)]
      field_simp
      ring
  right_inv' w _ := by
    have h := bentRadius_eq (Real.exp w.2) (4 * w.1.re - 1) w.1.im (Real.exp_pos _)
    have he := Real.exp_pos w.2
    refine Prod.ext (Complex.ext ?_ rfl) ?_
    · show (1 - -(2 * Real.exp w.2 * (4 * w.1.re - 1)) / bentRadius _) / 4 = w.1.re
      rw [h]
      field_simp
      ring
    · show Real.log (bentRadius _ / 2) = w.2
      rw [h, mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]
  open_source := isOpen_lt continuous_const continuous_bentRadius
  open_target := isOpen_univ
  continuousOn_toFun := by
    have h : ContinuousOn (fun q : ℂ × ℝ => (1 - q.2 / bentRadius q) / 4) {q | 0 < bentRadius q} :=
      (continuousOn_const.sub (continuous_snd.continuousOn.div continuous_bentRadius.continuousOn
        fun q hq => ne_of_gt hq)).div_const 4
    have h2 : ContinuousOn (fun q : ℂ × ℝ => Real.log (bentRadius q / 2)) {q | 0 < bentRadius q} :=
      (continuous_bentRadius.continuousOn.div_const 2).log
        fun q (hq : 0 < bentRadius q) => by positivity
    have h3 : (fun q : ℂ × ℝ => ((⟨(1 - q.2 / bentRadius q) / 4, q.1.im⟩ : ℂ),
        Real.log (bentRadius q / 2))) = fun q : ℂ × ℝ =>
        ((((1 - q.2 / bentRadius q) / 4 : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I,
          Real.log (bentRadius q / 2)) :=
      funext fun q => Prod.ext (Complex.mk_eq_add_mul_I _ _) rfl
    rw [h3]
    exact ((Complex.continuous_ofReal.comp_continuousOn h).add
      (by fun_prop)).prodMk h2
  continuousOn_invFun := by
    have h3 : (fun w : ℂ × ℝ => ((⟨Real.exp w.2 * (1 - (4 * w.1.re - 1) ^ 2), w.1.im⟩ : ℂ),
        -(2 * Real.exp w.2 * (4 * w.1.re - 1)))) = fun w : ℂ × ℝ =>
        (((Real.exp w.2 * (1 - (4 * w.1.re - 1) ^ 2) : ℝ) : ℂ) + (w.1.im : ℂ) * Complex.I,
          -(2 * Real.exp w.2 * (4 * w.1.re - 1))) :=
      funext fun w => Prod.ext (Complex.mk_eq_add_mul_I _ _) rfl
    rw [h3]
    fun_prop

/-- The axis of the bent chart lies in the axis. -/
theorem fst_eq_zero_of_bentChart {q : ℂ × ℝ} (hq : q ∈ bentChart.source)
    (h : (bentChart q).1 = 0) : q.1 = 0 := by
  have h1 : bentChart.symm (bentChart q) = q := bentChart.left_inv hq
  rw [← h1]
  show (⟨Real.exp (bentChart q).2 * (1 - (4 * (bentChart q).1.re - 1) ^ 2),
    (bentChart q).1.im⟩ : ℂ) = 0
  rw [h]
  exact Complex.ext (by simp) rfl

/-- The points of the unit circle of the bent chart. -/
theorem bentChart_symm_circle (s : ℝ) :
    bentChart.symm (Complex.exp (2 * Real.pi * s * Complex.I), 0) =
      (⟨1 - (4 * Real.cos (2 * Real.pi * s) - 1) ^ 2, Real.sin (2 * Real.pi * s)⟩,
        -(2 * (4 * Real.cos (2 * Real.pi * s) - 1))) := by
  have h : (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  show ((⟨Real.exp 0 * (1 - (4 * (Complex.exp (2 * Real.pi * s * Complex.I)).re - 1) ^ 2),
    (Complex.exp (2 * Real.pi * s * Complex.I)).im⟩ : ℂ),
      -(2 * Real.exp 0 * (4 * (Complex.exp (2 * Real.pi * s * Complex.I)).re - 1))) = _
  rw [h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.exp_zero, one_mul, mul_one]

/-- The points of the unit circle of the bent chart stay off the half-plane `z ≥ 0`. -/
theorem neg_fst_bentChart_symm_circle (s : ℝ) :
    -(bentChart.symm (Complex.exp (2 * Real.pi * s * Complex.I), 0)).1 ∈ Complex.slitPlane := by
  rw [bentChart_symm_circle, Complex.mem_slitPlane_iff]
  by_cases h : Real.sin (2 * Real.pi * s) = 0
  · left
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h] at h1
    show 0 < -(1 - (4 * Real.cos (2 * Real.pi * s) - 1) ^ 2)
    have h2 : -1 ≤ Real.cos (2 * Real.pi * s) := Real.neg_one_le_cos _
    have h3 : Real.cos (2 * Real.pi * s) ≤ 1 := Real.cos_le_one _
    nlinarith
  · exact Or.inr (neg_ne_zero.2 h)

/-- The unit circle of the bent chart is null-homotopic off the axis. -/
theorem exists_bentChart_loop : ∃ (y : ↥{q : ℂ × ℝ | q.1 = 0}ᶜ) (m : Path y y),
    (∀ s : unitInterval, (m s : ℂ × ℝ) =
      bentChart.symm (Complex.exp (2 * Real.pi * (s : ℝ) * Complex.I), 0)) ∧
      m.Homotopic (Path.refl y) := by
  let W : Set (ℂ × ℝ) := {q | -q.1 ∈ Complex.slitPlane}
  have hW : StarConvex ℝ ((-1, 0) : ℂ × ℝ) W := by
    refine StarConvex.linear_preimage (f := -LinearMap.fst ℝ ℂ ℝ) ?_
    simpa using Complex.starConvex_one_slitPlane
  have : ContractibleSpace W := hW.contractibleSpace ⟨(-1, 0), by simp [W]⟩
  let i : C(W, ↥{q : ℂ × ℝ | q.1 = 0}ᶜ) :=
    ⟨fun q => ⟨q.1, fun h : q.1.1 = 0 => Complex.slitPlane_ne_zero q.2 (by rw [h, neg_zero])⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c : C(unitInterval, W) :=
    ⟨fun s => ⟨_, neg_fst_bentChart_symm_circle s⟩, by
      refine Continuous.subtype_mk ((continuousOn_univ.1 bentChart.continuousOn_symm).comp
        (by fun_prop)) _⟩
  have hc : c 1 = c 0 := by
    refine Subtype.ext ((bentChart_symm_circle _).trans
      (Eq.trans ?_ (bentChart_symm_circle _).symm))
    simp
  let m : Path (c 0) (c 0) := ⟨c, rfl, hc⟩
  exact ⟨i (c 0), m.map i.continuous, fun _ => rfl,
    (SimplyConnectedSpace.paths_homotopic m (Path.refl _)).map i⟩

end BranchedCover
