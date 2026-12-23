/-
Families of closed curves swept over the shell of the 4-ball.
-/
import Canon.Models.RingSpread

/-!
# Sweeping a family of closed curves over the annulus

A smooth map `F : ℝ × ℝ → ℝ⁴` of period `2π` in the second variable gives the smooth map
`(θ, s) ↦ F ((1 + s) / 2, 2π θ)` of the annulus, with differential made of the two partial
derivatives.  It generalises `Lasagna.Ring.spread`, where `F (ρ, t) = ρ • c t`.

## Main results

* `Lasagna.ShellSweep.contMDiff_sweep`, `Lasagna.ShellSweep.mfderiv_sweep`: smoothness and the
  differential.
-/

open scoped Manifold ContDiff Canon.Models.Annulus
open Metric Module Canon.Models.Annulus Filter Topology

noncomputable section

namespace Lasagna.ShellSweep

open SeifertSurface.Hemisphere (E2 E4)

/-- The map of the annulus made of the family `F`: the radius is `(1 + s) / 2`. -/
def sweep (F : ℝ × ℝ → E4) (x : Ann) : E4 :=
  F ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1)

/-- The same in the chart at `x`. -/
def inChart (F : ℝ × ℝ → E4) (x : Ann) (w : E2) : E4 :=
  F ((1 + fs (side x) (w 0)) / 2, 2 * Real.pi * (fl (side x) (w 1) - 1 + base x.1))

variable {F : ℝ × ℝ → E4} (hper : ∀ ρ t, F (ρ, t + 2 * Real.pi) = F (ρ, t))
  (hF : ContDiff ℝ ∞ F)

include hper in
theorem sweep_coe (r : ℝ) (s : unitInterval) :
    sweep F ((r : Circ), s) = F ((1 + (s : ℝ)) / 2, 2 * Real.pi * r) := by
  have hP : Function.Periodic (fun t => F ((1 + (s : ℝ)) / 2, t)) (2 * Real.pi) := hper _
  unfold sweep
  dsimp only
  rw [L_coe_eq, mul_sub, mul_comm (2 * Real.pi) ((toIcoDiv one_pos 0 r : ℤ) : ℝ)]
  exact hP.sub_int_mul_eq _

include hF in
theorem contDiff_inChart (x : Ann) : ContDiff ℝ ∞ (inChart F x) := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun w : E2 => w i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold inChart fs fl
  cases side x <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact hF.comp (((contDiff_const.add (h 0)).div_const _).prodMk
      (contDiff_const.mul (((h 1).sub contDiff_const).add contDiff_const)))
  · exact hF.comp (((contDiff_const.add (contDiff_const.sub (h 0))).div_const _).prodMk
      (contDiff_const.mul (((h 1).neg.sub contDiff_const).add contDiff_const)))

include hper in
theorem sweep_chart_symm (x : Ann) {w : E2} (hw : w ∈ (extChartAt (𝓡∂ 2) x).target) :
    sweep F ((extChartAt (𝓡∂ 2) x).symm w) = inChart F x w := by
  have hr := extChartAt_target_subset_range (I := 𝓡∂ 2) x hw
  rw [range_eq_halfSpace] at hr
  have h1 : w 0 < 1 := by
    have h' : ((𝓡∂ 2).symm w) ∈ (achart (base x.1) (side x)).target := hw.2
    rw [← Canon.Models.Annulus.symm_val hr]
    exact h'.1
  show sweep F ((((fl (side x) (((𝓡∂ 2).symm w).1 1) - 1 + base x.1 : ℝ)) : Circ),
    Set.projIcc 0 1 zero_le_one (fs (side x) (((𝓡∂ 2).symm w).1 0))) = _
  rw [sweep_coe hper, Canon.Models.Annulus.symm_val hr,
    Set.projIcc_of_mem _ (fs_mem ⟨hr, h1.le⟩)]
  rfl

include hper hF in
theorem continuous_sweep : Continuous (sweep F) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 := ((contDiff_inChart hF x).continuous.continuousAt.comp
    (continuousAt_extChartAt (I := 𝓡∂ 2) x))
  refine h1.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 2) x] with y hy
  show inChart F x (extChartAt (𝓡∂ 2) x y) = _
  rw [← sweep_chart_symm hper x ((extChartAt (𝓡∂ 2) x).map_source hy),
    (extChartAt (𝓡∂ 2) x).left_inv hy]

include hper in
theorem written_eq (x : Ann) {w : E2} (hw : w ∈ (extChartAt (𝓡∂ 2) x).target) :
    writtenInExtChartAt (𝓡∂ 2) (𝓡 4) x (sweep F) w = inChart F x w := by
  refine Eq.trans ?_ (sweep_chart_symm hper x hw)
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_self_apply]
  rfl

include hper hF in
/-- The swept map is smooth. -/
theorem contMDiff_sweep : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (sweep F) := fun x =>
  contMDiffAt_of_written (continuous_sweep hper hF).continuousAt (contDiff_inChart hF x) (by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x] with w hw
    exact written_eq hper x hw)

/-- The differential of `sweep F` in the chart at `x`. -/
def dSweep (F : ℝ × ℝ → E4) (x : Ann) : E2 →L[ℝ] E4 :=
  fderiv ℝ (inChart F x) (extChartAt (𝓡∂ 2) x x)

include hper hF in
/-- The differential is read in the chart. -/
theorem mfderiv_sweep (x : Ann) : mfderiv (𝓡∂ 2) (𝓡 4) (sweep F) x = dSweep F x := by
  refine (HasMFDerivAt.mfderiv ⟨(continuous_sweep hper hF).continuousAt, ?_⟩)
  refine (((contDiff_inChart hF x).differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
    ).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x] with w hw
    exact written_eq hper x hw
  · exact written_eq hper x (mem_extChartAt_target x)

include hper hF in
/-- The differential is made of the partial derivatives along the radius and along the curve. -/
theorem dSweep_apply (x : Ann) (v : E2) :
    dSweep F x v = (Ring.sign x * v 0 / 2) •
        fderiv ℝ F ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) (1, 0) +
      (Ring.sign x * v 1 * (2 * Real.pi)) •
        fderiv ℝ F ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) (0, 1) := by
  let P : Fin 2 → E2 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hA : HasFDerivAt (fun w : E2 => (1 + fs (side x) (w 0)) / 2)
      ((Ring.sign x / 2) • P 0) (extChartAt (𝓡∂ 2) x x) := by
    unfold Ring.sign
    cases side x <;> simp only [fs_false, fs_true, Bool.false_eq_true, if_false, if_true]
    · refine (((P 0).hasFDerivAt.const_add (1 : ℝ)).mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v; simp [P]
    · refine ((((P 0).hasFDerivAt.const_sub (1 : ℝ)).const_add (1 : ℝ)).mul_const
        (2⁻¹ : ℝ)).congr_fderiv ?_
      ext v; simp [P]; ring
  have hB : HasFDerivAt (fun w : E2 => 2 * Real.pi * (fl (side x) (w 1) - 1 + base x.1))
      ((2 * Real.pi * Ring.sign x) • P 1) (extChartAt (𝓡∂ 2) x x) := by
    unfold Ring.sign
    cases side x <;> simp only [fl_false, fl_true, Bool.false_eq_true, if_false, if_true]
    · refine ((((P 1).hasFDerivAt.sub_const 1).add_const _).const_mul _).congr_fderiv ?_
      ext v; simp [P]
    · refine ((((P 1).hasFDerivAt.neg.sub_const 1).add_const _).const_mul _).congr_fderiv ?_
      ext v; simp [P]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, L (base x.1) x.1 = L 0 x.1 + k := by
    refine ⟨-toIcoDiv one_pos (base x.1) (L 0 x.1), ?_⟩
    have h' := L_coe_eq (base x.1) (L 0 x.1)
    rw [coe_L] at h'
    rw [h']
    push_cast
    ring
  -- the derivative of `F` has the same period
  have hshift : ∀ q : ℝ × ℝ, fderiv ℝ F (q + (0, k * (2 * Real.pi))) = fderiv ℝ F q := fun q => by
    have e : (fun y : ℝ × ℝ => F (y + (0, k * (2 * Real.pi)))) = F := funext fun y => by
      have hP : Function.Periodic (fun t => F (y.1, t)) (2 * Real.pi) := hper _
      have he : y + ((0 : ℝ), (k : ℝ) * (2 * Real.pi)) = (y.1, y.2 + k * (2 * Real.pi)) := by
        ext <;> simp
      rw [he]
      exact hP.int_mul k y.2
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := q) ((0 : ℝ), k * (2 * Real.pi))
    rw [e] at h
    exact h.symm
  have h := (((hF.differentiable (by simp)) _).hasFDerivAt.comp
    (extChartAt (𝓡∂ 2) x x) (hA.prodMk hB))
  simp only [Ring.height_self, Ring.angle_self] at h
  rw [dSweep, show inChart F x = F ∘ fun w : E2 => ((1 + fs (side x) (w 0)) / 2,
      2 * Real.pi * (fl (side x) (w 1) - 1 + base x.1)) from rfl, h.fderiv]
  have e2 : (((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L (base x.1) x.1) : ℝ × ℝ) =
      ((1 + (x.2 : ℝ)) / 2, 2 * Real.pi * L 0 x.1) + (0, k * (2 * Real.pi)) := by
    rw [hk]
    ext <;> simp
    ring
  rw [e2, hshift]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, P,
    smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp <;> ring

end Lasagna.ShellSweep

end
