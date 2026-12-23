/-
Products of functions of the time with paths of functions in Sobolev spaces.
-/
import Canon.Lemmas.MonopoleFloer.Push.Curves
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Products with functions of the time

On the cylinder `[0, 1] × Y` the product of a function of the time with a function is bounded in the
Sobolev norm of order `j` by those of the two factors, if the factors have at least the order `j`
and together one order more than the lowest one.

## Main result

* `MonopoleFloer.exists_pathSize_time_smul_le`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal
open MeasureTheory Set Manifold FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- Products of the lowest order. -/
theorem lintegral_time_smul_le {p q : ℕ} (hpq : 1 ≤ p + q) {g : ℝ → ℝ} {w : ℝ → Y → V}
    (hg : ContDiff ℝ ∞ g) (hw : IsSmoothFunctionFamily w) :
    ∫⁻ x, ‖g x.1 • w x.1 x.2‖ₑ ^ 2 ∂cylinderMeasure e ≤
      2 * (curveSize p g * pathSize e (cylinderMeasure e) Finset.univ q w) := by
  have hm (t : ℝ) : Measurable fun y => ‖w t y‖ₑ ^ 2 :=
    (hw.contMDiff t).continuous.enorm.measurable.pow_const 2
  have hgw : Measurable fun x : ℝ × Y => ‖g x.1 • w x.1 x.2‖ₑ ^ 2 :=
    ((hg.continuous.comp continuous_fst).smul hw.continuous).enorm.measurable.pow_const 2
  have h0 : ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y, ‖w t y‖ₑ ^ 2 ∂frameVolume e =
      pathSize e (cylinderMeasure e) Finset.univ 0 w :=
    (lintegral_cylinderMeasure he (hw.continuous.enorm.measurable.pow_const 2)).symm
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hw2 : Measurable fun t => ∫⁻ y, ‖w t y‖ₑ ^ 2 ∂frameVolume e :=
    (hw.continuous.enorm.measurable.pow_const 2).lintegral_prod_right'
  rw [lintegral_cylinderMeasure he hgw]
  simp only [enorm_smul, mul_pow, lintegral_const_mul _ (hm _)]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine (setLIntegral_mono' measurableSet_Icc fun t ht => mul_le_mul' le_rfl
      ((lintegral_slice_le he hw ht).trans (mul_le_mul' le_rfl
        (pathSize_mono (by lia : 1 ≤ q) w)))).trans_eq ?_
    rw [lintegral_mul_const _ (hg.continuous.enorm.measurable.pow_const 2), curveSize]
    exact mul_left_comm _ _ _
  · refine (setLIntegral_mono' measurableSet_Icc fun t ht => mul_le_mul' ((enorm_sq_le_curveSize hg
      ht).trans (mul_le_mul' le_rfl (curveSize_mono hp g))) le_rfl).trans ?_
    rw [lintegral_const_mul _ hw2, h0, mul_assoc]
    gcongr
    exact pathSize_zero_le w

/-- **Products with functions of the time.** -/
theorem exists_pathSize_time_smul_le {j p q : ℕ} (hp : j ≤ p) (hq : j ≤ q) (hpq : j + 1 ≤ p + q) :
    ∃ C : ℝ≥0, ∀ (g : ℝ → ℝ) (w : ℝ → Y → V), ContDiff ℝ ∞ g → IsSmoothFunctionFamily w →
      pathSize e (cylinderMeasure e) Finset.univ j (fun t y => g t • w t y) ≤
        C * (curveSize p g * pathSize e (cylinderMeasure e) Finset.univ q w) := by
  induction j generalizing p q with
  | zero => exact ⟨2, fun g w hg hw => lintegral_time_smul_le he (by lia) hg hw⟩
  | succ j ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le hp)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le hq)
    obtain ⟨C₁, h₁⟩ := ih (p := p + 1) (q := q) (by lia) (by lia) (by lia)
    obtain ⟨C₂, h₂⟩ := ih (p := p) (q := q + 1) (by lia) (by lia) (by lia)
    refine ⟨2 + (2 * (C₁ + C₂) + 3 * C₁), fun g w hg hw => ?_⟩
    set T := curveSize (p + 1) g * pathSize e (cylinderMeasure e) Finset.univ (q + 1) w
    have hg' : IsSmoothFunctionFamily fun t (_ : Y) => g t := hg.contMDiff.comp contMDiff_fst
    have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
    have h3 (i : Option (Fin 3)) : pathSize e (cylinderMeasure e) Finset.univ j
        (fun t y => g t • pathDeriv e i w t y) ≤ C₁ * T :=
      (h₁ g _ hg (hw.pathDeriv he i)).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (pathSize_pathDeriv_le (Finset.mem_univ i) w)))
    have h4 : pathSize e (cylinderMeasure e) Finset.univ j (fun t y => deriv g t • w t y) ≤
        C₂ * T :=
      (h₂ _ w hdg hw).trans (mul_le_mul' le_rfl (mul_le_mul' (curveSize_deriv_le p g) le_rfl))
    have h5 (i : Fin 3) (t : ℝ) (y : Y) : pathDeriv e (some i) (fun t (_ : Y) => g t) t y = 0 := by
      simp only [pathDeriv, frameDeriv, mfderiv_const]
      rfl
    rw [pathSize, Fintype.sum_option]
    push_cast
    rw [add_mul, add_mul]
    refine add_le_add (lintegral_time_smul_le he (by lia) hg hw) (add_le_add ?_ ?_)
    · rw [pathDeriv_smul hg' hw, mul_assoc, add_mul]
      exact (pathSize_add_le he j (hg'.smul (hw.pathDeriv he none))
        ((hg'.pathDeriv he none).smul hw)).trans (mul_le_mul' le_rfl (add_le_add (h3 none) h4))
    · refine (Finset.sum_le_card_nsmul _ _ (C₁ * T) fun i _ => ?_).trans_eq ?_
      · rw [pathDeriv_smul hg' hw]
        simpa only [h5, zero_smul, add_zero] using h3 (some i)
      · simp [mul_assoc]

end MonopoleFloer
