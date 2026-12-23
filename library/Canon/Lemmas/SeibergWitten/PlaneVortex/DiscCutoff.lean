/-
Integration by parts on the plane and cut-off functions on discs.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Zeros

/-!
# Cut-off functions on discs

Integration by parts for the Wirtinger derivatives of a function that is smooth near the support of
the other one, and cut-off functions which drop from one to zero on an annulus.

## Main definition

* `SeibergWitten.PlaneVortex.discCutoff`: the cut-off function that drops between `R` and `2 R`.

## Main result

* `SeibergWitten.PlaneVortex.integral_mul_wirtinger`: **integration by parts.**
-/

open Complex Set Metric MeasureTheory Topology StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {U : Set ℂ} {u ψ : ℂ → ℂ} {R : ℝ} {z : ℂ}

/-- A smooth function on an open set times a smooth one with compact support there. -/
theorem contDiff_mul_of_tsupport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (hU : IsOpen U) {u ψ : V → ℂ} (hu : ContDiffOn ℝ ∞ u U)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ U) : ContDiff ℝ ∞ fun z => u z * ψ z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport ψ
  · exact (hu.contDiffAt (hU.mem_nhds (hs hz))).mul hψ.contDiffAt
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hz).mono fun w hw => ?_)
    simp [hw]

/-- The Wirtinger derivatives have their supports in that of the function. -/
theorem tsupport_wirtinger_subset (ψ : ℂ → ℂ) :
    tsupport (wirtinger ψ) ⊆ tsupport ψ ∧ tsupport (wirtingerBar ψ) ⊆ tsupport ψ :=
  ⟨closure_minimal (fun _ hz => by_contra fun h => hz (wirtinger_of_notMem_tsupport h).1)
    (isClosed_tsupport ψ), closure_minimal (fun _ hz => by_contra fun h =>
      hz (wirtinger_of_notMem_tsupport h).2) (isClosed_tsupport ψ)⟩

/-- **Integration by parts** for a function which is smooth near the support of the other one. -/
theorem integral_mul_wirtinger (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    ∫ z, u z * wirtinger ψ z = -∫ z, wirtinger u z * ψ z ∧
      ∫ z, u z * wirtingerBar ψ z = -∫ z, wirtingerBar u z * ψ z := by
  have h1 := contDiff_mul_of_tsupport hU hu hψ hs
  have h2 := integral_wirtinger_eq_zero (h1.of_le (by simp)) hc.mul_left
  have h3 (z : ℂ) : wirtinger (fun z => u z * ψ z) z = wirtinger u z * ψ z + u z * wirtinger ψ z ∧
      wirtingerBar (fun z => u z * ψ z) z = wirtingerBar u z * ψ z + u z * wirtingerBar ψ z := by
    by_cases hz : z ∈ tsupport ψ
    · exact wirtinger_mul ((hu.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt (by simp))
        (hψ.differentiable (by simp) z)
    · have h4 : z ∉ tsupport fun z => u z * ψ z := fun h => hz (tsupport_mul_subset_right h)
      simp [wirtinger_of_notMem_tsupport hz, wirtinger_of_notMem_tsupport h4,
        image_eq_zero_of_notMem_tsupport hz]
  simp only [h3] at h2
  have hu' := contDiffOn_wirtinger hU hu
  have hψ' := contDiff_wirtinger hψ
  have hs' := tsupport_wirtinger_subset ψ
  have hc' := hasCompactSupport_wirtinger hc
  constructor
  · rw [integral_add (integrable_mul_of_tsupport_subset hU hu'.1.continuousOn hψ.continuous hc hs)
      (integrable_mul_of_tsupport_subset hU hu.continuousOn hψ'.1.continuous hc'.1
        (hs'.1.trans hs))] at h2
    exact eq_neg_of_add_eq_zero_right h2.1
  · rw [integral_add (integrable_mul_of_tsupport_subset hU hu'.2.continuousOn hψ.continuous hc hs)
      (integrable_mul_of_tsupport_subset hU hu.continuousOn hψ'.2.continuous hc'.2
        (hs'.2.trans hs))] at h2
    exact eq_neg_of_add_eq_zero_right h2.2

/-- A bump function whose derivatives vanish off an annulus. -/
def discBump : ContDiffBump (0 : ℂ) := ⟨5 / 4, 7 / 4, by norm_num, by norm_num⟩

/-- The cut-off function that drops from one to zero between the radii `R` and `2 R`. -/
def discCutoff (R : ℝ) (z : ℂ) : ℝ := discBump (R⁻¹ • z)

theorem contDiff_discCutoff (R : ℝ) : ContDiff ℝ ∞ (discCutoff R) :=
  discBump.contDiff.comp (contDiff_const_smul _)

theorem discCutoff_mem (R : ℝ) (z : ℂ) : discCutoff R z ∈ Icc (0 : ℝ) 1 :=
  ⟨discBump.nonneg, discBump.le_one⟩

theorem discCutoff_eq_one (hR : 0 < R) (hz : ‖z‖ ≤ 5 / 4 * R) : discCutoff R z = 1 := by
  refine discBump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
  exact hz.trans_eq (mul_comm _ _)

theorem discCutoff_eq_zero (hR : 0 < R) (hz : 7 / 4 * R ≤ ‖z‖) : discCutoff R z = 0 := by
  refine discBump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, le_inv_mul_iff₀ hR]
  exact (mul_comm _ _).trans_le hz

theorem tsupport_discCutoff_subset (hR : 0 < R) :
    tsupport (fun z => (discCutoff R z : ℂ)) ⊆ closedBall 0 (7 / 4 * R) :=
  closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz
    (by simp [discCutoff_eq_zero hR h.le]))) isClosed_closedBall

theorem hasCompactSupport_discCutoff (hR : 0 < R) :
    HasCompactSupport fun z => (discCutoff R z : ℂ) :=
  (isCompact_closedBall 0 (7 / 4 * R)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_discCutoff_subset hR)

theorem tsupport_wirtinger_discCutoff_subset (hR : 0 < R) :
    tsupport (wirtinger fun z => (discCutoff R z : ℂ)) ⊆
      {z | 5 / 4 * R ≤ ‖z‖ ∧ ‖z‖ ≤ 7 / 4 * R} := by
  refine closure_minimal (fun z hz => ?_) ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  refine ⟨not_lt.1 fun h => hz ?_, ?_⟩
  · have h1 : (fun z => (discCutoff R z : ℂ)) =ᶠ[𝓝 z] fun _ => 1 :=
      (continuous_norm.continuousAt.eventually_lt_const h).mono fun w hw => by
        simp [discCutoff_eq_one hR hw.le]
    rw [(wirtinger_congr h1).1]
    simp [wirtinger]
  · exact mem_closedBall_zero_iff.1 (tsupport_discCutoff_subset hR
      ((tsupport_wirtinger_subset _).1 (subset_tsupport _ hz)))

/-- The Wirtinger derivatives of a stretched function. -/
theorem wirtinger_comp_smul (B : ℂ → ℂ) (c : ℝ) (z : ℂ) :
    wirtinger (fun w => B (c • w)) z = c * wirtinger B (c • z) ∧
      wirtingerBar (fun w => B (c • w)) z = c * wirtingerBar B (c • z) := by
  rw [wirtinger, wirtinger, wirtingerBar, wirtingerBar, fderiv_comp_smul (f := B)]
  simp only [smul_apply, real_smul]
  constructor <;> ring

/-- The derivatives of the cut-off functions. -/
theorem exists_norm_wirtinger_discCutoff_le : ∃ C, ∀ R, 0 < R → ∀ z,
    ‖wirtinger (fun w => (discCutoff R w : ℂ)) z‖ ≤ C / R ∧
      ‖wirtingerBar (wirtinger fun w => (discCutoff R w : ℂ)) z‖ ≤ C / R ^ 2 := by
  set B : ℂ → ℂ := fun w => (discBump w : ℂ)
  have hB : ContDiff ℝ ∞ B := ofRealCLM.contDiff.comp discBump.contDiff
  have hBc : HasCompactSupport B := discBump.hasCompactSupport.comp_left (g := ofReal) ofReal_zero
  have hB' := contDiff_wirtinger hB
  have hBc' := hasCompactSupport_wirtinger hBc
  obtain ⟨C₁, hC₁⟩ := hB'.1.continuous.bounded_above_of_compact_support hBc'.1
  obtain ⟨C₂, hC₂⟩ := (contDiff_wirtinger hB'.1).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hBc'.1).2
  refine ⟨max C₁ C₂, fun R hR z => ?_⟩
  have h1 : wirtinger (fun w => (discCutoff R w : ℂ)) =
      fun z => (R⁻¹ : ℝ) * wirtinger B (R⁻¹ • z) :=
    funext fun z => (wirtinger_comp_smul B R⁻¹ z).1
  have h2 : ContDiff ℝ ∞ fun z => wirtinger B (R⁻¹ • z) := hB'.1.comp (contDiff_const_smul R⁻¹)
  rw [h1, (wirtinger_const_mul _ (h2.differentiable (by simp) z)).2,
    (wirtinger_comp_smul (wirtinger B) R⁻¹ z).2, norm_mul, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  constructor
  · rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((hC₁ _).trans (le_max_left _ _)) hR.le
  · rw [← mul_assoc, ← sq, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((hC₂ _).trans (le_max_right _ _)) (by positivity)

end SeibergWitten.PlaneVortex
