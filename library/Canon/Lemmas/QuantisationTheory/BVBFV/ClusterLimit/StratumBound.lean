/-
A product of factors near a stratum has bounded mass for all small widths.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StratumNegligible

/-!
# The mass near a stratum

If the factors of a product, read at one radius `r`, are bounded on velocities which respect the
scales, then near the kernel of the projection, within `r` in relative coordinates, the product
is integrable for every width below `r` and its mass is bounded independently of the width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.exists_factorValue_bound`
-/

open MeasureTheory Module Filter Set Metric Function BVBFV
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {J K : Type*} [Fintype J] [Fintype K] {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))} {R : Z →L[ℝ] Z}

/-- Configurations near `S` along the kernel of `R`, within `r` in relative coordinates. -/
def radiusTube (R : Z →L[ℝ] Z) (S : Set Z) (r : ℝ) : Set Z :=
  {w | w - R w ∈ S ∧ ‖R w‖ ≤ r}

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
/-- The tube is bounded. -/
theorem isBounded_radiusTube {S : Set Z} (hS : IsCompact S) (r : ℝ) :
    Bornology.IsBounded (radiusTube R S r) := by
  obtain ⟨B, hB⟩ := hS.isBounded.exists_norm_le
  refine (isBounded_closedBall (x := (0 : Z)) (r := B + r)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff, ← sub_add_cancel w (R w)]
  exact (norm_add_le _ _).trans (add_le_add (hB _ hw.1) hw.2)

/-- **Bounded mass near a stratum**, uniformly in the width. -/
theorem exists_factorValue_bound (hR : ∀ w, R (R w) = R w) (μ : Measure Z) [μ.IsAddHaarMeasure]
    (b : Basis (Fin N) ℝ Z) (hH : ∀ j, H j ≠ 0) (hD : ∀ a, D a ≠ 0) :
    ∃ C, ∀ (S : Set Z), IsCompact S → ∀ (r : ℝ), 0 < r →
      ∀ {ι : Type} (L : List ι) (q : ι → ℕ) (η : ∀ i, ℝ → Z → (Z × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ)
        (M : ℝ), 0 ≤ M →
      (∀ w ∈ radiusTube R S 1, ∀ σ ∈ Ioc (0 : ℝ) 1, ∀ i ∈ L,
        ∀ u : Fin (q i) → Z × ℝ, (∀ k, IsSeamTame H D C w σ (u k)) →
          |(η i (r * σ) (radiusScale R r w)).compContinuousLinearMap (scaleVelocity R r) u| ≤ M) →
      ∃ C', ∀ h ∈ Ioc (0 : ℝ) r, AEStronglyMeasurable (factorValue L q η b h) μ →
        IntegrableOn (factorValue L q η b h) (radiusTube R S r) μ ∧
          ∫ w in radiusTube R S r, |factorValue L q η b h w| ∂μ ≤ C' := by
  obtain ⟨C, g, -, hgS, hbound⟩ := exists_seamScaleBound H D μ b
  refine ⟨C, fun S hS r hr ι L q η M hM hfac => ?_⟩
  obtain ⟨C', hC'⟩ := hgS _ (isBounded_radiusTube (R := R) hS 1)
  obtain ⟨B, hB0, hB⟩ := exists_wedgeValue_bound (V := Z × ℝ) L q M hM N
  refine ⟨B * C', fun h hh hm => ?_⟩
  have hσ : h / r ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hh.1 hr, (div_le_one hr).2 hh.2⟩
  set d := finrank ℝ (LinearMap.range (R : Z →ₗ[ℝ] Z))
  set A : Z →L[ℝ] Z := radiusScale R r
  have hdet : LinearMap.det A.toLinearMap = r ^ d := det_radiusScale hR r
  have hd0 : (0 : ℝ) < r ^ d := pow_pos hr d
  let e : Z ≃L[ℝ] Z := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero A
    (by rw [ContinuousLinearMap.det, hdet]; exact hd0.ne')
  have hmap : μ.map e = ENNReal.ofReal (r ^ d)⁻¹ • μ := by
    rw [show (⇑e : Z → Z) = A.toLinearMap from rfl,
      Measure.map_linearMap_addHaar_eq_smul_addHaar μ (by rw [hdet]; exact hd0.ne'), hdet,
      abs_inv, abs_of_pos hd0]
  have hpre : e ⁻¹' radiusTube R S r = radiusTube R S 1 := by
    ext w
    have hAR : R (A w) = r • R w := by
      simp [A, radiusScale_apply, hR]
    have h1 : A w - R (A w) = w - R w := by
      rw [hAR]; simp [A, radiusScale_apply]
    show A w - R (A w) ∈ S ∧ ‖R (A w)‖ ≤ r ↔ w - R w ∈ S ∧ ‖R w‖ ≤ 1
    rw [h1, hAR, norm_smul, Real.norm_of_nonneg hr.le, mul_le_iff_le_one_right hr]
  set F : Z → ℝ := fun w => factorValue L q η b h (e w)
  have hFm : AEStronglyMeasurable F μ := by
    refine hm.comp_quasiMeasurePreserving ⟨e.continuous.measurable, ?_⟩
    rw [hmap]
    exact Measure.smul_absolutelyContinuous
  have hle : ∀ᵐ w ∂μ.restrict (radiusTube R S 1), ‖F w‖ ≤ (r ^ d)⁻¹ * B * g (h / r) w := by
    have hms : MeasurableSet (radiusTube R S 1) :=
      (hS.measurableSet.preimage (measurable_id.sub R.continuous.measurable)).inter
        (measurableSet_le R.continuous.measurable.norm measurable_const)
    filter_upwards [ae_restrict_mem hms, ae_restrict_of_ae (ae_scales_ne_zero μ hH hD)]
      with w hw hne
    obtain ⟨ω, hω⟩ := exists_alternatingMap_eq_wedgeValue ((L.map fun i =>
      (⟨q i, η i h (e w)⟩ : HomForm (Z × ℝ))).map
        fun m : HomForm (Z × ℝ) => m.comp (scaleVelocity R r)) N
    have h1 := (hbound _ hσ w hne.1 hne.2).2 ω B hB0 fun v hv => by
      rw [hω, List.map_map]
      refine hB {u | IsSeamTame H D C w (h / r) u}
        (fun i => (η i h (e w)).compContinuousLinearMap (scaleVelocity R r)) (fun i hi u hu => ?_)
        v hv
      have h2 := hfac w hw _ hσ i hi u hu
      rwa [mul_div_cancel₀ h hr.ne'] at h2
    rw [hω, wedgeValue_scaleVelocity hR] at h1
    rw [Real.norm_eq_abs, mul_assoc, le_inv_mul_iff₀ hd0]
    calc r ^ d * |F w| = |r ^ d * F w| := by rw [abs_mul, abs_of_pos hd0]
      _ ≤ _ := h1
  obtain ⟨hgi, hgle⟩ := hC' _ hσ
  have hFi : IntegrableOn F (radiusTube R S 1) μ :=
    Integrable.mono' (hgi.const_mul _) hFm.restrict hle
  have hmeq : (μ.restrict (radiusTube R S 1)).map e =
      ENNReal.ofReal (r ^ d)⁻¹ • μ.restrict (radiusTube R S r) := by
    rw [← hpre, show (⇑e : Z → Z) = e.toHomeomorph.toMeasurableEquiv from rfl,
      ← MeasurableEquiv.restrict_map, ← Measure.restrict_smul]
    exact congrArg (Measure.restrict · _) hmap
  have hne0 : ENNReal.ofReal (r ^ d)⁻¹ ≠ 0 := by simpa using hd0
  constructor
  · refine (integrable_smul_measure hne0 ENNReal.ofReal_ne_top).1 ?_
    rw [← hmeq, show (⇑e : Z → Z) = e.toHomeomorph.toMeasurableEquiv from rfl,
      integrable_map_equiv]
    exact hFi
  · have h2 : ∫ w in radiusTube R S 1, |F w| ∂μ =
        (r ^ d)⁻¹ * ∫ w in radiusTube R S r, |factorValue L q η b h w| ∂μ := by
      rw [← ENNReal.toReal_ofReal (inv_nonneg.2 hd0.le), ← smul_eq_mul, ← integral_smul_measure,
        ← hmeq]
      exact (integral_map_equiv e.toHomeomorph.toMeasurableEquiv
        fun w => |factorValue L q η b h w|).symm
    have h3 : ∫ w in radiusTube R S 1, |F w| ∂μ ≤ (r ^ d)⁻¹ * B * C' := by
      refine (integral_mono_ae hFi.norm (hgi.const_mul _) hle).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgle (by positivity)
    rw [h2, mul_assoc] at h3
    exact le_of_mul_le_mul_left h3 (inv_pos.2 hd0)

end QuantisationTheory.BVBFV.ClusterLimit

end
