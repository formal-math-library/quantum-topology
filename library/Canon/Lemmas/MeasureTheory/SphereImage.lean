/-
Areas of parametrised parts of the unit sphere.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Areas of parametrised parts of the unit sphere

Let `f` be a differentiable injective map from a measurable subset of a finite-dimensional space to
another such space, and let `J` be the ratio of the volumes of parallelepipeds under its derivative.
The volume of the image is the integral of `J` if the spaces have the same dimension.  If `f` has
values in the unit sphere of a space with one more dimension, the same holds for the area, where one
adds `f x` to the edges of the parallelepipeds.  More generally `f` may have values in the product
of a vector space and a unit sphere.
-/

open Set Module
open scoped ENNReal Pointwise

namespace MeasureTheory

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  (μ : Measure E) [Fintype ι]

/-- The volume of a box with a parallelepiped as its base. -/
theorem prod_parallelepiped_option [SFinite μ] (v : ι → E) {t : ℝ} (ht : 0 < t) :
    (volume : Measure ℝ).prod μ (parallelepiped fun i : Option ι =>
      i.elim ((t, 0) : ℝ × E) fun i => (0, v i)) = ENNReal.ofReal t * μ (parallelepiped v) := by
  have h : (parallelepiped fun i : Option ι => i.elim ((t, 0) : ℝ × E) fun i => (0, v i)) =
      Icc 0 t ×ˢ parallelepiped v := by
    ext ⟨a, x⟩
    simp only [mem_parallelepiped_iff, Fintype.sum_option, mem_prod, Option.elim, Prod.ext_iff,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum,
      smul_zero, Finset.sum_const_zero, add_zero, zero_add, smul_eq_mul, mul_zero]
    constructor
    · rintro ⟨c, hc, rfl, rfl⟩
      exact ⟨⟨mul_nonneg (hc.1 none) ht.le, mul_le_of_le_one_left ht.le (hc.2 none)⟩,
        fun i => c (some i), ⟨fun i => hc.1 _, fun i => hc.2 _⟩, rfl⟩
    · rintro ⟨ha, c, hc, rfl⟩
      refine ⟨fun i => i.elim (a / t) c, ⟨?_, ?_⟩, (div_mul_cancel₀ _ ht.ne').symm, rfl⟩
      · exact Option.forall.2 ⟨div_nonneg ha.1 ht.le, hc.1⟩
      · exact Option.forall.2 ⟨(div_le_one ht).2 ha.2, hc.2⟩
  rw [h, Measure.prod_prod, Real.volume_Icc, sub_zero]

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {s : Set E}
  (hs : MeasurableSet s) (ν : Measure F) [ν.IsAddHaarMeasure] {J : E → ℝ≥0∞}
include hs

/-- **Change of variables between spaces of the same dimension.** The density is the ratio of the
volumes of parallelepipeds. -/
theorem addHaar_image_eq_lintegral {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hi : InjOn f s)
    (hd : finrank ℝ E = finrank ℝ F) (hJ : ∀ x ∈ s, ∃ v : ι → E, μ (parallelepiped v) ≠ 0 ∧
      ν (parallelepiped (f' x ∘ v)) = J x * μ (parallelepiped v)) :
    ν (f '' s) = ∫⁻ x in s, J x ∂μ := by
  let e : E ≃L[ℝ] F := .ofFinrankEq hd
  have := e.isAddHaarMeasure_map μ
  set k := ν.addHaarScalarFactor (μ.map e)
  have h0 : ν = k • μ.map e := Measure.isAddLeftInvariant_eq_smul ν _
  have h1 (t : Set E) : ν (e '' t) = k * μ t := by
    rw [h0, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    refine congrArg _ ((e.toHomeomorph.toMeasurableEquiv.map_apply _).trans (congrArg μ ?_))
    exact preimage_image_eq _ e.injective
  have h2 (t : Set E) (g : E → F) : ν (g '' t) = k * μ ((e.symm ∘ g) '' t) := by
    rw [← h1, ← image_comp, ← Function.comp_assoc]
    congr 1
    ext x
    simp
  rw [h2, ← lintegral_abs_det_fderiv_eq_addHaar_image μ hs
    (f' := fun x => (e.symm : F →L[ℝ] E) ∘L f' x)
    (fun x hx => e.symm.hasFDerivAt.comp_hasFDerivWithinAt x (hf x hx))
    (e.symm.injective.comp_injOn hi), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_congr_fun hs fun x hx => ?_
  obtain ⟨v, hv, hvJ⟩ := hJ x hx
  have hv' : μ (parallelepiped v) ≠ ⊤ :=
    (isCompact_Icc.image (by fun_prop : Continuous fun t : ι → ℝ => ∑ i, t i • v i)).measure_ne_top
  have h3 := image_parallelepiped (f' x).toLinearMap v
  refine (ENNReal.mul_left_inj hv hv').1 (.trans ?_ hvJ)
  rw [mul_assoc, ← Measure.addHaar_image_continuousLinearMap, ← ContinuousLinearMap.coe_coe (f' x),
    ← h3, h2]
  rfl

section Product

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (ρ : Measure P) [ρ.IsAddHaarMeasure] {f : E → P × F}
  {f' : E → E →L[ℝ] P × F} (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hi : InjOn f s) {n : ℕ}
  (hF : finrank ℝ F = n + 1) (hd : finrank ℝ E = finrank ℝ P + n) (h1 : ∀ x ∈ s, ‖(f x).2‖ = 1)
  (hJm : AEMeasurable J (μ.restrict s)) (hJ : ∀ x ∈ s, ∃ v : ι → E, μ (parallelepiped v) ≠ 0 ∧
    ρ.prod ν (parallelepiped fun i : Option ι => i.elim (0, (f x).2) fun i => f' x (v i)) =
      J x * μ (parallelepiped v))
include hf hi hF hd h1 hJm hJ

/-- **The volume of a part of the product of a vector space and a unit sphere**, which is
parametrised by a set `s`. -/
theorem prod_toSphere_image_eq_lintegral :
    ρ.prod (ν.toSphere.map Subtype.val) (f '' s) = ∫⁻ x in s, J x ∂μ := by
  have hfs : MeasurableSet (f '' s) :=
    hs.image_of_continuousOn_injOn (fun x hx => (hf x hx).continuousWithinAt) hi
  -- the rays to the image within the unit ball
  let g (r : ℝ × E) : P × F := ((f r.2).1, r.1 • (f r.2).2)
  let g' (r : ℝ × E) : ℝ × E →L[ℝ] P × F :=
    ((ContinuousLinearMap.fst ℝ P F ∘L f' r.2) ∘L .snd ℝ ℝ E).prod
      (r.1 • ((ContinuousLinearMap.snd ℝ P F ∘L f' r.2) ∘L .snd ℝ ℝ E) +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (f r.2).2)
  have hg : ∀ r ∈ Ioo (0 : ℝ) 1 ×ˢ s, HasFDerivWithinAt g (g' r) (Ioo 0 1 ×ˢ s) r := fun r hr => by
    have h2 : HasFDerivWithinAt (fun r : ℝ × E => f r.2) (f' r.2 ∘L .snd ℝ ℝ E) (Ioo 0 1 ×ˢ s) r :=
      (hf r.2 hr.2).comp r hasFDerivWithinAt_snd fun r hr => hr.2
    exact h2.fst.prodMk (hasFDerivWithinAt_fst.smul h2.snd)
  have hgi : InjOn g (Ioo 0 1 ×ˢ s) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩ ⟨t', x'⟩ ⟨ht', hx'⟩ h
    obtain ⟨h0, h⟩ := Prod.ext_iff.1 h
    dsimp only [g] at ht ht' hx hx' h h0
    have h2 := congrArg norm h
    rw [norm_smul, norm_smul, h1 x hx, h1 x' hx', Real.norm_of_nonneg ht.1.le,
      Real.norm_of_nonneg ht'.1.le, mul_one, mul_one] at h2
    rw [← h2] at h
    rw [h2, hi hx hx' (Prod.ext h0 (smul_right_injective F ht.1.ne' h))]
  have hgs : MeasurableSet (g '' Ioo 0 1 ×ˢ s) := (measurableSet_Ioo.prod
    hs).image_of_continuousOn_injOn (fun r hr => (hg r hr).continuousWithinAt) hgi
  have h2 (a : P) : ν.toSphere.map Subtype.val (Prod.mk a ⁻¹' (f '' s)) =
      finrank ℝ F * ν (Prod.mk a ⁻¹' (g '' Ioo 0 1 ×ˢ s)) := by
    have h3 : MeasurableSet (Prod.mk a ⁻¹' (f '' s)) := measurable_prodMk_left hfs
    rw [Measure.map_apply measurable_subtype_coe h3,
      Measure.toSphere_apply' _ (measurable_subtype_coe h3), Subtype.image_preimage_coe]
    congr 2
    ext y
    simp only [mem_smul, mem_inter_iff, mem_preimage, mem_image, mem_prod, Prod.exists, g,
      Prod.mk.injEq]
    constructor
    · rintro ⟨t, ht, y, ⟨-, x, hx, hxy⟩, rfl⟩
      exact ⟨t, x, ⟨ht, hx⟩, by rw [hxy], by rw [hxy]⟩
    · rintro ⟨t, x, ⟨ht, hx⟩, rfl, rfl⟩
      exact ⟨t, ht, _, ⟨mem_sphere_zero_iff_norm.2 (h1 x hx), x, hx, rfl⟩, rfl⟩
  have h3 : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ n) =
      ENNReal.ofReal (finrank ℝ F : ℝ)⁻¹ := by
    rw [← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow, hF]
    · simp
    · exact (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => pow_nonneg ht.1.le _
  have h4 : (finrank ℝ F : ℝ≥0∞) * ENNReal.ofReal (finrank ℝ F : ℝ)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ (by
      rw [hF]; positivity), ENNReal.ofReal_one]
  have h5 : ρ.prod ν (g '' Ioo 0 1 ×ˢ s) =
      ∫⁻ r in Ioo 0 1 ×ˢ s, ENNReal.ofReal (r.1 ^ n) * J r.2 ∂(volume.prod μ) := by
    refine addHaar_image_eq_lintegral (ι := Option ι) _ (measurableSet_Ioo.prod hs) _ hg hgi
      (by rw [finrank_prod, finrank_prod, finrank_self, hd, hF]; omega) ?_
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    dsimp only at ht hx
    obtain ⟨v, hv, hvJ⟩ := hJ x hx
    refine ⟨fun i => i.elim (t, 0) fun i => (0, v i), ?_, ?_⟩
    · rw [prod_parallelepiped_option μ v ht.1]
      exact mul_ne_zero (ENNReal.ofReal_pos.2 ht.1).ne' hv
    · let L : P × F →ₗ[ℝ] P × F := .prodMap .id (t • .id)
      have h6 := image_parallelepiped L
        fun i : Option ι => i.elim (0, (f x).2) fun i => f' x (v i)
      rw [prod_parallelepiped_option μ v ht.1]
      refine (congrArg (ρ.prod ν) (Eq.trans (congrArg parallelepiped (funext fun i => ?_))
        h6.symm)).trans ?_
      · rcases i with _ | i <;> simp [g', L]
      · refine (Measure.addHaar_image_linearMap _ L _).trans ?_
        rw [hvJ, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
          one_mul, mul_one, abs_of_nonneg (pow_nonneg ht.1.le _), hF, pow_succ,
          ENNReal.ofReal_mul (pow_nonneg ht.1.le _)]
        ring
  rw [Measure.prod_apply hfs, lintegral_congr h2,
    lintegral_const_mul _ (measurable_measure_prodMk_left hgs), ← Measure.prod_apply hgs, h5,
    ← Measure.prod_restrict, lintegral_prod_mul (f := fun t => ENNReal.ofReal (t ^ n))
      (by fun_prop) hJm, h3, ← mul_assoc, h4, one_mul]

/-- Integrals over a part of the product of a vector space and a unit sphere, which is parametrised
by a set `s`. -/
theorem setLIntegral_prod_toSphere_image {g : P × F → ℝ≥0∞}
    (hg : AEMeasurable g ((ρ.prod (ν.toSphere.map Subtype.val)).restrict (f '' s))) :
    ∫⁻ y in f '' s, g y ∂ρ.prod (ν.toSphere.map Subtype.val) = ∫⁻ x in s, J x * g (f x) ∂μ := by
  have hc : ContinuousOn f s := fun x hx => (hf x hx).continuousWithinAt
  have hm : AEMeasurable f ((μ.restrict s).withDensity J) :=
    (hc.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)
  have h2 : ((μ.restrict s).withDensity J).map f =
      (ρ.prod (ν.toSphere.map Subtype.val)).restrict (f '' s) := by
    ext B hB
    have h3 : MeasurableSet (s ∩ f ⁻¹' B) := Subtype.image_preimage_coe s (f ⁻¹' B) ▸
      hs.subtype_image ((continuousOn_iff_continuous_domRestrict.1 hc).measurable hB)
    rw [Measure.map_apply_of_aemeasurable hm hB, withDensity_apply', Measure.restrict_restrict' hs,
      inter_comm, ← prod_toSphere_image_eq_lintegral μ h3 ν ρ
        (fun x hx => (hf x hx.1).mono inter_subset_left) (hi.mono inter_subset_left) hF hd
        (fun x hx => h1 x hx.1) (hJm.mono_set inter_subset_left) fun x hx => hJ x hx.1,
      image_inter_preimage, Measure.restrict_apply hB, inter_comm]
  rw [← h2] at hg ⊢
  exact (lintegral_map' hg hm).trans
    (lintegral_withDensity_eq_lintegral_mul₀' hJm (hg.comp_aemeasurable hm))

end Product

/-- **Integrals over a part of the unit sphere**, which is parametrised by a set `s`. -/
theorem setLIntegral_toSphere_image {f : E → F} {f' : E → E →L[ℝ] F}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hi : InjOn f s)
    (hd : finrank ℝ F = finrank ℝ E + 1) (h1 : ∀ x ∈ s, ‖f x‖ = 1)
    (hJm : AEMeasurable J (μ.restrict s)) (hJ : ∀ x ∈ s, ∃ v : ι → E, μ (parallelepiped v) ≠ 0 ∧
      ν (parallelepiped fun i : Option ι => i.elim (f x) fun i => f' x (v i)) =
        J x * μ (parallelepiped v)) {g : F → ℝ≥0∞}
    (hg : AEMeasurable g ((ν.toSphere.map Subtype.val).restrict (f '' s))) :
    ∫⁻ y in f '' s, g y ∂ν.toSphere.map Subtype.val = ∫⁻ x in s, J x * g (f x) ∂μ := by
  let Z := Fin 0 → ℝ
  have h2 : MeasurableEmbedding (Prod.mk (0 : Z) : F → Z × F) := measurableEmbedding_prodMk_left 0
  have h3 (m : Measure F) [SFinite m] : (volume : Measure Z).prod m = m.map (Prod.mk 0) := by
    rw [Measure.volume_pi_eq_dirac (0 : Z), Measure.dirac_prod]
  have h4 : ((volume : Measure Z).prod (ν.toSphere.map Subtype.val)).restrict
      ((fun x => (0, f x)) '' s) = ((ν.toSphere.map Subtype.val).restrict (f '' s)).map
        (Prod.mk 0) := by
    rw [h3, h2.restrict_map, ← image_image, preimage_image_eq _ h2.injective]
  have h5 := setLIntegral_prod_toSphere_image (ι := ι) (f := fun x => ((0 : Z), f x)) (J := J)
    (f' := fun x => (0 : E →L[ℝ] Z).prod (f' x)) (g := fun y => g y.2) μ hs ν (volume : Measure Z)
    (fun x hx => (hasFDerivWithinAt_const _ _ _).prodMk (hf x hx))
    (fun x hx y hy h => hi hx hy (congrArg Prod.snd h)) hd (by simp [Z]) h1 hJm (fun x hx => ?_)
    (h4 ▸ h2.aemeasurable_map_iff.2 hg)
  · rwa [h4, h2.lintegral_map] at h5
  · obtain ⟨v, hv, h5⟩ := hJ x hx
    refine ⟨v, hv, .trans ?_ h5⟩
    have h6 := image_parallelepiped (LinearMap.inr ℝ Z F)
      fun i : Option ι => i.elim (f x) fun i => f' x (v i)
    rw [h3, h2.map_apply]
    refine congrArg ν (.trans (congrArg _ (.trans (congrArg parallelepiped (funext fun i => ?_))
      h6.symm)) (preimage_image_eq _ h2.injective))
    rcases i with _ | i <;> rfl

end MeasureTheory
