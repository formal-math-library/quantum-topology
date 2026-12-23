/-
The symplectic area of a holomorphic map as an energy.
-/
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Conformal
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Area and energy

A map holomorphic on a closed convex part `C` of `ℂ` is, read in `ℝ × ℝ`, a curve on the side
`Complex.equivRealProdCLM.symm ⁻¹' C`.  Its energy there, for a field `Ω` which restricts to the
symplectic form `σ`, is the symplectic area, as the area density is non-negative for a tamed
structure and integrable on compact parts.

## Main results

* `Symplectic.GromovCompactness.isHolomorphicOn_equivRealProd`: the curve.
* `Symplectic.GromovCompactness.area_density_nonneg`, `integrableOn_area_density`.
* `Symplectic.GromovCompactness.energyOn_equivRealProd`: energy is area.
-/

open Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

/-- A closed convex part of `ℂ` with interior is a side when read in `ℝ × ℝ`. -/
theorem isSideSet_preimage {C : Set ℂ} (hC : Convex ℝ C) (hCc : IsClosed C)
    (hne : (interior C).Nonempty) : IsSideSet (Complex.equivRealProdCLM.symm ⁻¹' C) where
  convex := hC.linear_preimage (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).toLinearMap
  isClosed := hCc.preimage Complex.equivRealProdCLM.symm.continuous
  interior_nonempty := by
    rw [← ContinuousLinearEquiv.coe_toHomeomorph, ← Homeomorph.preimage_interior]
    exact hne.preimage Complex.equivRealProdCLM.symm.surjective

/-- The interior of a part of `ℂ` read in `ℝ × ℝ`. -/
theorem interior_preimage_equivRealProd (C : Set ℂ) :
    interior (Complex.equivRealProdCLM.symm ⁻¹' C) =
      Complex.equivRealProdCLM.symm ⁻¹' interior C := by
  rw [← ContinuousLinearEquiv.coe_toHomeomorph, ← Homeomorph.preimage_interior]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}
  {Ω : M → W →L[ℝ] W →L[ℝ] ℝ}
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set M}
  {u : ℂ → M} {C : Set ℂ}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A holomorphic map of a part of `ℂ` read in `ℝ × ℝ` is a curve. -/
theorem isHolomorphicOn_equivRealProd (hu : JHolomorphic.IsHolomorphicOn J u C)
    (hJ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), J x (J x ξ) = -ξ)
    (hedge : ∀ w ∈ C, w ∉ interior C → u w ∈ L) :
    IsHolomorphicOn L J (Complex.equivRealProdCLM.symm ⁻¹' C) univ
      (u ∘ Complex.equivRealProdCLM.symm) := by
  refine isHolomorphicOn_comp_conformal (g := id) hu hJ isOpen_univ differentiableOn_id
    (fun z hz => hz.2) (fun z hz => ?_) fun z hz hzi => ?_
  · rw [interior_preimage_equivRealProd] at hz
    exact hz.2
  · rw [interior_preimage_equivRealProd] at hzi
    exact hedge _ hz.2 hzi

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- At an interior point the derivatives in the embedding are images of the tangent vectors. -/
theorem fderivWithin_embedding_eq (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u C) {w : ℂ} (hw : w ∈ interior C) (x : ℂ) :
    fderivWithin ℝ (e ∘ u) C w x =
      pushTangent e (u w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w x) := by
  have hC : C ∈ 𝓝 w := mem_interior_iff_mem_nhds.1 hw
  rw [fderivWithin_of_mem_nhds hC, ← mfderiv_eq_fderiv,
    mfderiv_comp w (he.mdifferentiableAt (by simp))
      ((hu.contMDiffAt hC).mdifferentiableAt (by simp))]
  rfl

/-- The area density of a holomorphic map of a tamed structure is non-negative inside. -/
theorem area_density_nonneg (hσ : σ.IsTamed J) (hu : JHolomorphic.IsHolomorphicOn J u C) {w : ℂ}
    (hw : w ∈ interior C) :
    0 ≤ σ.toFun (u w)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I] := by
  have h := hu.apply_one (interior_subset hw)
  rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hw)] at h
  have key : ∀ a b : TangentSpace 𝓘(ℝ, E) (u w), b = J (u w) a →
      0 ≤ σ.toFun (u w) ![a, b] := by
    rintro a b rfl
    rcases eq_or_ne a 0 with ha | ha
    · exact ((σ.toFun (u w)).map_coord_zero 0 (show (![a, J (u w) a]) 0 = 0 from ha)).ge
    · exact (hσ (u w) a ha).le
  exact key _ _ h

/-- The area density of a holomorphic map is integrable on a compact convex part. -/
theorem integrableOn_area_density (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hΩ : Continuous Ω)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u C) (hC : Convex ℝ C) (hCc : IsCompact C)
    (hne : (interior C).Nonempty) :
    IntegrableOn (fun w => σ.toFun (u w)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I]) C := by
  have hf : ContDiffOn ℝ ∞ (e ∘ u) C := contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hu)
  have hd := hf.continuousOn_fderivWithin (uniqueDiffOn_convex hC hne) (by simp)
  have hc : ContinuousOn (fun w => Ω (u w) (fderivWithin ℝ (e ∘ u) C w 1)
      (fderivWithin ℝ (e ∘ u) C w Complex.I)) C :=
    ((hΩ.comp_continuousOn hu.continuousOn).clm_apply
      (hd.clm_apply continuousOn_const)).clm_apply (hd.clm_apply continuousOn_const)
  have hae : interior C =ᵐ[(volume : Measure ℂ)] C :=
    interior_ae_eq_of_null_frontier (hC.addHaar_frontier volume)
  refine IntegrableOn.congr_set_ae ?_ hae.symm
  refine ((hc.integrableOn_compact hCc).mono_set interior_subset).congr_fun (fun w hw => ?_)
    measurableSet_interior
  show Ω (u w) (fderivWithin ℝ (e ∘ u) C w 1) (fderivWithin ℝ (e ∘ u) C w Complex.I) = _
  rw [fderivWithin_embedding_eq he hu hw, fderivWithin_embedding_eq he hu hw]
  exact hΩσ _ _ _

/-- The energy density of the curve is the area density. -/
theorem energyDensity_equivRealProd (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u C) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ∈ interior C) :
    energyDensity Ω e (Complex.equivRealProdCLM.symm ⁻¹' C) (u ∘ Complex.equivRealProdCLM.symm) z =
      σ.toFun (u (Complex.equivRealProdCLM.symm z))
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (Complex.equivRealProdCLM.symm z) (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (Complex.equivRealProdCLM.symm z) Complex.I] := by
  have hw : C ∈ 𝓝 (Complex.equivRealProdCLM.symm z) := mem_interior_iff_mem_nhds.1 hz
  have hd : DifferentiableAt ℝ (e ∘ u) (Complex.equivRealProdCLM.symm z) :=
    ((he.comp_contMDiffOn hu).contMDiffAt hw).mdifferentiableAt (by simp) |>.differentiableAt
  have h1 : ∀ x : ℝ × ℝ, fderivWithin ℝ (e ∘ u ∘ Complex.equivRealProdCLM.symm)
      (Complex.equivRealProdCLM.symm ⁻¹' C) z x =
        fderivWithin ℝ (e ∘ u) C (Complex.equivRealProdCLM.symm z)
          (Complex.equivRealProdCLM.symm x) := fun x => by
    rw [fderivWithin_of_mem_nhds
      (Complex.equivRealProdCLM.symm.continuous.continuousAt.preimage_mem_nhds hw),
      fderivWithin_of_mem_nhds hw, ← Function.comp_assoc,
      (hd.hasFDerivAt.comp z Complex.equivRealProdCLM.symm.hasFDerivAt).fderiv]
    rfl
  have hone : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = 1 := by
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  have hI : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
    apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
  unfold energyDensity
  rw [h1, h1, hone, hI, fderivWithin_embedding_eq he hu hz, fderivWithin_embedding_eq he hu hz]
  exact hΩσ _ _ _

/-- The energy of the curve on a part is the lower integral of the area density there. -/
theorem energyOn_equivRealProd_eq_lintegral (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ u C) (hC : Convex ℝ C) {A : Set ℂ}
    (hA : MeasurableSet A) (hAC : A ⊆ C) :
    energyOn Ω e (Complex.equivRealProdCLM.symm ⁻¹' C) (u ∘ Complex.equivRealProdCLM.symm)
        (Complex.equivRealProdCLM.symm ⁻¹' A) = ∫⁻ w in A, ENNReal.ofReal (σ.toFun (u w)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I]) := by
  set q := Complex.equivRealProdCLM.symm
  have hq : MeasurePreserving q := Complex.volume_preserving_equiv_real_prod.symm _
  have hqe : MeasurableEmbedding q := q.toHomeomorph.measurableEmbedding
  have hae : interior C =ᵐ[(volume : Measure ℂ)] C :=
    interior_ae_eq_of_null_frontier (hC.addHaar_frontier volume)
  have hset : (interior C ∩ A : Set ℂ) =ᵐ[(volume : Measure ℂ)] A := by
    have := ae_eq_set_inter hae (EventuallyEq.refl _ A)
    rwa [inter_eq_self_of_subset_right hAC] at this
  have hsetq : ((q ⁻¹' interior C) ∩ (q ⁻¹' A) : Set (ℝ × ℝ)) =ᵐ[volume]
      ((q ⁻¹' C) ∩ (q ⁻¹' A) : Set (ℝ × ℝ)) := by
    rw [← preimage_inter, ← preimage_inter]
    exact hq.quasiMeasurePreserving.preimage_ae_eq (ae_eq_set_inter hae (EventuallyEq.refl _ A))
  set ρ : ℂ → ℝ := fun w => σ.toFun (u w)
    ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I]
  calc ∫⁻ z in (q ⁻¹' C) ∩ (q ⁻¹' A), ENNReal.ofReal (energyDensity Ω e (q ⁻¹' C) (u ∘ q) z)
      = ∫⁻ z in q ⁻¹' (interior C ∩ A),
          ENNReal.ofReal (energyDensity Ω e (q ⁻¹' C) (u ∘ q) z) := by
        rw [preimage_inter]; exact (setLIntegral_congr hsetq).symm
    _ = ∫⁻ z in q ⁻¹' (interior C ∩ A), ENNReal.ofReal (ρ (q z)) :=
        setLIntegral_congr_fun ((measurableSet_interior.inter hA).preimage hq.measurable)
          fun z hz => congrArg ENNReal.ofReal (energyDensity_equivRealProd he hΩσ hu hz.1)
    _ = ∫⁻ w in interior C ∩ A, ENNReal.ofReal (ρ w) :=
        hq.setLIntegral_comp_preimage_emb hqe (fun w => ENNReal.ofReal (ρ w)) _
    _ = ∫⁻ w in A, ENNReal.ofReal (ρ w) := setLIntegral_congr hset

/-- **Energy is area.**  The energy of the curve on a part is the symplectic area of the map on
the corresponding part of `C`, if the area density is integrable there. -/
theorem energyOn_equivRealProd (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hσ : σ.IsTamed J) (hu : JHolomorphic.IsHolomorphicOn J u C) (hC : Convex ℝ C) {A : Set ℂ}
    (hA : MeasurableSet A) (hAC : A ⊆ C) (hint : IntegrableOn (fun w => σ.toFun (u w)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I]) A) :
    energyOn Ω e (Complex.equivRealProdCLM.symm ⁻¹' C) (u ∘ Complex.equivRealProdCLM.symm)
        (Complex.equivRealProdCLM.symm ⁻¹' A) = ENNReal.ofReal (σ.area u A) ∧
      0 ≤ σ.area u A := by
  have hae : interior C =ᵐ[(volume : Measure ℂ)] C :=
    interior_ae_eq_of_null_frontier (hC.addHaar_frontier volume)
  have hset : (interior C ∩ A : Set ℂ) =ᵐ[(volume : Measure ℂ)] A := by
    have := ae_eq_set_inter hae (EventuallyEq.refl _ A)
    rwa [inter_eq_self_of_subset_right hAC] at this
  have hnn : 0 ≤ᵐ[volume.restrict A] fun w => σ.toFun (u w)
      ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w Complex.I] := by
    rw [← Measure.restrict_congr_set hset]
    exact (ae_restrict_iff' (measurableSet_interior.inter hA)).2
      (Eventually.of_forall fun w hw => area_density_nonneg hσ hu hw.1)
  refine ⟨?_, setIntegral_nonneg_of_ae_restrict hnn⟩
  rw [SymplecticForm.area, ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact energyOn_equivRealProd_eq_lintegral he hΩσ hu.1 hC hA hAC

end Symplectic.GromovCompactness
