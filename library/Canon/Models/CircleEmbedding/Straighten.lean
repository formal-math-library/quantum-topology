import Canon.Models.CircleEmbedding.Prelude
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

namespace KnotEmbedding

open Function Set Topology

open scoped ContDiff

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E¹" => EuclideanSpace ℝ (Fin 1)
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- An injective linear map `D : ℝ¹ → ℝ³` extends to a linear equivalence `ℝ¹ × ℝ² ≃ ℝ³` of the
form `(u, w) ↦ D u + L w`: the map `L` sends `ℝ²` onto a complement of the line `D ℝ¹`. -/
theorem exists_equiv_extending (D : E¹ →L[ℝ] ℝ³) (hD : Injective D) :
    ∃ (L : E² →L[ℝ] ℝ³) (T : (E¹ × E²) ≃L[ℝ] ℝ³), ∀ p, T p = D p.1 + L p.2 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (D : E¹ →ₗ[ℝ] ℝ³))
  have hr : Module.finrank ℝ (LinearMap.range (D : E¹ →ₗ[ℝ] ℝ³)) = 1 := by
    rw [LinearMap.finrank_range_of_inj hD, finrank_euclideanSpace_fin]
  have hC2 : Module.finrank ℝ E² = Module.finrank ℝ C := by
    have h := Submodule.finrank_add_eq_of_isCompl hC
    rw [hr, finrank_euclideanSpace_fin] at h
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨j⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hC2
  let L : E² →L[ℝ] ℝ³ := LinearMap.toContinuousLinearMap (C.subtype ∘ₗ (j : E² →ₗ[ℝ] C))
  let M : (E¹ × E²) →ₗ[ℝ] ℝ³ := LinearMap.coprod (D : E¹ →ₗ[ℝ] ℝ³) (L : E² →ₗ[ℝ] ℝ³)
  have hM : Injective M := by
    refine (injective_iff_map_eq_zero M).2 ?_
    rintro ⟨u, w⟩ h
    have h' : D u + (j w : ℝ³) = 0 := h
    have hmem : D u ∈ LinearMap.range (D : E¹ →ₗ[ℝ] ℝ³) ⊓ C :=
      ⟨⟨u, rfl⟩, by rw [eq_neg_of_add_eq_zero_left h']; exact C.neg_mem (j w).2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have hu : u = 0 := hD (by rw [hmem, map_zero])
    have hw : (j w : ℝ³) = 0 := by rw [← h', hmem, zero_add]
    have hw' : w = 0 := j.injective (Subtype.ext (by rw [hw, map_zero]; rfl))
    rw [hu, hw']
    rfl
  have hdim : Module.finrank ℝ (E¹ × E²) = Module.finrank ℝ ℝ³ := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  exact ⟨L, (LinearMap.linearEquivOfInjective M hM hdim).toContinuousLinearEquiv,
    fun p => rfl⟩

/-- The calculus core of the immersion step: a curve in `ℝ³`, smooth on an open set of `ℝ¹`,
with injective derivative at a point, is straightened near that point by a smooth chart of `ℝ³`
with smooth inverse. -/
theorem straightenCurve : StraightenCurve := by
  intro c U u₀ hU hu₀ hc hinj
  obtain ⟨L, T, hT⟩ := exists_equiv_extending (fderiv ℝ c u₀) hinj
  let Φ : E¹ × E² → ℝ³ := fun p => c p.1 + L p.2
  have hO : IsOpen (U ×ˢ (univ : Set E²)) := hU.prod isOpen_univ
  have hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ univ) :=
    (hc.comp contDiffOn_fst fun p hp => hp.1).add (L.contDiff.comp contDiff_snd).contDiffOn
  have hΦd : ∀ p ∈ U ×ˢ (univ : Set E²), HasStrictFDerivAt Φ (fderiv ℝ Φ p) p := fun p hp =>
    (hΦ.contDiffAt (hO.mem_nhds hp)).hasStrictFDerivAt (by simp)
  have hcu : DifferentiableAt ℝ c u₀ :=
    (hc.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp)
  have hfd : fderiv ℝ Φ (u₀, 0) = (T : E¹ × E² →L[ℝ] ℝ³) := by
    have h := (hcu.hasFDerivAt.comp (u₀, (0 : E²)) (hasFDerivAt_fst (p := (u₀, (0 : E²))))).add
      (L.hasFDerivAt.comp (u₀, (0 : E²)) (hasFDerivAt_snd (p := (u₀, (0 : E²)))))
    rw [(show HasFDerivAt Φ _ (u₀, 0) from h).fderiv]
    exact ContinuousLinearMap.ext fun p => by simp [hT]
  have ha : (u₀, (0 : E²)) ∈ U ×ˢ (univ : Set E²) := ⟨hu₀, trivial⟩
  have hs : HasStrictFDerivAt Φ (T : E¹ × E² →L[ℝ] ℝ³) (u₀, 0) :=
    (hΦd _ ha).congr_fderiv hfd
  let S : Set (E¹ × E²) := (U ×ˢ univ) ∩ fderiv ℝ Φ ⁻¹'
    range ((↑) : ((E¹ × E²) ≃L[ℝ] ℝ³) → (E¹ × E²) →L[ℝ] ℝ³)
  have hSo : IsOpen S :=
    (hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
      ContinuousLinearEquiv.isOpen
  let Φ₁ := (hs.toOpenPartialHomeomorph Φ).restrOpen S hSo
  have hcoe : (Φ₁ : E¹ × E² → ℝ³) = Φ := rfl
  have hsrc : Φ₁.source ⊆ S := fun p hp => hp.2
  have haS : (u₀, (0 : E²)) ∈ Φ₁.source :=
    ⟨hs.mem_toOpenPartialHomeomorph_source, ha, T, hfd.symm⟩
  let ψ := Φ₁.symm.transHomeomorph T.toHomeomorph
  refine ⟨ψ, T, ?_, ?_, ?_⟩
  · intro y hy
    have hp : Φ₁.symm y ∈ S := hsrc (Φ₁.map_target hy)
    obtain ⟨e', he'⟩ := hp.2
    have hder : HasFDerivAt Φ₁ (e' : E¹ × E² →L[ℝ] ℝ³) (Φ₁.symm y) := by
      rw [hcoe, he']
      exact (hΦd _ hp.1).hasFDerivAt
    have hcd : ContDiffAt ℝ ∞ Φ₁ (Φ₁.symm y) := hΦ.contDiffAt (hO.mem_nhds hp.1)
    exact (T.contDiff.contDiffAt.comp y (Φ₁.contDiffAt_symm hy hder hcd)).contDiffWithinAt
  · have h : ContDiffOn ℝ ∞ (fun x => Φ (T.symm x)) (T.symm ⁻¹' Φ₁.source) :=
      (hΦ.mono fun p hp => (hsrc hp).1).comp T.symm.contDiff.contDiffOn fun x hx => hx
    exact h
  · have hn : ∀ᶠ u in 𝓝 u₀, (u, (0 : E²)) ∈ Φ₁.source :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (Φ₁.open_source.mem_nhds haS)
    filter_upwards [hn] with u hu
    have hΦu : Φ₁ (u, 0) = c u := by
      rw [hcoe]
      simp [Φ]
    refine ⟨hΦu ▸ Φ₁.map_source hu, ?_⟩
    change T (Φ₁.symm (c u)) = T (u, 0)
    rw [← hΦu, Φ₁.left_inv hu]

end KnotEmbedding
