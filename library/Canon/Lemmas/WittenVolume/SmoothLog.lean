/-
A smooth logarithm in coordinates of the Lie algebra of a compact group of matrices.
-/
import Canon.Lemmas.WittenVolume.ExpHaar
import Canon.Lemmas.WittenVolume.Relator
import Canon.Lemmas.SU2Rep.SliceMap

/-!
# Smooth exponential coordinates

In a basis of the Lie algebra of a compact group embedded in a normed algebra the exponential is
a diffeomorphism of an open set of coordinates onto an open set of the group, whose inverse is
the restriction of a smooth map on an open set of the algebra.

## Main statements

* `WittenVolume.exists_smoothLog`: the smooth logarithm in coordinates.
-/

open Filter Topology NormedSpace
open scoped ContDiff

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* 𝔸}
  (hι : Continuous ι) (hinj : Function.Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {ν : Type*} [Fintype ν] (bs : Module.Basis ν ℝ 𝔤)
  {ec : (ν → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w))

omit [TopologicalSpace G] [CompactSpace G] in
/-- The exponential in coordinates is smooth as a map to the algebra. -/
theorem contDiff_exp_ofCoord : ContDiff ℝ ∞ fun w => exp (ofCoordCLM bs w) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  exact (contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt).comp
    (ofCoordCLM bs).contDiff

include hι hinj h𝔤 hec in
/-- **The smooth logarithm.** -/
theorem exists_smoothLog : ∃ (O : Set 𝔸) (U : Set (ν → ℝ)) (lg : 𝔸 → ν → ℝ),
    IsOpen O ∧ (1 : 𝔸) ∈ O ∧ IsOpen U ∧ (0 : ν → ℝ) ∈ U ∧ ContDiffOn ℝ ∞ lg O ∧
      (∀ w ∈ U, exp (ofCoordCLM bs w) ∈ O ∧ lg (exp (ofCoordCLM bs w)) = w) ∧
      ∀ z, ι z ∈ O → lg (ι z) ∈ U ∧ ec (lg (ι z)) = z := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  set L : 𝔤 ≃L[ℝ] (ν → ℝ) := bs.equivFun.toContinuousLinearEquiv
  set q : 𝔸 → ν → ℝ := fun a => L (proj 𝔤 (a - 1)) with hq
  have hqc : ContDiff ℝ ∞ q :=
    L.contDiff.comp ((proj 𝔤).contDiff.comp (contDiff_id.sub contDiff_const))
  set Q : (ν → ℝ) → ν → ℝ := fun w => q (exp (ofCoordCLM bs w)) with hQ
  have hQc : ContDiff ℝ ∞ Q := hqc.comp (contDiff_exp_ofCoord bs)
  have hQd : HasFDerivAt Q (ContinuousLinearMap.id ℝ (ν → ℝ)) 0 := by
    have h₁ : HasFDerivAt (fun w => exp (ofCoordCLM bs w)) (ofCoordCLM bs) 0 := by
      have h := (show HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (ofCoordCLM bs 0) by
        rw [map_zero]; exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt).comp
        (0 : ν → ℝ) (ofCoordCLM bs).hasFDerivAt
      exact h.congr_fderiv (ContinuousLinearMap.ext fun w => rfl)
    have h₂ := ((L : 𝔤 →L[ℝ] (ν → ℝ)).comp (proj 𝔤)).hasFDerivAt.comp (0 : ν → ℝ)
      (h₁.sub_const 1)
    refine h₂.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    show L (proj 𝔤 (ofCoordCLM bs w)) = w
    rw [show ofCoordCLM bs w = ((bs.equivFun.symm w : 𝔤) : 𝔸) from rfl, proj_apply]
    exact bs.equivFun.apply_symm_apply w
  have hbij : Function.Bijective (fderiv ℝ Q 0) := by
    rw [hQd.fderiv]
    exact Function.bijective_id
  obtain ⟨e, he0, -, hee, hes⟩ := SU2Rep.exists_openPartialHomeomorph_of_bijective_fderiv
    isOpen_univ hQc.contDiffOn (Set.mem_univ 0) hbij
  have heE : ∀ X : 𝔤, ι (ec (L X)) = exp (X : 𝔸) := fun X => by
    rw [hec]
    congr 1
    show ((bs.equivFun.symm (bs.equivFun X) : 𝔤) : 𝔸) = X
    rw [LinearEquiv.symm_apply_apply]
  obtain ⟨U₀, hU₀o, -, hU₀0, hW₀, l', hl', hld⟩ :=
    exists_expChart hι hinj h𝔤 (e := fun X => ec (L X)) heE
  set s : Set (ν → ℝ) := e.source ∩ L.symm ⁻¹' U₀
  have hso : IsOpen s := e.open_source.inter (hU₀o.preimage L.symm.continuous)
  set W := (fun X => ec (L X)) '' U₀
  have himage : ec '' s = W ∩ (fun z => L (l' (ι z))) ⁻¹' s := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨⟨L.symm w, hw.2, by simp⟩, ?_⟩
      show L (l' (ι (ec w))) ∈ s
      rw [← L.apply_symm_apply w, heE, hl' _ hw.2, L.apply_symm_apply]
      exact hw
    · rintro ⟨⟨X, hX, rfl⟩, hz⟩
      refine ⟨L X, ?_, rfl⟩
      simpa [heE, hl' X hX] using hz
  have himo : IsOpen (ec '' s) := by
    rw [himage]
    refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) hW₀ hso
    exact (L.continuous.continuousAt.comp
      ((hld z hz).1.continuousAt.comp hι.continuousAt)).continuousWithinAt
  obtain ⟨O₂, hO₂, hO₂e⟩ := (hι.isClosedEmbedding hinj).isInducing.isOpen_iff.1 himo
  have hleft : ∀ w ∈ e.source, e.symm (q (exp (ofCoordCLM bs w))) = w := fun w hw => by
    rw [show q (exp (ofCoordCLM bs w)) = e w from (hee w).symm]
    exact e.left_inv hw
  have hecw : ∀ w ∈ s, exp (ofCoordCLM bs w) ∈ O₂ := fun w hw => by
    have h : ec w ∈ ι ⁻¹' O₂ := hO₂e ▸ Set.mem_image_of_mem ec hw
    rwa [Set.mem_preimage, hec] at h
  refine ⟨O₂ ∩ q ⁻¹' e.target, s ∩ (fun w => exp (ofCoordCLM bs w)) ⁻¹' (O₂ ∩ q ⁻¹' e.target),
    fun a => e.symm (q a), hO₂.inter (e.open_target.preimage hqc.continuous), ?_,
    hso.inter ((hO₂.inter (e.open_target.preimage hqc.continuous)).preimage
      (contDiff_exp_ofCoord bs).continuous), ?_,
    (hes.comp hqc.contDiffOn fun a ha => ha.2), fun w hw => ⟨hw.2, hleft w hw.1.1⟩,
    fun z hz => ?_⟩
  · have h0 : (0 : ν → ℝ) ∈ s := ⟨he0, by simpa using hU₀0⟩
    have h1 := hecw 0 h0
    simp only [map_zero, exp_zero] at h1
    refine ⟨h1, ?_⟩
    have := e.map_source he0
    rw [hee] at this
    simpa [hQ] using this
  · have h0 : (0 : ν → ℝ) ∈ s := ⟨he0, by simpa using hU₀0⟩
    refine ⟨h0, hecw 0 h0, ?_⟩
    have := e.map_source he0
    rwa [hee] at this
  · obtain ⟨w, hw, rfl⟩ : z ∈ ec '' s := hO₂e ▸ hz.1
    rw [hec] at hz
    simp only [hec, hleft w hw.1]
    exact ⟨⟨hw, hz⟩, trivial⟩

end WittenVolume
