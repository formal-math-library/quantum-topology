/-
Continuous maps of vector bundles that are isomorphisms on the fibres.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.VectorBundle.Basic

/-!
# Fibrewise isomorphisms onto a vector bundle

Let `E` be a real vector bundle over `B` with a finite dimensional fibre `F`, let `f : P → B` be
continuous and let `L p : F ≃ₗ[ℝ] E (f p)` be linear isomorphisms such that the map
`(p, w) ↦ L p w` from `P × F` to the total space of `E` is continuous.  Then the map
`(p, w) ↦ (p, L p w)` from `P × F` to the product of `P` with the total space is a homeomorphism
onto its image, which is the total space of the pullback of `E` along `f`: the inverse of a
continuous isomorphism of vector bundles is continuous.

In a trivialization of `E` near `f p₀` the isomorphisms `L p` become a family `A p` of invertible
operators on `F` that depends continuously on `p`, since `F` is finite dimensional; the inverse
operators then depend continuously on `p` as well, and `(p, y) ↦ (p, (A p)⁻¹ y₂)` is a continuous
inverse near the image of `(p₀, w₀)`.
-/

open Bundle Filter Topology

namespace Bundle

variable {B P F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A continuous map from a trivial bundle `P × F` to a vector bundle `E` with fibre `F` over a
continuous map `f` of the bases that is a linear isomorphism on every fibre identifies `P × F`
with the total space of the pullback of `E` along `f`: the map `(p, w) ↦ (p, L p w)` is a
homeomorphism onto its image. -/
theorem isInducing_prodMk_totalSpaceMk {f : P → B} (hf : Continuous f)
    (L : ∀ p, F ≃ₗ[ℝ] E (f p))
    (hL : Continuous fun z : P × F => TotalSpace.mk' F (f z.1) (L z.1 z.2)) :
    IsInducing fun z : P × F => (z.1, TotalSpace.mk' F (f z.1) (L z.1 z.2)) := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [isInducing_iff_nhds]
  rintro ⟨p₀, w₀⟩
  set T : P × F → P × TotalSpace F E :=
    fun z => (z.1, TotalSpace.mk' F (f z.1) (L z.1 z.2)) with hT
  have hTc : Continuous T := continuous_fst.prodMk hL
  refine le_antisymm hTc.continuousAt.tendsto.le_comap ?_
  set e := trivializationAt F E (f p₀) with he
  have hp₀ : f p₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f p₀)
  -- the isomorphisms `L p` in the trivialization
  let A : P → F →L[ℝ] F := fun p =>
    if h : f p ∈ e.baseSet then
      (((L p).trans (e.linearEquivAt ℝ (f p) h)).toContinuousLinearEquiv : F →L[ℝ] F)
    else 0
  have hA : ∀ p, f p ∈ e.baseSet → ∀ w, A p w = (e (TotalSpace.mk' F (f p) (L p w))).2 := by
    intro p h w
    simp only [A, dif_pos h]
    rfl
  have hAu : ∀ p, f p ∈ e.baseSet → IsUnit (A p) := by
    intro p h
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    simp only [A, dif_pos h]
    exact ((L p).trans (e.linearEquivAt ℝ (f p) h)).toContinuousLinearEquiv.bijective
  have hAc : ContinuousAt A p₀ := by
    rw [continuousAt_clm_apply]
    intro w
    have h1 : ContinuousAt (fun p => (e (TotalSpace.mk' F (f p) (L p w))).2) p₀ :=
      continuous_snd.continuousAt.comp
        ((e.continuousAt (e.mem_source.2 hp₀)).comp
          (hL.comp (continuous_id.prodMk continuous_const)).continuousAt)
    refine h1.congr ?_
    filter_upwards [(e.open_baseSet.preimage hf).mem_nhds hp₀] with p hp
    exact (hA p hp w).symm
  -- the inverse near the image of `(p₀, w₀)`
  let S : P × TotalSpace F E → P × F := fun y => (y.1, Ring.inverse (A y.1) (e y.2).2)
  have hST : ∀ z : P × F, f z.1 ∈ e.baseSet → S (T z) = z := by
    rintro ⟨p, w⟩ h
    have h2 : Ring.inverse (A p) (A p w) = w := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hAu p h), one_apply_eq_self]
    simp only [S, T, ← hA p h w, h2]
  have hSc : ContinuousAt S (T (p₀, w₀)) := by
    refine ContinuousAt.prodMk continuous_fst.continuousAt (ContinuousAt.clm_apply ?_ ?_)
    · have h3 : ContinuousAt Ring.inverse (A p₀) := by
        obtain ⟨u, hu⟩ := hAu p₀ hp₀
        rw [← hu]
        exact NormedRing.inverse_continuousAt u
      exact ContinuousAt.comp (g := Ring.inverse) (f := fun y : P × TotalSpace F E => A y.1)
        h3 (ContinuousAt.comp (g := A) (f := fun y : P × TotalSpace F E => y.1) hAc
          continuous_fst.continuousAt)
    · exact continuous_snd.continuousAt.comp
        (ContinuousAt.comp (g := e) (f := fun y : P × TotalSpace F E => y.2)
          (e.continuousAt (e.mem_source.2 hp₀)) continuous_snd.continuousAt)
  have hN : T ⁻¹' {y : P × TotalSpace F E | f y.1 ∈ e.baseSet} ∈ comap T (𝓝 (T (p₀, w₀))) :=
    preimage_mem_comap
      ((e.open_baseSet.preimage (hf.comp continuous_fst)).mem_nhds hp₀)
  have h4 : Tendsto (S ∘ T) (comap T (𝓝 (T (p₀, w₀)))) (𝓝 (p₀, w₀)) := by
    have h5 := hSc.tendsto.comp (tendsto_comap (f := T) (x := 𝓝 (T (p₀, w₀))))
    rwa [hST (p₀, w₀) hp₀] at h5
  exact tendsto_id'.1 (h4.congr' (mem_of_superset hN fun z hz => hST z hz))

end Bundle
