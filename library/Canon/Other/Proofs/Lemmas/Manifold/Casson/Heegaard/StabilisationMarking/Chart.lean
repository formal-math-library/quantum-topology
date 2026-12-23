import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.DiscOrientation
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A stabilisation is made in a positive chart

The unknotted handle and the two half spaces are kept by the reflection in the plane of the first
and last axes, which reverses the orientation of space. So the chart of a stabilisation of a
splitting of a connected oriented manifold may be taken positive.

## Main results

* `Canon.CassonHeegaard.IsStabilisation.exists_positive_chart`
-/

noncomputable section

open Set Topology Function Module
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The reflection in the plane of the first and last axes. -/
private def flipSecond : E3 ≃ₗᵢ[ℝ] E3 :=
  (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 3) (1 : ℝ)})ᗮ.reflection

private theorem flipSecond_apply (v : E3) (i : Fin 3) :
    flipSecond v i = if i = 1 then -v i else v i := by
  rw [flipSecond, Submodule.reflection_orthogonal, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_singleton_apply]
  fin_cases i <;> simp [EuclideanSpace.inner_single_left]; ring

private theorem det_flipSecond : LinearMap.det flipSecond.toLinearMap = -1 := by
  rw [flipSecond, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp), pow_one]

/-- The reflection reverses orientation. -/
private theorem isTopologicallyOrientationPreservingAt_flipSecond :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) (-standardOrientation 3)
      flipSecond (0 : E3) := by
  have hd : HasMFDerivAt (𝓡 3) (𝓡 3) flipSecond (0 : E3)
      flipSecond.toContinuousLinearEquiv.toContinuousLinearMap :=
    flipSecond.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
  have hb : Bijective (differential (𝓡 3) (𝓡 3) flipSecond (0 : E3)) := by
    show Bijective (mfderiv (𝓡 3) (𝓡 3) flipSecond (0 : E3))
    rw [hd.mfderiv]
    exact flipSecond.bijective
  refine ((preservesOrientationAt_or_neg hb).resolve_left fun h => ?_
    ).isTopologicallyOrientationPreservingAt flipSecond.continuous hd.mdifferentiableAt hb
  have hd' : differential (𝓡 3) (𝓡 3) flipSecond (0 : E3) =
      flipSecond.toContinuousLinearEquiv.toContinuousLinearMap := hd.mfderiv
  rw [PreservesOrientationAt, hd'] at h
  have hpos := (preservesOrientation_self_iff_det_pos _ _).1 h
  rw [show (flipSecond.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap =
    flipSecond.toLinearMap from rfl, det_flipSecond] at hpos
  linarith

private theorem flipSecond_preimage (P : ℝ → ℝ → ℝ → Prop) (hP : ∀ a b c, P a (-b) c ↔ P a b c) :
    flipSecond ⁻¹' {v | P (v 0) (v 1) (v 2)} = {v | P (v 0) (v 1) (v 2)} := by
  ext v
  simp [flipSecond_apply, hP]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The chart of a stabilisation may be taken positive. -/
theorem IsStabilisation.exists_positive_chart {U V U' V' : Set M} (h : IsStabilisation U V U' V')
    (o : ManifoldOrientation (𝓡 3) M) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding φ ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) o φ ∧
      φ ⁻¹' U = {v | v 2 ≤ 0} ∧ φ ⁻¹' V = {v | 0 ≤ v 2} ∧ U' = U ∪ φ '' unknottedHandle ∧
      V' = closure (V \ φ '' unknottedHandle) := by
  obtain ⟨φ, hφ, hU, hV, hU', hV'⟩ := h
  rcases isTopologicallyOrientationPreserving_or_neg o hφ with hp | hn
  · exact ⟨φ, hφ, hp, hU, hV, hU', hV'⟩
  have hH : φ ∘ flipSecond '' unknottedHandle = φ '' unknottedHandle := by
    rw [image_comp]
    congr 1
    have h1 : flipSecond ⁻¹' unknottedHandle = unknottedHandle :=
      flipSecond_preimage (fun a b c => 0 ≤ c ∧ (Real.sqrt (a ^ 2 + c ^ 2) - 2) ^ 2 + b ^ 2 ≤ 1 / 4)
        fun a b c => by simp
    conv_lhs => rw [← h1]
    exact image_preimage_eq _ flipSecond.surjective
  have hflip : IsOpenEmbedding flipSecond := flipSecond.toHomeomorph.isOpenEmbedding
  refine ⟨φ ∘ flipSecond, hφ.comp hflip, ?_, ?_, ?_, by rw [hH]; exact hU', by rw [hH]; exact hV'⟩
  · exact isTopologicallyOrientationPreserving_of_at (hφ.comp hflip).continuous
      (hφ.comp hflip).injective ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ
        (mem_univ 0) flipSecond.continuous.continuousOn flipSecond.injective.injOn isOpen_univ
        (mem_univ _) hφ.continuous.continuousOn hφ.injective.injOn
        isTopologicallyOrientationPreservingAt_flipSecond).2 (hn.at _))
  · rw [preimage_comp, hU]
    exact flipSecond_preimage (fun _ _ c => c ≤ 0) fun _ _ _ => Iff.rfl
  · rw [preimage_comp, hV]
    exact flipSecond_preimage (fun _ _ c => 0 ≤ c) fun _ _ _ => Iff.rfl

end Canon.CassonHeegaard

end
