/-
Tubes of the circles of a diagram.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Surface.EmbeddedCircleBand
import Canon.Lemmas.Sutured.DiagramModel.Space

/-!
# Tubes of the circles of a diagram

Disjoint circles of an oriented surface have disjoint tubes, in any neighbourhood of the circles.

## Main results

* `Sutured.DiagramModel.exists_isSignedTubes`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]

/-- Disjoint circles in an open set have disjoint tubes in it. -/
private theorem exists_tubes (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {d : ℕ} {A : Fin d → Circle → S}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hAd : Pairwise fun i k => Disjoint (range (A i)) (range (A k))) {W : Set S} (hW : IsOpen W)
    (hAW : ∀ i, range (A i) ⊆ W) :
    ∃ a : Fin d → Circle × ℝ → S,
      (∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (a i)) ∧ (∀ i, Injective (a i)) ∧
      (Pairwise fun i k => Disjoint (range (a i)) (range (a k))) ∧ (∀ i, range (a i) ⊆ W) ∧
      ∀ i z, a i (z, 0) = A i z := by
  have h : Pairwise (onFun Disjoint fun i => 𝓝ˢ (range (A i))) := fun i k hik =>
    separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact
      (isCompact_range (hA i).contMDiff.continuous) (isCompact_range (hA k).contMDiff.continuous)
      (hAd hik))
  obtain ⟨N, hN, hNd⟩ := h.exists_mem_filter_basis_of_disjoint fun i => hasBasis_nhdsSet _
  choose a ha haN ha0 using fun i =>
    Surface.EmbeddedCircle.exists_annulus_subset Complex.finrank_real_complex o
      ((hN i).1.inter hW) (hA i) (subset_inter (hN i).2 (hAW i))
  refine ⟨a, fun i p => ?_, fun i => (ha i).isEmbedding.injective, fun i k hik =>
    (hNd hik).mono ((haN i).trans inter_subset_left) ((haN k).trans inter_subset_left),
    fun i => (haN i).trans inter_subset_right, ha0⟩
  have hi : Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (a i) p) :=
    Manifold.IsImmersionAt.mfderiv_injective (by simp) ((ha i).isImmersion.isImmersionAt p)
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) = Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => (ha i).contMDiff y)
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).1 hi⟩

/-- **Tubes of two families of circles** exist in any neighbourhood of the circles. -/
theorem exists_isSignedTubes (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {d : ℕ}
    {A B : Fin d → Circle → S} (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hB : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B i))
    (hAd : Pairwise fun i k => Disjoint (range (A i)) (range (A k)))
    (hBd : Pairwise fun i k => Disjoint (range (B i)) (range (B k))) {W : Set S} (hW : IsOpen W)
    (hAW : ∀ i, range (A i) ⊆ W) (hBW : ∀ i, range (B i) ⊆ W) :
    ∃ a : Fin d ⊕ Fin d → Circle × ℝ → S,
      IsSignedTubes a (Sum.elim (fun _ => -1) fun _ => 1) ∧ (∀ i, range (a i) ⊆ W) ∧
        ∀ i z, a i (z, 0) = Sum.elim A B i z := by
  obtain ⟨a, ha, hai, had, haW, ha0⟩ := exists_tubes o hA hAd hW hAW
  obtain ⟨b, hb, hbi, hbd, hbW, hb0⟩ := exists_tubes o hB hBd hW hBW
  refine ⟨Sum.elim a b, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro (i | i) <;> norm_num
  · rintro (i | i)
    exacts [ha i, hb i]
  · rintro (i | i)
    exacts [hai i, hbi i]
  · rintro (i | i) (k | k) hik hε
    · exact had fun h => hik (congrArg Sum.inl h)
    · norm_num at hε
    · norm_num at hε
    · exact hbd fun h => hik (congrArg Sum.inr h)
  · rintro (i | i)
    exacts [haW i, hbW i]
  · rintro (i | i) z
    exacts [ha0 i z, hb0 i z]

end Sutured.DiagramModel

end
