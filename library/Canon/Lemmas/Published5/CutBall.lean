/-
Cutting a ball out of a three-manifold and gluing it back.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Published5.ReplaceMetric
import Canon.Lemmas.Published5.CappedBall
import Canon.Lemmas.Published5.CappedRestrict
import Canon.Riemannian.SphericalSpaceForm
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cutting out a ball

* `Published5.exists_isCapped_of_nonempty`: from every three-manifold a ball can be cut out. Closed
  with a ball, the rest is the manifold again.
* `Published5.isSphericalSpaceForm_of_isClosed`: the only part of the three-sphere that is open,
  closed and not empty is the three-sphere.
-/

open scoped Manifold ContDiff
open Set Metric TopologicalSpace Riemannian

namespace Published5

/-- From every three-manifold a ball can be cut out. Closed with a ball, the rest is the manifold
again. -/
theorem exists_isCapped_of_nonempty (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    (ι : Type*) [Unique ι] :
    ∃ (ρ : ℝ) (K : Opens M) (e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
      RicciSurgery.IsCapped ρ (fun _ : ι => e) (Subtype.val : K → M) fun _ => c := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨f, hf, -, hfR⟩ := exists_chart_closedBall_subset (E := EuclideanSpace ℝ (Fin 3)) x₀ 2
  have hf2 : ball 0 2 ⊆ f.target := ball_subset_closedBall.trans hfR
  obtain ⟨K, e, c, -, -, -, h⟩ := exists_isCapped_restrict ι one_lt_two hf hf2
  exact ⟨2, K, e, c, h⟩

/-- The only part of the three-sphere that is open, closed and not empty is the three-sphere. -/
theorem isSphericalSpaceForm_of_isClosed {C : Opens (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)}
    (hC : IsClosed (C : Set (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)))
    (hC' : (C : Set (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)).Nonempty) :
    IsSphericalSpaceForm 3 C := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
    isConnected_iff_connectedSpace.1 <| isConnected_sphere (by simp [← Module.finrank_eq_rank]) _
      zero_le_one
  have h (p : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) : p ∈ C :=
    (IsClopen.eq_univ ⟨hC, C.isOpen⟩ hC').ge trivial
  refine ⟨⊥, inferInstance, fun γ hγ _ _ => Subgroup.mem_bot.1 hγ, fun p => ⟨p, h p⟩,
    fun p => ⟨p, rfl⟩, Manifold.isLocalDiffeomorph_codRestrict_opens
      (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph C h, fun p q => ?_⟩
  rw [Subtype.mk.injEq]
  constructor
  · rintro rfl
    exact ⟨1, Subgroup.one_mem _, rfl⟩
  · rintro ⟨γ, hγ, h⟩
    rw [Subgroup.mem_bot.1 hγ] at h
    exact Subtype.ext h

end Published5
