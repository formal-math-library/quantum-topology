/-
Punctured neighbourhoods in manifolds with boundary of dimension at least three.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.ConePoint
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.Complex.BranchLogRoot

/-!
# Logarithms on punctured neighbourhoods

In a manifold with boundary of dimension at least three every point has arbitrarily small
neighbourhoods that are simply connected without the point: a convex set without one of its inner
points is so, and a half ball without the centre of its flat side is star-shaped.  Hence nowhere
vanishing complex functions have a continuous logarithm there.

## Main result

* `TopManifold.exists_nhds_hasLogOn_diff_singleton`
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A point of a manifold with boundary of dimension at least three has arbitrarily small
neighbourhoods that stay connected without the point, and on which nowhere vanishing functions have
a continuous logarithm. -/
theorem exists_nhds_hasLogOn_diff_singleton (hn : 3 ≤ n) {x : X}
    (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)) (hx : x ∈ Φ.source) {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ W ⊆ U, W ∈ 𝓝 x ∧ IsPreconnected (W \ {x}) ∧
      ∀ f : X → ℂ, ContinuousOn f (W \ {x}) → (∀ y ∈ W \ {x}, f y ≠ 0) →
        ContinuousLog.HasLogOn f (W \ {x}) := by
  obtain ⟨B, hB, hBo, hxB, hBs⟩ :=
    ComparisonTheorems.IdealTriangulation.exists_isSimplyConnected_diff_singleton hn (Φ x)
      (Filter.inter_mem (Φ.open_target.mem_nhds (Φ.map_source hx))
        ((Φ.continuousAt_symm (Φ.map_source hx)).preimage_mem_nhds (by rwa [Φ.left_inv hx])))
  have hmaps : MapsTo Φ (Φ.symm '' B \ {x}) (B \ {Φ x}) := by
    rintro _ ⟨⟨u, hu, rfl⟩, hne⟩
    rw [Φ.right_inv (hB hu).1]
    refine ⟨hu, fun h => hne ?_⟩
    rw [mem_singleton_iff] at h ⊢
    rw [h, Φ.left_inv hx]
  have hmaps' : MapsTo Φ.symm (B \ {Φ x}) (Φ.symm '' B \ {x}) := by
    rintro u ⟨hu, hne⟩
    refine ⟨⟨u, hu, rfl⟩, fun h => hne ?_⟩
    rw [mem_singleton_iff] at h ⊢
    rw [← h, Φ.right_inv (hB hu).1]
  have hsource : Φ.symm '' B \ {x} ⊆ Φ.source := by
    rintro _ ⟨⟨u, hu, rfl⟩, -⟩
    exact Φ.map_target (hB hu).1
  refine ⟨Φ.symm '' B, ?_, ?_, ?_, fun f hf h0 => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hB hu).2
  · exact (Φ.isOpen_image_symm_of_subset_target hBo fun u hu => (hB hu).1).mem_nhds
      ⟨Φ x, hxB, Φ.left_inv hx⟩
  · rw [show Φ.symm '' B \ {x} = Φ.symm '' (B \ {Φ x}) from subset_antisymm
      (fun y hy => ⟨Φ y, hmaps hy, Φ.left_inv (hsource hy)⟩) (image_subset_iff.2 hmaps')]
    exact hBs.isPathConnected.isConnected.isPreconnected.image _
      (Φ.continuousOn_symm.mono fun u hu => (hB hu.1).1)
  · have : T1Space (EuclideanHalfSpace n) := Topology.IsEmbedding.subtypeVal.t1Space
    obtain ⟨g, hg, hgf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hBs
      (hBo.sdiff isClosed_singleton) (g := f ∘ Φ.symm)
      (hf.comp (Φ.continuousOn_symm.mono fun u hu => (hB hu.1).1) hmaps') (by
        rintro ⟨u, hu, h⟩
        exact h0 _ (hmaps' hu) h)
    refine ⟨g ∘ Φ, hg.comp (Φ.continuousOn.mono hsource) hmaps, fun y hy => ?_⟩
    exact ((hgf (hmaps hy)).trans (congrArg f (Φ.left_inv (hsource hy)))).symm

end TopManifold
