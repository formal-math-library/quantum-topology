/-
The complement of a closed coordinate ball.
-/
import Canon.Lemmas.Manifold3.RoundSphere
import Mathlib.Order.CompletePartialOrder

/-!
# The complement of a closed coordinate ball

## Main results

* `Manifold3.isPreconnected_compl_image_closedBall`: in a connected Hausdorff space the complement
  of a closed coordinate ball of dimension at least two is connected.
-/

open Set Metric Topology

namespace Manifold3

section ComplBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M]

/-- In a connected Hausdorff space, the complement of a closed coordinate ball is connected: if
`i` is an open embedding of a normed space of dimension at least two, the complement of the image
of the closed unit ball is preconnected. -/
theorem isPreconnected_compl_image_closedBall [PreconnectedSpace M] (hE : 1 < Module.rank ℝ E)
    {i : E → M} (hi : IsOpenEmbedding i) : IsPreconnected (i '' closedBall 0 1)ᶜ := by
  have hXo : IsOpen (i '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image hi.continuous).isClosed.isOpen_compl
  have hW : IsPreconnected (i '' {x : E | 1 < ‖x‖}) :=
    (RoundSphere.isPreconnected_exteriorBall hE).image _ hi.continuous.continuousOn
  have hWX : i '' {x : E | 1 < ‖x‖} ⊆ (i '' closedBall 0 1)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    rw [hi.injective hyx, mem_closedBall_zero_iff] at hy
    exact absurd hx (not_lt.2 hy)
  have hXW : ∀ z, i z ∈ (i '' closedBall 0 1)ᶜ → i z ∈ i '' {x : E | 1 < ‖x‖} := by
    intro z hz
    refine ⟨z, ?_, rfl⟩
    by_contra hlt
    exact hz ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 hlt), rfl⟩
  -- if the exterior of the ball lies in `u`, then so does the whole complement
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → (i '' closedBall 0 1)ᶜ ⊆ u ∪ v →
      (i '' closedBall 0 1)ᶜ ∩ (u ∩ v) = ∅ → i '' {x : E | 1 < ‖x‖} ⊆ u →
      (i '' closedBall 0 1)ᶜ ⊆ u := by
    intro u v hu hv huv hdisj hWu x hx
    by_contra hxu
    have hpre := isPreconnected_univ (α := M)
    rw [isPreconnected_iff_subset_of_disjoint] at hpre
    have h1 : univ ⊆
        ((u ∩ (i '' closedBall 0 1)ᶜ) ∪ range i) ∪ (v ∩ (i '' closedBall 0 1)ᶜ) := by
      intro m _
      by_cases hm : m ∈ (i '' closedBall 0 1)ᶜ
      · rcases huv hm with h' | h'
        · exact Or.inl (Or.inl ⟨h', hm⟩)
        · exact Or.inr ⟨h', hm⟩
      · rw [notMem_compl_iff] at hm
        exact Or.inl (Or.inr (image_subset_range _ _ hm))
    have h2 : univ ∩
        (((u ∩ (i '' closedBall 0 1)ᶜ) ∪ range i) ∩ (v ∩ (i '' closedBall 0 1)ᶜ)) = ∅ := by
      rw [univ_inter, ← subset_empty_iff, ← hdisj]
      rintro m ⟨⟨hmu, hmX⟩ | ⟨z, rfl⟩, hmv, hmX'⟩
      · exact ⟨hmX, hmu, hmv⟩
      · exact ⟨hmX', hWu (hXW z hmX'), hmv⟩
    rcases hpre _ _ ((hu.inter hXo).union hi.isOpen_range) (hv.inter hXo) h1 h2 with h | h
    · rcases h (mem_univ x) with h' | ⟨z, rfl⟩
      · exact hxu h'.1
      · exact hxu (hWu (hXW z hx))
    · exact (h (mem_univ (i 0))).2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdisj
  have hW' := hW
  rw [isPreconnected_iff_subset_of_disjoint] at hW'
  rcases hW' u v hu hv (hWX.trans huv) (by
      rw [← subset_empty_iff, ← hdisj]
      exact inter_subset_inter_left _ hWX) with h | h
  · exact Or.inl (key u v hu hv huv hdisj h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

end ComplBall

end Manifold3
