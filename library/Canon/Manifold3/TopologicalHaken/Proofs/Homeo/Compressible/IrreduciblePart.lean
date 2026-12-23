/-
Parts of an irreducible manifold whose new boundary runs to the old one.
-/
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Parts of irreducible manifolds

Let `W` be a closed part of an irreducible manifold whose frontier lies in the boundary of `W`,
each frontier point joined in that boundary to the boundary of the manifold, as when `W` is left
by cutting along proper surfaces.  Then `W` is irreducible: the ball of a sphere in `W` has no
point of the boundary, so none of the frontier.

## Main results

* `LowDimensionalTopology.mem_manifoldInterior_of_sphere_prod`.
* `LowDimensionalTopology.isIrreducible_of_frontier_joined`.
-/

open Set Metric Topology
open Canon (manifoldBoundary manifoldInterior mem_manifoldBoundary_iff_of_isOpenEmbedding)

noncomputable section

namespace LowDimensionalTopology

/-- A bicollared sphere misses the boundary. -/
theorem mem_manifoldInterior_of_sphere_prod {X : Type*} [TopologicalSpace X]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X} (hc : IsOpenEmbedding c)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : c p ∈ manifoldInterior 3 X := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  by_contra h
  refine (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hc p).1 h ?_
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨((chartAt (EuclideanSpace ℝ (Fin 2)) p.1).prod (OpenPartialHomeomorph.refl ℝ)).trans
    L.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- The points inside an embedded ball with open interior are no boundary points. -/
theorem mem_manifoldInterior_of_mem_ball {X : Type*} [TopologicalSpace X]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}))
    {z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hz : ‖(z : EuclideanSpace ℝ (Fin 3))‖ < 1) : f z ∈ manifoldInterior 3 X := by
  let g : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → X := f ∘ inclusion ball_subset_closedBall
  have hg : IsOpenEmbedding g := by
    refine ⟨hf.comp (IsEmbedding.inclusion ball_subset_closedBall), ?_⟩
    rw [range_comp, range_inclusion]
    convert hfo using 3
    ext q
    exact mem_ball_zero_iff
  by_contra h
  have h1 := (mem_manifoldBoundary_iff_of_isOpenEmbedding hg ⟨z, mem_ball_zero_iff.2 hz⟩).1 h
  have h2 := (mem_manifoldBoundary_iff_of_isOpenEmbedding
    isOpen_ball.isOpenEmbedding_subtypeVal _).2 h1
  rw [Canon.manifoldBoundary_euclideanSpace] at h2
  exact h2

/-- The open ball is preconnected in the closed one. -/
theorem isPreconnected_norm_lt_one :
    IsPreconnected {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected using 1
  ext x
  simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff]
  exact ⟨fun ⟨z, hz, he⟩ => he ▸ hz,
    fun hx => ⟨⟨x, mem_closedBall_zero_iff.2 hx.le⟩, hx, rfl⟩⟩

/-- The open ball comes near every point of the closed one. -/
theorem mem_closure_norm_lt_one (v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    v ∈ closure {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  rw [closure_subtype]
  refine closure_mono ?_ ((closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero).ge v.2)
  exact fun x hx => ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx, rfl⟩

/-- **A closed part whose frontier is boundary joined to the old boundary is irreducible** when
the whole is. -/
theorem isIrreducible_of_frontier_joined {X : Type*} [TopologicalSpace X] [T2Space X] {W : Set X}
    (hW : IsClosed W) (hirr : Manifold3.IsIrreducible X)
    (hb : ∀ w : W, (w : X) ∈ frontier W → w ∈ manifoldBoundary 3 W)
    (hjoin : ∀ w : W, (w : X) ∈ frontier W → ∃ C ⊆ Subtype.val '' manifoldBoundary 3 W,
      IsPreconnected C ∧ (w : X) ∈ C ∧ (C ∩ manifoldBoundary 3 X).Nonempty) :
    Manifold3.IsIrreducible W := by
  intro c hc
  have hint : ∀ p, (c p : X) ∈ interior W := fun p => by
    by_contra h
    exact (hb (c p) ⟨subset_closure (c p).2, h⟩) (mem_manifoldInterior_of_sphere_prod hc p)
  have hc' : IsOpenEmbedding (Subtype.val ∘ c) := by
    refine ⟨IsEmbedding.subtypeVal.comp hc.isEmbedding, ?_⟩
    obtain ⟨V, hV, hVc⟩ := hc.isOpen_range
    rw [range_comp, show Subtype.val '' range c = V ∩ interior W from subset_antisymm
      (fun x hx => by
        obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hx
        exact ⟨hVc.ge ⟨p, rfl⟩, hint p⟩)
      (fun x hx => ⟨⟨x, interior_subset hx.2⟩, hVc.le hx.1, rfl⟩)]
    exact hV.inter isOpen_interior
  obtain ⟨f, hf, hfo, hfs⟩ := hirr _ hc'
  set U := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  set S := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}
  have hS : ∀ x ∈ S, x ∈ interior W ∧ x ∉ Subtype.val '' manifoldBoundary 3 W := by
    intro x hx
    rw [hfs] at hx
    obtain ⟨p, rfl⟩ := hx
    refine ⟨hint _, ?_⟩
    rintro ⟨w, hw, hwe⟩
    rw [Subtype.ext hwe] at hw
    exact hw (mem_manifoldInterior_of_sphere_prod hc _)
  have hall : ∀ x, x ∈ range f ↔ x ∈ U ∨ x ∈ S := fun x => by
    constructor
    · rintro ⟨z, rfl⟩
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
      exacts [.inl ⟨z, h, rfl⟩, .inr ⟨z, h, rfl⟩]
    · rintro (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;> exact mem_range_self z
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hclosed : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hUpre : IsPreconnected U := isPreconnected_norm_lt_one.image f hf.continuous.continuousOn
  obtain ⟨u, huU, huW⟩ : ∃ u ∈ U, u ∈ interior W := by
    let v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hv1 : ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp [v]
    obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 (mem_closure_norm_lt_one v) (f ⁻¹' interior W)
      (isOpen_interior.preimage hf.continuous) (hS (f v) ⟨v, hv1, rfl⟩).1
    exact ⟨f z, ⟨z, hz, rfl⟩, hzW⟩
  have hUW : U ⊆ W := by
    by_cases hmeet : ∃ w ∈ U, w ∈ frontier W
    · obtain ⟨w, hwU, hwf⟩ := hmeet
      obtain ⟨C, hCb, hCpre, hwC, p, hpC, hpX⟩ := hjoin ⟨w, hW.frontier_subset hwf⟩ hwf
      exfalso
      have hpU : p ∈ U := hCpre.subset_left_of_subset_union hfo hclosed.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' ((hall x).2 (.inl hx)))
        (fun x hx => by
          by_cases hr : x ∈ range f
          · exact ((hall x).1 hr).imp id fun hs => ((hS x hs).2 (hCb hx)).elim
          · exact .inr hr) ⟨w, hwC, hwU⟩ hpC
      obtain ⟨z, hz, rfl⟩ := hpU
      exact hpX (mem_manifoldInterior_of_mem_ball hf hfo hz)
    · refine (hUpre.subset_left_of_subset_union isOpen_interior hW.isOpen_compl
        (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx))
        (fun x hx => ?_) ⟨u, huU, huW⟩).trans interior_subset
      by_cases hxW : x ∈ W
      · exact .inl (by_contra fun hi => hmeet ⟨x, hx, subset_closure hxW, hi⟩)
      · exact .inr hxW
  have hfW : ∀ z, f z ∈ W := fun z => ((hall _).1 (mem_range_self z)).elim (fun h => hUW h)
    fun h => interior_subset (hS _ h).1
  refine ⟨fun z => ⟨f z, hfW z⟩, hf.codRestrict W hfW, ?_, ?_⟩
  · have : (fun z => (⟨f z, hfW z⟩ : W)) '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} =
        Subtype.val ⁻¹' U := by
      ext x
      simp [U, Subtype.ext_iff]
    rw [this]
    exact hfo.preimage continuous_subtype_val
  · apply Subtype.val_injective.image_injective
    rw [← image_comp, ← range_comp]
    exact hfs

end LowDimensionalTopology
