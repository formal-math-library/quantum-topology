/-
The two sides of a sphere that bounds a ball in a three-manifold.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.Irreducible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The ball of a sphere

A set that bounds a ball in a three-manifold has an open inside, off the boundary of the manifold,
whose closure adds the set and is contractible.  Away from that boundary the set is also a limit of
points outside.

## Main results

* `LowDimensionalTopology.Tower.exists_inside_of_boundsBall`: the inside.
* `LowDimensionalTopology.Tower.subset_of_isPreconnected`: connected sets off the sphere keep to one side.

This file contains auxiliary lemmas only.
-/

open Set Topology Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A connected set off the rim of a closed set with open inner part stays in that part. -/
theorem subset_of_isPreconnected {X : Type*} [TopologicalSpace X] {O S P : Set X} (hO : IsOpen O)
    (hC : IsClosed (O ∪ S)) (hP : IsPreconnected P) (hPS : Disjoint P S) (h : (P ∩ O).Nonempty) :
    P ⊆ O := by
  refine hP.subset_left_of_subset_union hO hC.isOpen_compl
    (disjoint_compl_right.mono_left subset_union_left) (fun z hz => ?_) h
  by_cases hzO : z ∈ O
  · exact Or.inl hzO
  · exact Or.inr fun hz' => hz'.elim hzO (Set.disjoint_left.1 hPS hz)

/-- **A bounded sphere has an inside.** -/
theorem exists_inside_of_boundsBall {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (h : BoundsBall S) :
    ∃ O : Set X, IsOpen O ∧ IsClosed (O ∪ S) ∧ Disjoint O S ∧ S ⊆ closure O ∧
      ContractibleSpace (O ∪ S : Set X) ∧ Disjoint O (TopManifold.boundary 3 X) ∧
      ∀ z ∈ S, z ∉ TopManifold.boundary 3 X → O ∪ S ∉ 𝓝 z := by
  obtain ⟨f, hf, hfo, hfS⟩ := h
  let inner : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    {w | ‖(w : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hun : f '' inner ∪ S = range f := by
    rw [← hfS, ← image_union, ← image_univ]
    refine congrArg _ (eq_univ_of_forall fun w => ?_)
    exact (mem_closedBall_zero_iff.1 w.2).lt_or_eq
  -- an open set in the image has the boundary of the ball as its boundary
  have hbd : ∀ N : Set X, IsOpen N → N ⊆ range f → ∀ w, f w ∈ N →
      (f w ∈ TopManifold.boundary 3 X ↔ ‖(w : EuclideanSpace ℝ (Fin 3))‖ = 1) := by
    intro N hN hNf w hw
    have hU : IsOpen (f ⁻¹' N) := hN.preimage hf.continuous
    have hg : IsOpenEmbedding fun u : f ⁻¹' N => f u := by
      refine ⟨hf.comp IsEmbedding.subtypeVal, ?_⟩
      convert hN using 1
      rw [← image_eq_range, image_preimage_eq_iff]
      exact hNf
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hg ⟨w, hw⟩).trans ?_
    rw [TopManifold.boundary_subtype_of_isOpen hU, mem_preimage, TopManifold.boundary_closedBall]
    rfl
  refine ⟨f '' inner, hfo, ?_, ?_, ?_, ?_, ?_, fun z hz hzb hnhds => ?_⟩
  · rw [hun]
    exact (isCompact_range hf.continuous).isClosed
  · rw [← hfS]
    exact Set.disjoint_image_of_injective hf.injective
      (Set.disjoint_left.2 fun w (h₁ : ‖_‖ < 1) (h₂ : ‖_‖ = 1) => h₁.ne h₂)
  · rw [← hfS]
    rintro _ ⟨w, -, rfl⟩
    refine image_closure_subset_closure_image hf.continuous ⟨w, ?_, rfl⟩
    rw [IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image, mem_preimage,
      show Subtype.val '' inner = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 from ?_,
      closure_ball _ one_ne_zero]
    · exact w.2
    · ext u
      simp only [mem_image, Metric.mem_ball, dist_zero_right]
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hu => ⟨⟨u, mem_closedBall_zero_iff.2 hu.le⟩, hu, rfl⟩⟩
  · rw [hun]
    have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_closedBall 0 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    exact hf.toHomeomorph.symm.contractibleSpace
  · refine Set.disjoint_left.2 fun _ ⟨w, hw, hwz⟩ hz => ?_
    subst hwz
    exact hw.ne ((hbd _ hfo (image_subset_range f inner) w ⟨w, hw, rfl⟩).1 hz)
  · obtain ⟨N, hNC, hN, hzN⟩ := mem_nhds_iff.1 hnhds
    obtain ⟨w, hw, rfl⟩ := hfS.symm.subset hz
    exact hzb ((hbd N hN (hun ▸ hNC) w hzN).2 hw)

end LowDimensionalTopology.Tower
