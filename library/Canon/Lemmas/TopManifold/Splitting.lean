/-
A manifold split into two bodies along a set without inner points.
-/
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.DomainImage

/-!
# The boundary of a body of a splitting

Let a manifold be the union of two closed bodies that are manifolds of the same dimension and meet
in a set without inner points. Then the boundary of each body consists of its points in the other
body and of its points in the boundary of the manifold.

## Main results

* `TopManifold.boundary_of_isClosed_cover`.
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] {A B : Set M}

/-- A body is a neighbourhood in the manifold of each of its interior points, and so near them the
manifold has no boundary. -/
theorem exists_isOpen_subset_of_notMem_boundary (hM : IsTopologicalManifold n M)
    (hA : IsTopologicalManifold n A) {x : A} (hx : x ∉ boundary n A) {O : Set M} (hO : IsOpen O)
    (hxO : (x : M) ∈ O) :
    ∃ V ⊆ A ∩ O, IsOpen V ∧ (x : M) ∈ V ∧ Disjoint V (boundary n M) := by
  obtain ⟨ψ, hψ⟩ := not_not.1 fun h => hx ((hA.mem_boundary_iff x).2 h)
  have hU : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' O)) :=
    ψ.isOpen_inter_preimage_symm (hO.preimage continuous_subtype_val)
  obtain ⟨h1, h2⟩ := isOpen_image_and_exists_chart_of_injOn hM hU
    (f := fun v => (ψ.symm v : M))
    (continuous_subtype_val.comp_continuousOn (ψ.continuousOn_symm.mono inter_subset_left))
    fun v hv w hw he => ψ.symm.injOn hv.1 hw.1 (Subtype.ext he)
  refine ⟨_, ?_, h1, ⟨ψ x, ⟨ψ.map_source hψ, ?_⟩, ?_⟩, disjoint_left.2 fun y hy hy' => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨(ψ.symm v).2, hv.2⟩
  · show (ψ.symm (ψ x) : M) ∈ O
    rwa [ψ.left_inv hψ]
  · show (ψ.symm (ψ x) : M) = x
    rw [ψ.left_inv hψ]
  · obtain ⟨Ψ, hΨ⟩ := h2 y hy
    exact notMem_boundary_of_mem_source Ψ hΨ hy'

/-- **The boundary of a body of a splitting.** -/
theorem boundary_of_isClosed_cover (hM : IsTopologicalManifold n M) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (hi : interior (A ∩ B) = ∅) (hA' : IsTopologicalManifold n A)
    (hB' : IsTopologicalManifold n B) :
    boundary n A = Subtype.val ⁻¹' (B ∪ boundary n M) := by
  ext x
  constructor
  · intro hx
    by_contra hxB
    rw [mem_preimage, mem_union, not_or] at hxB
    have hsub : Bᶜ ⊆ A := fun y hy => (hAB ▸ mem_univ y : y ∈ A ∪ B).resolve_right hy
    have hj : IsOpenEmbedding (inclusion hsub) := by
      refine ⟨IsEmbedding.inclusion hsub, ?_⟩
      rw [range_inclusion]
      exact hB.isOpen_compl.preimage continuous_subtype_val
    exact hxB.2 ((mem_boundary_iff_of_isOpenEmbedding hB.isOpen_compl.isOpenEmbedding_subtypeVal
      (⟨x, hxB.1⟩ : ↥Bᶜ)).2 ((mem_boundary_iff_of_isOpenEmbedding hj ⟨x, hxB.1⟩).1 hx))
  · intro hx
    by_contra hxA
    obtain ⟨V, hVA, hV, hxV, hVb⟩ :=
      exists_isOpen_subset_of_notMem_boundary hM hA' hxA isOpen_univ (mem_univ _)
    rcases hx with hxB | hxb
    · obtain ⟨b, hbV, hb⟩ := (dense_compl_boundary_of_forall_exists_chart
        hB'.exists_halfSpace_chart).inter_open_nonempty _ (hV.preimage continuous_subtype_val)
        ⟨(⟨x, hxB⟩ : B), hxV⟩
      obtain ⟨W, hWB, hW, hbW, -⟩ := exists_isOpen_subset_of_notMem_boundary hM hB' hb hV hbV
      exact (hi ▸ mem_interior.2 ⟨W, fun y hy => ⟨(hVA (hWB hy).2).1, (hWB hy).1⟩, hW, hbW⟩ :
        (b : M) ∈ (∅ : Set M))
    · exact disjoint_left.1 hVb hxV hxb

end TopManifold
