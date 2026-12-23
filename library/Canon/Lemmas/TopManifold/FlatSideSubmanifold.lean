/-
Sets with a flat frontier are submanifolds of full dimension.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.SubmanifoldBicollar

/-!
# Sets with a flat frontier

## Main results

* `TopManifold.IsFlatSideAt.of_injOn`: a set is flat at a point if an injective map carries it to a
  half-space near the point.
* `TopManifold.isSubmanifold_of_flatSide`: a set that is flat at each point of its frontier is a
  submanifold.
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} {N : Type*} [TopologicalSpace N] {P : Set N}

/-- **A set is flat at a point if an injective map carries it to a half-space** near the point. -/
theorem IsFlatSideAt.of_injOn
    (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (n + 1))), x ∈ φ.source)
    {U : Set N} (hU : IsOpen U) {F : N → EuclideanSpace ℝ (Fin n) × ℝ} (hF : ContinuousOn F U)
    (hF' : InjOn F U) (hP : ∀ y ∈ U, y ∈ P ↔ 0 ≤ (F y).2) {x : N} (hx : x ∈ U)
    (h0 : (F x).2 = 0) : IsFlatSideAt n P x := by
  refine IsFlatSideAt.of_isOpenEmbedding (x := (⟨x, hx⟩ : U)) hU.isOpenEmbedding_subtypeVal ?_
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have h : IsOpenMap (U.domRestrict F) := Brouwer.isOpenMap_of_continuous_of_injective
    (E := EuclideanSpace ℝ (Fin (n + 1))) (by simp) continuous_id Function.injective_id
    (fun p => by
      obtain ⟨φ, hφ⟩ := hN p
      refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans φ, ?_⟩
      simpa using hφ)
    (fun q => ⟨.refl _, mem_univ q⟩) hF.domRestrict hF'.injective
  refine ⟨(IsOpenEmbedding.of_continuous_injective_isOpenMap hF.domRestrict hF'.injective
    h).toOpenPartialHomeomorph _, mem_univ _, h0, fun y _ => (hP y y.2).symm⟩

/-- **A set that is flat at each point of its frontier is a submanifold.** -/
theorem isSubmanifold_of_flatSide (hN : IsTopologicalManifold (n + 1) N)
    (h0 : boundary (n + 1) N = ∅) (h : ∀ x ∈ frontier P, IsFlatSideAt n P x) :
    IsSubmanifold (n + 1) (n + 1) P := by
  refine ⟨hN, le_rfl, fun x hx => ?_⟩
  by_cases hx' : x ∈ frontier P
  · obtain ⟨φ, hφ, h0, hP⟩ := h x hx'
    refine Or.inr ⟨inferInstance, Or.inr ⟨n.succ_pos, φ.transHomeomorph (consCoord n), hφ,
      (consCoord_apply_zero n (φ x)).trans h0, ?_⟩⟩
    refine image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_
    rw [coordPlane_self]
    refine (hP hy).symm.trans ?_
    change 0 ≤ (φ y).2 ↔ consCoord n (φ y) ∈ univ ∧ 0 ≤ consCoord n (φ y) 0
    rw [consCoord_apply_zero]
    exact (and_iff_right (mem_univ _)).symm
  · obtain ⟨φ, hφ⟩ := hN.boundary_eq_empty_iff.1 h0 x
    have hx2 : x ∈ interior P := by_contra fun h2 => hx' ⟨subset_closure hx, h2⟩
    refine Or.inl ⟨φ.restrOpen (interior P) isOpen_interior, ⟨hφ, hx2⟩,
      image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    rw [coordPlane_self]
    exact iff_of_true (interior_subset hy.2) trivial

end TopManifold
