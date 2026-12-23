/-
The boundary of a submanifold of full dimension, with a collar on either side.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SplitBall
import Canon.Lemmas.TopManifold.FlatSide

/-!
# Bicollars of boundaries of domains

A closed set of a compact manifold without boundary whose frontier is flat is a manifold, and so is
the closure of its complement.  The collars of their common boundary on the two sides make an open
two-sided collar.  A closed submanifold of full dimension is such a set: its charts at the points
of its frontier carry it to a half-space.

## Main results

* `TopManifold.exists_bicollar_of_flatSide`: the bicollar of a flat frontier.
* `TopManifold.IsSubmanifold.isFlatSideAt`: a submanifold of full dimension has a flat frontier.
* `TopManifold.IsSubmanifold.isTopologicalManifold_of_full`,
  `TopManifold.IsSubmanifold.exists_bicollar_boundary`: the manifold and the bicollar of its
  boundary.
-/

open Set Topology
open scoped NNReal

namespace TopManifold

section FlatSide

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [CompactSpace N] {P : Set N}

/-- **A flat frontier has a bicollar**, whose lower half lies in the set. -/
theorem exists_bicollar_of_flatSide
    (hN : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (n + 1))), x ∈ φ.source)
    (hP : IsClosed P) (h : ∀ x ∈ frontier P, IsFlatSideAt n P x) :
    ∃ c : boundary (n + 1) P × ℝ → N, IsOpenEmbedding c ∧ (∀ y, c (y, 0) = y) ∧
      ∀ y t, c (y, t) ∈ P ↔ t ≤ 0 := by
  set Q : Set N := closure Pᶜ with hQ
  have hfr : frontier Q = frontier P :=
    Subset.antisymm (frontier_closure_subset.trans (frontier_compl P).subset) fun x hx =>
      (h x hx).closure_compl.mem_frontier
  have h' : ∀ x ∈ frontier Q, IsFlatSideAt n Q x := fun x hx => (h x (hfr ▸ hx)).closure_compl
  have hmeet : ∀ x, x ∈ P → x ∈ Q → x ∈ frontier P := fun x hx hx' => by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hx, hx'⟩
  have hbP := boundary_of_flatSide hN h
  have hbQ := boundary_of_flatSide hN h'
  rw [hfr] at hbQ
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have : CompactSpace Q := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hPQ : ∀ x ∈ frontier P, x ∈ P ∧ x ∈ Q := fun x hx => by
    rw [frontier_eq_closure_inter_closure, hP.closure_eq] at hx
    exact hx
  let e : boundary (n + 1) P ≃ₜ boundary (n + 1) Q :=
    { toFun := fun y => ⟨⟨y, (hPQ _ (hbP.subset y.2)).2⟩, hbQ.superset (hbP.subset y.2)⟩
      invFun := fun y => ⟨⟨y, (hPQ _ (hbQ.subset y.2)).1⟩, hbP.superset (hbQ.subset y.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨F, hF, hF0, hFb⟩ := FurtherTheory.LagrangianFloer.exists_openCollar
    (isTopologicalManifold_of_flatSide hN h) (IsOpenEmbedding.id (X := boundary (n + 1) P))
  obtain ⟨G, hG, hG0, hGb⟩ := FurtherTheory.LagrangianFloer.exists_openCollar
    (isTopologicalManifold_of_flatSide hN h') e.isOpenEmbedding
  have hFb' : ∀ q, (F q : N) ∈ Q → q.1 = 0 := fun q hq =>
    hFb q (hbP.superset (hmeet _ (F q).2 hq))
  have hGb' : ∀ q, (G q : N) ∈ P → q.1 = 0 := fun q hq =>
    hGb q (hbQ.superset (hmeet _ hq (G q).2))
  obtain ⟨c, hc, hneg, hpos⟩ := exists_bicollar_of_two_pieces hP.isClosedEmbedding_subtypeVal
    (isClosed_closure (s := Pᶜ)).isClosedEmbedding_subtypeVal
    (by
      rw [Subtype.range_coe, Subtype.range_coe]
      exact eq_univ_of_forall fun x => (em (x ∈ P)).imp_right fun hx => subset_closure hx)
    hF hG (fun y => by rw [hF0, hG0]; rfl) (fun q hq => hFb' q (Subtype.range_coe.subset hq))
    (fun q hq => hGb' q (Subtype.range_coe.subset hq))
  refine ⟨c, hc, fun y => ?_, fun y t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have := hpos 0 y
    rw [NNReal.coe_zero] at this
    rw [this, hG0]
    rfl
  · by_contra h0
    have h0 : 0 < t := not_le.1 h0
    have := hpos ⟨t, h0.le⟩ y
    rw [show c (y, t) = G (⟨t, h0.le⟩, y) from this] at ht
    exact h0.ne' (congrArg NNReal.toReal (hGb' _ ht))
  · have := hneg ⟨-t, neg_nonneg.2 ht⟩ y
    rw [show c (y, t) = F (⟨-t, neg_nonneg.2 ht⟩, y) by
      rw [← this]; exact congrArg (fun s => c (y, s)) (neg_neg t).symm]
    exact Subtype.prop _

end FlatSide

section Submanifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {K : Set M}

/-- A closed submanifold of full dimension of a manifold without boundary has a flat frontier. -/
theorem IsSubmanifold.isFlatSideAt (h : IsSubmanifold (n + 1) (n + 1) K)
    (hM : boundary (n + 1) M = ∅) (hK : IsClosed K) : ∀ x ∈ frontier K, IsFlatSideAt n K x := by
  intro x hx
  rcases h.2.2 x (hK.frontier_subset hx) with
    ⟨Φ, hxΦ, hΦ⟩ | ⟨_, ⟨-, Φ, hxΦ, h0, -⟩ | ⟨-, Φ, hxΦ, h0, hΦ⟩⟩
  · refine absurd (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
      (Φ.open_source.mem_nhds hxΦ) fun y hy => ?_)) hx.2
    exact (mem_iff_of_image_source_inter_eq Φ hΦ hy).2 (coordPlane_self (n + 1) ▸ mem_univ _)
  · exact absurd (show x ∈ boundary (n + 1) M from ⟨Φ, hxΦ, h0⟩) (hM ▸ notMem_empty x)
  · refine ⟨Φ.transHomeomorph (consCoord n).symm, hxΦ, h0, fun y hy => ?_⟩
    rw [coordPlane_self] at hΦ
    exact (show 0 ≤ Φ y 0 ↔ Φ y ∈ {y | y ∈ univ ∧ 0 ≤ y 0} by simp).trans
      (mem_iff_of_image_source_inter_eq Φ hΦ hy).symm

variable [NeZero n]

/-- A closed submanifold of full dimension of a manifold without boundary is a manifold. -/
theorem IsSubmanifold.isTopologicalManifold_of_full (h : IsSubmanifold n n K)
    (hM : boundary n M = ∅) (hK : IsClosed K) : IsTopologicalManifold n K := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have := h.1.1
  have := h.1.t2Space
  exact isTopologicalManifold_of_flatSide (h.1.boundary_eq_empty_iff.1 hM) (h.isFlatSideAt hM hK)

/-- **The boundary of a closed submanifold of full dimension has a bicollar** in a compact manifold
without boundary, whose lower half lies in the submanifold. -/
theorem IsSubmanifold.exists_bicollar_boundary [CompactSpace M] (h : IsSubmanifold n n K)
    (hM : boundary n M = ∅) (hK : IsClosed K) :
    ∃ c : boundary n K × ℝ → M, IsOpenEmbedding c ∧ (∀ y, c (y, 0) = y) ∧
      ∀ y t, c (y, t) ∈ K ↔ t ≤ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have := h.1.1
  have := h.1.t2Space
  exact exists_bicollar_of_flatSide (h.1.boundary_eq_empty_iff.1 hM) hK (h.isFlatSideAt hM hK)

end Submanifold

end TopManifold
