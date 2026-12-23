/-
The slots of graphs with fields of one letter in front of other variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphFront
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontEnds

/-!
# Slots with fields in front

The slots of a graph on fields of one letter and other variables, without the fields, are the
slots of the other variables and one insertion for each field.

## Main definitions

* `QuantisationTheory.BVBFV.behindSlot`, `QuantisationTheory.BVBFV.seamInsertion`: these slots.
* `QuantisationTheory.BVBFV.frontGraph`: the graph of a pairing of the ends.

## Main results

* `QuantisationTheory.BVBFV.frontRestItems_frontRef`: the items of the action.
* `QuantisationTheory.BVBFV.frontGraph_behind`, `QuantisationTheory.BVBFV.frontGraph_seam`: the joins.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {K : ℕ}
  (inA : Bool) (i : Fin k → ι) (a : List (G.variables ι).Point) (τ : Fin K → V.Monomial)

/-- An insertion of the other variables behind the fields. -/
def behindInsertion : HalfEdge V G τ a → HalfEdge V G τ (frontRef inA i a) :=
  Sum.map id fun x => ⟨frontBehindVertex inA i a (fun _ => 0) 0 x.1,
    Fin.cast (by rw [blockAt_frontBehindVertex]) x.2⟩

/-- The insertion at a field in front. -/
def seamInsertion (r : Fin k) : HalfEdge V G τ (frontRef inA i a) :=
  Sum.inr ⟨frontSeamVertex inA i a (fun _ => 0) 0 r,
    ⟨0, by rw [blockAt_frontSeamVertex]; exact Nat.one_pos⟩⟩

/-- A slot of the other variables behind the fields. -/
def behindSlot : GraphSlot V G τ a → GraphSlot V G τ (frontRef inA i a) :=
  Sum.map (Sum.map id (frontBehindVertex inA i a (fun _ => 0) 0)) (behindInsertion inA i a τ)

/-- The position behind the fields of a variable. -/
def behindPosition (j : Fin a.length) : Fin (frontRef inA i a).length :=
  ⟨k + j, by rw [length_frontList]; omega⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of an insertion behind. -/
theorem field_behindInsertion (h : HalfEdge V G τ a) :
    (behindInsertion inA i a τ h).field = h.field :=
  endField_frontEndEquiv_symm inA i a τ (fun _ => 0) 0 (Sum.inl (Sum.inl h))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of the insertion at a field in front. -/
theorem field_seamInsertion (r : Fin k) :
    (seamInsertion inA i a τ r).field = bif inA then Sum.inr (i r) else Sum.inl (i r) :=
  endField_frontEndEquiv_symm inA i a τ (fun _ => 0) 0 (Sum.inr r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A slot behind keeps its degree. -/
theorem slotItemDegree_behindSlot (z : GraphSlot V G τ a) :
    slotItemDegree (behindSlot inA i a τ z) = slotItemDegree z := by
  rcases z with (v | b) | h
  · rfl
  · simp only [behindSlot, Sum.map_inl, Sum.map_inr, slotItemDegree, blockAt_frontBehindVertex]
  · simp only [behindSlot, Sum.map_inr, slotItemDegree, field_behindInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Slots behind are different. -/
theorem behindSlot_injective : Injective (behindSlot inA i a τ) := by
  refine ((injective_id).sumMap fun b b' h => ?_).sumMap ?_
  · simpa [frontBehindVertex, Fin.ext_iff] using h
  · refine injective_id.sumMap fun x y h => ?_
    refine sigma_blockAt_ext x y ?_ ?_
    · have := congrArg (fun z => ((z.1 : Fin _) : ℕ)) h
      simpa [frontBehindVertex] using this
    · exact congrArg (fun z => (z.2 : ℕ)) h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices behind. -/
theorem finRange_boundaryCount_frontRef :
    List.finRange (boundaryCount G (frontRef inA i a)) =
      (List.finRange k).map (frontSeamVertex inA i a (fun _ => 0) 0) ++
        (List.finRange (boundaryCount G a)).map (frontBehindVertex inA i a (fun _ => 0) 0) := by
  refine List.ext_getElem (by simp [boundaryCount_frontList]) fun j h₁ h₂ => Fin.ext ?_
  simp only [List.getElem_append, List.getElem_map, List.getElem_finRange, List.length_map,
    List.length_finRange]
  split_ifs with h
  · simp [frontSeamVertex]
  · simp [frontBehindVertex]
    omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions at a boundary vertex behind. -/
theorem boundaryInsertions_behind (b : Fin (boundaryCount G a)) :
    boundaryInsertions V G τ (frontRef inA i a) (frontBehindVertex inA i a (fun _ => 0) 0 b) =
      (boundaryInsertions V G τ a b).map (behindInsertion inA i a τ) := by
  have e : (blockAt G (frontRef inA i a) (frontBehindVertex inA i a (fun _ => 0) 0 b)).2.length =
      (blockAt G a b).2.length := by rw [blockAt_frontBehindVertex]
  refine List.ext_getElem (by simp [boundaryInsertions, e]) fun p h₁ h₂ => ?_
  simp only [boundaryInsertions, List.getElem_map, List.getElem_finRange]
  exact congrArg Sum.inr (sigma_blockAt_ext _ _ rfl rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertion at a vertex in front. -/
theorem boundaryInsertions_seam (r : Fin k) :
    boundaryInsertions V G τ (frontRef inA i a) (frontSeamVertex inA i a (fun _ => 0) 0 r) =
      [seamInsertion inA i a τ r] := by
  have e : (blockAt G (frontRef inA i a) (frontSeamVertex inA i a (fun _ => 0) 0 r)).2.length =
      1 := by rw [blockAt_frontSeamVertex]; rfl
  refine List.ext_getElem (by simp [boundaryInsertions, e]) fun p h₁ h₂ => ?_
  obtain rfl : p = 0 := by simpa using h₂
  simp only [boundaryInsertions, List.getElem_map, List.getElem_finRange, List.getElem_singleton]
  exact congrArg Sum.inr (sigma_blockAt_ext _ _ rfl rfl)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The items of the action without the fields in front.** -/
theorem frontRestItems_frontRef :
    frontRestItems V G τ (frontRef inA i a) k =
      ((List.finRange K).flatMap fun v => (Sum.inl (Sum.inl v) : GraphSlot V G τ a) ::
          (bulkInsertions V G τ a v).map Sum.inr).map (behindSlot inA i a τ) ++
        (List.finRange k).map (fun r => Sum.inr (seamInsertion inA i a τ r)) ++
        ((List.finRange (boundaryCount G a)).flatMap fun b =>
          (Sum.inl (Sum.inr b) : GraphSlot V G τ a) ::
            (boundaryInsertions V G τ a b).map Sum.inr).map (behindSlot inA i a τ) := by
  have hlow : (List.finRange (boundaryCount G (frontRef inA i a))).filter (fun b => b.1 < k) =
      (List.finRange k).map (frontSeamVertex inA i a (fun _ => 0) 0) := by
    rw [finRange_boundaryCount_frontRef, List.filter_append, List.filter_eq_self.2,
      List.filter_eq_nil_iff.2, List.append_nil]
    · intro b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      simp [frontBehindVertex]
    · intro b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      simp [frontSeamVertex]
  have hhigh : (List.finRange (boundaryCount G (frontRef inA i a))).filter (fun b => k ≤ b.1) =
      (List.finRange (boundaryCount G a)).map (frontBehindVertex inA i a (fun _ => 0) 0) := by
    rw [finRange_boundaryCount_frontRef, List.filter_append, List.filter_eq_nil_iff.2,
      List.filter_eq_self.2, List.nil_append]
    · intro b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      simp [frontBehindVertex]
    · intro b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      exact ne_true_of_eq_false (decide_eq_false (Nat.not_le.2 c.2))
  simp only [frontRestItems, hlow, hhigh, List.flatMap_map, List.map_flatMap, List.map_cons,
    List.map_map, boundaryInsertions_seam, boundaryInsertions_behind]
  congr 2
  · exact List.flatMap_congr fun v _ => congrArg₂ List.cons rfl (by
      simp only [bulkInsertions, List.map_map]; rfl)
  · simp [List.map_eq_flatMap]

/-- The graph of a pairing of the ends with those of the fields in front. -/
def frontGraph (p : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ a ⊕ Fin k) :
    HalfEdge V G τ (frontRef inA i a) →
      HalfEdge V G τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length :=
  pairingGraph ((frontEndEquiv inA i a τ (fun _ => 0) 0).symm ∘ p ∘
    frontEndEquiv inA i a τ (fun _ => 0) 0)

/-- The join that an end gives to an insertion. -/
def behindJoin : GraphEnd V G τ a ⊕ Fin k →
    HalfEdge V G τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length :=
  Sum.elim (Sum.map (behindInsertion inA i a τ) fun j => behindPosition inA i a j.1)
    fun r => Sum.inl (seamInsertion inA i a τ r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertion that an end is. -/
theorem map_frontEndEquiv_symm (z : GraphEnd V G τ a ⊕ Fin k) :
    Sum.map id Subtype.val ((frontEndEquiv inA i a τ (fun _ => 0) 0).symm z) =
      behindJoin inA i a τ z := by
  rcases z with (h | j) | r <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The join of an insertion behind.** -/
theorem frontGraph_behind (p : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ a ⊕ Fin k)
    (h : HalfEdge V G τ a) :
    frontGraph inA i a τ p (behindInsertion inA i a τ h) =
      behindJoin inA i a τ (p (Sum.inl (Sum.inl h))) := by
  have e : frontEndEquiv inA i a τ (fun _ => 0) 0 (Sum.inl (behindInsertion inA i a τ h)) =
      Sum.inl (Sum.inl h) :=
    (Equiv.eq_symm_apply _).1 rfl
  simp only [frontGraph, pairingGraph, comp_apply, e, map_frontEndEquiv_symm]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The join of the insertion at a field in front.** -/
theorem frontGraph_seam (p : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ a ⊕ Fin k) (r : Fin k) :
    frontGraph inA i a τ p (seamInsertion inA i a τ r) =
      behindJoin inA i a τ (p (Sum.inr r)) := by
  have e : frontEndEquiv inA i a τ (fun _ => 0) 0 (Sum.inl (seamInsertion inA i a τ r)) =
      Sum.inr r :=
    (Equiv.eq_symm_apply _).1 rfl
  simp only [frontGraph, pairingGraph, comp_apply, e, map_frontEndEquiv_symm]

end QuantisationTheory.BVBFV
