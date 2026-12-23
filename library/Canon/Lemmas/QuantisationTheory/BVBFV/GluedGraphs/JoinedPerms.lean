/-
The factors of a joined graph and of the pieces, reordered.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSlots

/-!
# The factors of a joined graph reordered

The factors of a joined graph are, up to their order, those away from the seam and what replaces
the crossings; those of both pieces are the same away from the seam and the open crossings.

## Main definitions

* `QuantisationTheory.BVBFV.crossedListFst`, `QuantisationTheory.BVBFV.crossedListSnd`,
  `QuantisationTheory.BVBFV.seamResidualPair`: what meets at the seam points, by kinds.

## Main results

* `QuantisationTheory.BVBFV.crossedIndices_perm`, `QuantisationTheory.BVBFV.pieceIndices_perm`
* `QuantisationTheory.BVBFV.map_pieceFactor_openedIndices`: the same factors away from the seam.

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
  {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {V₁ : Interaction n M₁ ι}
  {G₁ : GaugeData n M₁ N₁} {V₂ : Interaction n M₂ ι} {G₂ : GaugeData n M₂ N₂}
  {K K₁ K₂ : ℕ} {side : G.Res → Bool} {τ : Fin K → V.Monomial}
  {l : List (G.variables ι).Point} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point} {k : ℕ}
  (S : PartSplit side τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

/-- Numbers of both parts are all numbers. -/
theorem finRange_perm_sum {p q m : ℕ} (e : Fin p ⊕ Fin q ≃ Fin m) :
    (List.finRange m).Perm
      ((List.finRange p).map (e ∘ Sum.inl) ++ (List.finRange q).map (e ∘ Sum.inr)) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).2 fun x =>
    ⟨fun _ => ?_, fun _ => List.mem_finRange x⟩
  · refine List.Nodup.append ((List.nodup_finRange p).map (e.injective.comp Sum.inl_injective))
      ((List.nodup_finRange q).map (e.injective.comp Sum.inr_injective)) fun x hx hy => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v, -, hv⟩ := List.mem_map.1 hy
    exact Sum.inr_ne_inl (e.injective hv)
  · obtain ⟨z, rfl⟩ := e.surjective x
    rcases z with z | z <;> simp

/-- A list kept by one of two tests that exclude each other. -/
theorem filter_or_perm {α : Type*} (p q : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x = true → q x = false) :
    (L.filter fun x => p x || q x).Perm (L.filter p ++ L.filter q) := by
  refine (List.filter_append_perm p _).symm.trans (List.Perm.of_eq ?_)
  rw [List.filter_filter, List.filter_filter]
  refine congrArg₂ _ (List.filter_congr fun x _ => by cases p x <;> simp)
    (List.filter_congr fun x hx => ?_)
  cases e : p x
  · simp
  · simp [h x hx e]

/-- The values of partial functions with different values. -/
theorem nodup_flatMap_toList {α : Type*} {m : ℕ} (f : Fin m → Option α)
    (h : ∀ r r' x, f r = some x → f r' = some x → r = r') :
    ((List.finRange m).flatMap fun r => (f r).toList).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun r _ => by cases f r <;> simp, ?_⟩
  refine (List.nodup_finRange m).pairwise_of_forall_ne fun r _ r' _ hne => ?_
  simp only [Function.onFun, List.disjoint_left, Option.mem_toList]
  exact fun x hx hx' => hne (h r r' x hx hx')

section Seam

variable {ι E₁ E₂ : Type*} {f₁ : E₁ → ι ⊕ ι} {f₂ : E₂ → ι ⊕ ι} {ok₁ : E₁ → E₁ → Prop}
  {ok₂ : E₂ → E₂ → Prop} {k : ℕ} (D : SeamPairings f₁ f₂ ok₁ ok₂ k)

/-- The end of the first piece at a seam end is paired with it. -/
theorem seamPairings_apply_end₁ (r : Fin k) : D.1.2.1 (Sum.inl (D.end₁ r)) = Sum.inr r := by
  rw [← D.apply_inr₁]
  exact (D.2.1 _).1

/-- The end of the second piece at a seam end is paired with it. -/
theorem seamPairings_apply_end₂ (r : Fin k) : D.1.2.2 (Sum.inl (D.end₂ r)) = Sum.inr r := by
  rw [← D.apply_inr₂]
  exact (D.2.2 _).1

/-- An end of the first piece paired with a seam end. -/
theorem eq_end₁_of_apply {x : E₁} {r : Fin k} (e : D.1.2.1 (Sum.inl x) = Sum.inr r) :
    x = D.end₁ r := by
  have g := (D.2.1 (Sum.inl x)).1
  rw [e, D.apply_inr₁, Sum.inl.injEq] at g
  exact g.symm

/-- An end of the second piece paired with a seam end. -/
theorem eq_end₂_of_apply {x : E₂} {r : Fin k} (e : D.1.2.2 (Sum.inl x) = Sum.inr r) :
    x = D.end₂ r := by
  have g := (D.2.2 (Sum.inl x)).1
  rw [e, D.apply_inr₂, Sum.inl.injEq] at g
  exact g.symm

/-- Different seam ends have different ends in the first piece. -/
theorem end₁_injective : Injective D.end₁ := fun r r' h =>
  Sum.inr_injective ((seamPairings_apply_end₁ D r).symm.trans
    (h ▸ seamPairings_apply_end₁ D r'))

/-- Different seam ends have different ends in the second piece. -/
theorem end₂_injective : Injective D.end₂ := fun r r' h =>
  Sum.inr_injective ((seamPairings_apply_end₂ D r).symm.trans
    (h ▸ seamPairings_apply_end₂ D r'))

end Seam

section Front

variable {k : ℕ} (inA : Bool) (i : Fin k → ι) (b : List (G.variables ι).Point)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices behind the fields are the last ones. -/
theorem filter_boundary_frontRef :
    (List.finRange (boundaryCount G (frontRef inA i b))).filter (fun x => k ≤ x.1) =
      (List.finRange (boundaryCount G b)).map (frontBehindVertex inA i b (fun _ => 0) 0) := by
  rw [finRange_boundaryCount_frontRef, List.filter_append, List.filter_eq_nil_iff.2,
    List.filter_eq_self.2, List.nil_append]
  · intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    simp [frontBehindVertex]
  · intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact ne_true_of_eq_false (decide_eq_false (Nat.not_le.2 c.2))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The insertions with fields in front.** -/
theorem insertionList_frontRef_perm {K : ℕ} (τ : Fin K → V.Monomial) :
    (insertionList V G τ (frontRef inA i b)).Perm
      ((insertionList V G τ b).map (behindInsertion inA i b τ) ++
        (List.finRange k).map (seamInsertion inA i b τ)) := by
  have hb := bijective_frontEnd inA i b τ (fun _ => 0) 0
  refine (List.perm_ext_iff_of_nodup nodup_insertionList ?_).2 fun x =>
    ⟨fun _ => ?_, fun _ => mem_insertionList x⟩
  · have hB : Injective (behindInsertion inA i b τ) := fun g g' e =>
      Sum.inl_injective (Sum.inl_injective (hb.1
        (congrArg Sum.inl e : frontEnd inA i b τ (fun _ => 0) 0 (Sum.inl (Sum.inl g)) =
          frontEnd inA i b τ (fun _ => 0) 0 (Sum.inl (Sum.inl g')))))
    have hS : Injective (seamInsertion inA i b τ) := fun r r' e =>
      Sum.inr_injective (hb.1
        (congrArg Sum.inl e : frontEnd inA i b τ (fun _ => 0) 0 (Sum.inr r) =
          frontEnd inA i b τ (fun _ => 0) 0 (Sum.inr r')))
    refine List.Nodup.append (nodup_insertionList.map hB) ((List.nodup_finRange k).map hS)
      fun y hy hy' => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, -, e⟩ := List.mem_map.1 hy'
    have e' : frontEnd inA i b τ (fun _ => 0) 0 (Sum.inr r) =
        frontEnd inA i b τ (fun _ => 0) 0 (Sum.inl (Sum.inl g)) := congrArg Sum.inl e
    exact Sum.inr_ne_inl (hb.1 e')
  · obtain ⟨z, hz⟩ := hb.2 (Sum.inl x)
    rcases z with (g | j) | r
    · exact List.mem_append_left _ (List.mem_map.2 ⟨g, mem_insertionList g, Sum.inl_injective hz⟩)
    · cases hz
    · exact List.mem_append_right _
        (List.mem_map.2 ⟨r, List.mem_finRange r, Sum.inl_injective hz⟩)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The position of a boundary variable behind the fields. -/
theorem get_boundaryPositions_frontRef_behind (x : Fin (boundaryCount G b)) :
    (boundaryPositions G (frontRef inA i b)).get (frontBehindVertex inA i b (fun _ => 0) 0 x) =
      behindPosition inA i b ((boundaryPositions G b).get x) := by
  have h := List.getElem_of_eq (map_val_boundaryPositions_frontList inA i b (fun _ => 0) 0)
    (i := k + (x : ℕ))
    (by simp only [List.length_map]; exact (frontBehindVertex inA i b (fun _ => 0) 0 x).2)
  simp only [List.getElem_map] at h
  rw [List.getElem_append_right (by simp)] at h
  simp only [List.length_range, List.getElem_map, Nat.add_sub_cancel_left] at h
  exact Fin.ext h

end Front

section Split

include S

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The insertions of both parts are those of the whole.** -/
theorem insertionList_perm_parts :
    (insertionList V G τ l).Perm
      ((insertionList V₁ G₁ τ₁ a).map (S.halfEdgeEquiv ∘ Sum.inl) ++
        (insertionList V₂ G₂ τ₂ c).map (S.halfEdgeEquiv ∘ Sum.inr)) := by
  refine (List.perm_ext_iff_of_nodup nodup_insertionList ?_).2 fun x =>
    ⟨fun _ => ?_, fun _ => mem_insertionList x⟩
  · refine List.Nodup.append
      (nodup_insertionList.map (S.halfEdgeEquiv.injective.comp Sum.inl_injective))
      (nodup_insertionList.map (S.halfEdgeEquiv.injective.comp Sum.inr_injective))
      fun y hy hy' => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h, -, e⟩ := List.mem_map.1 hy'
    exact Sum.inr_ne_inl (S.halfEdgeEquiv.injective e)
  · obtain ⟨z | z, rfl⟩ := S.halfEdgeEquiv.surjective x
    · exact List.mem_append_left _ (List.mem_map.2 ⟨z, mem_insertionList z, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨z, mem_insertionList z, rfl⟩)

end Split

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Items of the whole are different items of the pieces. -/
theorem joinedEmb_injective : Injective (joinedEmb S D) :=
  ((behindSlot_injective false D.1.1 a τ₁).sumMap (behindSlot_injective true D.1.1 c τ₂)).comp
    (slotEquiv S).symm.injective

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The slots of both parts keep their degrees. -/
theorem slotItemDegree_slotEquiv_parts
    (hc₁ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inl v))) = V₁.coeffDegree (τ₁ v))
    (hc₂ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inr v))) = V₂.coeffDegree (τ₂ v))
    (z : GraphSlot V₁ G₁ τ₁ a ⊕ GraphSlot V₂ G₂ τ₂ c) :
    slotItemDegree (slotEquiv S z) = Sum.elim slotItemDegree slotItemDegree z := by
  rcases z with ((v | b) | h) | ((v | b) | h)
  · exact congrArg Nat.cast (hc₁ v)
  · exact congrArg (fun z : Bool × List ι => compositeDegree n z.1 z.2.length)
      (S.blockAt_boundary (Sum.inl b))
  · exact congrArg (fieldDegree n) (S.field_halfEdgeEquiv (Sum.inl h))
  · exact congrArg Nat.cast (hc₂ v)
  · exact congrArg (fun z : Bool × List ι => compositeDegree n z.1 z.2.length)
      (S.blockAt_boundary (Sum.inr b))
  · exact congrArg (fieldDegree n) (S.field_halfEdgeEquiv (Sum.inr h))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- They keep their degrees. -/
theorem joinedItemDegree_joinedEmb
    (hc₁ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inl v))) = V₁.coeffDegree (τ₁ v))
    (hc₂ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inr v))) = V₂.coeffDegree (τ₂ v))
    (z : GraphSlot V G τ l) : joinedItemDegree D (joinedEmb S D z) = slotItemDegree z := by
  obtain ⟨z, rfl⟩ := (slotEquiv S).surjective z
  rw [slotItemDegree_slotEquiv_parts S hc₁ hc₂]
  rcases z with z | z <;>
    simp [joinedEmb, joinedItemDegree, slotItemDegree_behindSlot]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The joined pairing is a crossed pairing. -/
theorem isCrossedPairing_joinedPairing : IsCrossedPairing side S.part (joinedPairing S D) :=
  (S.isCrossedPairing_iff _).2 D.isEndPairing_joined

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Joined insertions may be joined. -/
theorem canJoin_of_joinedPairing (h h' : HalfEdge V G τ l)
    (e : pairingGraph (joinedPairing S D) h = Sum.inl h') :
    pairingGraph (joinedPairing S D) h' = Sum.inl h ∧ h.CanJoin h' := by
  obtain ⟨h1, h2, h3⟩ := isCrossedPairing_joinedPairing S D (Sum.inl h)
  rcases e' : joinedPairing S D (Sum.inl h) with g | j <;> simp [pairingGraph, e'] at e
  subst e
  rw [e'] at h1 h2 h3
  refine ⟨by simp [pairingGraph, h1], (canJoin_iff_endOk h g).2 ⟨h2, ?_⟩⟩
  rintro u u' rfl rfl huv
  by_cases hp : endPart side S.part (Sum.inl (Sum.inl u) : GraphEnd V G τ l) =
      endPart side S.part (Sum.inl (Sum.inl u') : GraphEnd V G τ l)
  · rw [crossedOk, if_pos hp] at h3
    exact h3 u u' rfl rfl huv
  · exact hp (congrArg (fun v => S.part (Sum.inl v)) huv)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The data of the crossed pairing are those of its factors. -/
theorem factorsData_crossedIndices :
    factorsData ((crossedIndices S D).map (crossedFactor S D)) =
      crossedData V G τ l side (joinedPairing S D) := by
  simp only [factorsData, crossedIndices, crossedData, List.map_append, List.map_map,
    List.map_flatMap]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The items of the factors are the items of the slots, renamed. -/
theorem factorsItems_crossedIndices :
    factorsItems ((crossedIndices S D).map (crossedFactor S D)) =
      factorsItems (((graphSlots V G τ l (pairingGraph (joinedPairing S D))).map
        (slotItems (pairingGraph (joinedPairing S D)))).map (renameItems (joinedEmb S D))) := by
  simp only [factorsItems, crossedIndices, List.map_append, List.map_map, List.flatMap_append,
    List.map_flatMap, List.flatMap_assoc]
  simp only [List.flatMap_map, crossedFactor, comp_apply, Sum.elim_inl, Sum.elim_inr,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The items of the factors of the joined graph are those of the action. -/
theorem perm_factorsItems_crossedIndices :
    (factorsItems ((crossedIndices S D).map (crossedFactor S D))).Perm
      ((actionSlots V G τ l).map (joinedEmb S D)) := by
  rw [factorsItems_crossedIndices]
  refine List.Perm.trans (List.Perm.of_eq ?_)
    ((perm_factorsItems_slotItems (canJoin_of_joinedPairing S D)).map (joinedEmb S D))
  simp [factorsItems, renameItems, List.flatMap_map, List.map_flatMap]

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The sign of the action of the joined graph** is that of sorting its items. -/
theorem sortingSign_actionOrder_joined
    (hc₁ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inl v))) = V₁.coeffDegree (τ₁ v))
    (hc₂ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inr v))) = V₂.coeffDegree (τ₂ v)) :
    sortingSign (actionOrder V G τ l (HalfEdge.rank (pairingGraph (joinedPairing S D)))) =
      itemSign (joinedItemDegree D) ((crossedIndices S D).map (crossedFactor S D))
        ((actionSlots V G τ l).map (joinedEmb S D)) := by
  rw [sortingSign_actionOrder_eq_itemSign (canJoin_of_joinedPairing S D),
    ← itemSign_map slotItemDegree (joinedItemDegree D) (joinedEmb_injective S D)
      (joinedItemDegree_joinedEmb S D hc₁ hc₂)]
  simp only [itemSign, factorsItems_crossedIndices]

/-- The insertions of the second piece that end at seam points. -/
def crossedListSnd : List (HalfEdge V₂ G₂ τ₂ c) :=
  (List.finRange k).flatMap fun r => (D.end₂ r).getLeft?.toList

/-- The insertions of the first piece that end at seam points against residual coordinates. -/
def crossedListFst : List (HalfEdge V₁ G₁ τ₁ a) :=
  (List.finRange k).flatMap fun r => if (D.end₂ r).isRight then (D.end₁ r).getLeft?.toList else []

/-- Two residual coordinates that end at one seam point, that of the second part first. -/
def seamResidualPair (r : Fin k) : Option (Fin l.length × Fin l.length) :=
  (D.end₂ r).getRight?.bind fun j => (D.end₁ r).getRight?.map fun j' =>
    (S.posSnd j.1, S.posFst j'.1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- What replaces the crossings, by kinds. -/
theorem flatMap_mergedIndices_perm :
    ((List.finRange k).flatMap (mergedIndices S D)).Perm
      ((crossedListSnd D).map (fun h => Sum.inl (Sum.inr (S.halfEdgeEquiv (Sum.inr h)))) ++
        (crossedListFst D).map (fun g => Sum.inl (Sum.inr (S.halfEdgeEquiv (Sum.inl g)))) ++
        ((List.finRange k).flatMap fun r => (seamResidualPair S D r).toList).flatMap
          fun ab => [Sum.inr ab.1, Sum.inr ab.2]) := by
  simp only [crossedListSnd, crossedListFst, List.map_flatMap, List.flatMap_assoc]
  refine List.Perm.trans ?_ ((List.Perm.append_right _
    (List.flatMap_append_perm _ _ _).symm))
  refine List.Perm.trans ?_ (List.flatMap_append_perm _ _ _).symm
  refine List.Perm.of_eq (List.flatMap_congr fun r _ => ?_)
  rcases e₂ : D.end₂ r with h | j <;> rcases e₁ : D.end₁ r with g | j' <;>
    simp [mergedIndices, seamResidualPair, e₁, e₂]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The crossed insertions of the second piece. -/
theorem filter_crossedSnd_perm :
    ((insertionList V₂ G₂ τ₂ c).filter fun h => (D.1.2.2 (Sum.inl (Sum.inl h))).isRight).Perm
      (crossedListSnd D) := by
  refine (List.perm_ext_iff_of_nodup (nodup_insertionList.filter _) ?_).2 fun h => ?_
  · refine nodup_flatMap_toList _ fun r r' x e e' => end₂_injective D ?_
    rw [Sum.getLeft?_eq_some_iff.1 e, Sum.getLeft?_eq_some_iff.1 e']
  · simp only [crossedListSnd, List.mem_filter, mem_insertionList, true_and, List.mem_flatMap,
      List.mem_finRange, Option.mem_toList, Sum.getLeft?_eq_some_iff]
    constructor
    · intro e
      obtain ⟨r, e⟩ := Sum.isRight_iff.1 e
      exact ⟨r, (eq_end₂_of_apply D e).symm⟩
    · rintro ⟨r, e⟩
      rw [← e, seamPairings_apply_end₂]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The crossed insertions of the first piece against residual coordinates. -/
theorem filter_crossedFst_perm :
    ((insertionList V₁ G₁ τ₁ a).filter fun g =>
        (D.1.2.1 (Sum.inl (Sum.inl g))).elim (fun _ => false) fun r => (D.end₂ r).isRight).Perm
      (crossedListFst D) := by
  refine (List.perm_ext_iff_of_nodup (nodup_insertionList.filter _) ?_).2 fun g => ?_
  · simp only [crossedListFst,
      show ∀ (p : Prop) [Decidable p] (o : Option (HalfEdge V₁ G₁ τ₁ a)),
        (if p then o.toList else []) = (if p then o else none).toList from
          fun p _ o => (apply_ite Option.toList p o none).symm]
    refine nodup_flatMap_toList _ fun r r' x e e' => end₁_injective D ?_
    split at e <;> split at e' <;> simp_all
  · simp only [crossedListFst, List.mem_filter, mem_insertionList, true_and, List.mem_flatMap,
      List.mem_finRange]
    constructor
    · intro e
      rcases e' : D.1.2.1 (Sum.inl (Sum.inl g)) with x | r
      · simp [e'] at e
      · rw [e', Sum.elim_inr] at e
        refine ⟨r, ?_⟩
        simp [e, ← eq_end₁_of_apply D e']
    · rintro ⟨r, e⟩
      split at e
      · rename_i he
        simp only [Option.mem_toList, Sum.getLeft?_eq_some_iff] at e
        rw [← e, seamPairings_apply_end₁]
        exact he
      · simp at e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The joined pairing at an end of the first part. -/
theorem joinedPairing_fst (z : GraphEnd V₁ G₁ τ₁ a) :
    joinedPairing S D (S.endEquiv (Sum.inl z)) =
      S.endEquiv ((D.1.2.1 (Sum.inl z)).elim Sum.inl fun r => Sum.inr (D.end₂ r)) := by
  simp [joinedPairing, SeamPairings.joined]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The joined pairing at an end of the second part. -/
theorem joinedPairing_snd (z : GraphEnd V₂ G₂ τ₂ c) :
    joinedPairing S D (S.endEquiv (Sum.inr z)) =
      S.endEquiv ((D.1.2.2 (Sum.inl z)).elim Sum.inr fun r => Sum.inl (D.end₁ r)) := by
  simp [joinedPairing, SeamPairings.joined]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The insertions among the ends of both parts. -/
theorem isLeft_endEquiv (z : GraphEnd V₁ G₁ τ₁ a ⊕ GraphEnd V₂ G₂ τ₂ c) :
    (S.endEquiv z).isLeft = Sum.elim Sum.isLeft Sum.isLeft z := by
  rcases z with (h | r) | (h | r) <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- An insertion of the first part has a factor in the whole. -/
theorem hasFactor_joined_fst (g : HalfEdge V₁ G₁ τ₁ a) :
    HalfEdge.hasFactor (pairingGraph (joinedPairing S D)) (S.halfEdgeEquiv (Sum.inl g)) =
      (HalfEdge.hasFactor (graphFst D) (behindInsertion false D.1.1 a τ₁ g) ||
        (D.1.2.1 (Sum.inl (Sum.inl g))).elim (fun _ => false) fun r => (D.end₂ r).isRight) := by
  have e : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
    joinedPairing_fst S D (Sum.inl g)
  simp only [HalfEdge.hasFactor, pairingGraph, e, Sum.isLeft_map, graphFst, frontGraph_behind,
    isLeft_endEquiv, S.field_halfEdgeEquiv, field_behindInsertion, Sum.elim_inl]
  rcases e' : D.1.2.1 (Sum.inl (Sum.inl g)) with x | r
  · rcases x <;> simp [behindJoin]
  · have hf : g.field = Sum.inr (D.1.1 r) :=
      (congrArg endField (eq_end₁_of_apply D e')).trans (D.field_end₁ r)
    rcases D.end₂ r <;> simp [behindJoin, hf]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A crossed insertion of the first piece has no factor there. -/
theorem residualCrossing_eq_false_of_hasFactor (g : HalfEdge V₁ G₁ τ₁ a)
    (h : HalfEdge.hasFactor (graphFst D) (behindInsertion false D.1.1 a τ₁ g)) :
    ((D.1.2.1 (Sum.inl (Sum.inl g))).elim (fun _ => false)
      fun r => (D.end₂ r).isRight) = false := by
  rcases e' : D.1.2.1 (Sum.inl (Sum.inl g)) with x | r
  · rfl
  · have hf : g.field = Sum.inr (D.1.1 r) :=
      (congrArg endField (eq_end₁_of_apply D e')).trans (D.field_end₁ r)
    simp [HalfEdge.hasFactor, graphFst, frontGraph_behind, e', behindJoin,
      field_behindInsertion, hf] at h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- An insertion of the second part has a factor in the whole as in its piece. -/
theorem hasFactor_joined_snd (h : HalfEdge V₂ G₂ τ₂ c) :
    HalfEdge.hasFactor (pairingGraph (joinedPairing S D)) (S.halfEdgeEquiv (Sum.inr h)) =
      HalfEdge.hasFactor (graphSnd D) (behindInsertion true D.1.1 c τ₂ h) := by
  have e : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr h))) = _ :=
    joinedPairing_snd S D (Sum.inl h)
  simp only [HalfEdge.hasFactor, pairingGraph, e, Sum.isLeft_map, graphSnd, frontGraph_behind,
    isLeft_endEquiv, S.field_halfEdgeEquiv, field_behindInsertion, Sum.elim_inr]
  rcases e' : D.1.2.2 (Sum.inl (Sum.inl h)) with x | r
  · rcases x <;> simp [behindJoin]
  · have hf : h.field = Sum.inl (D.1.1 r) :=
      (congrArg endField (eq_end₂_of_apply D e')).trans (D.field_end₂ r)
    simp [behindJoin, hf]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A crossed insertion of the second piece has a factor. -/
theorem hasFactor_crossedSnd (h : HalfEdge V₂ G₂ τ₂ c)
    (e : (D.1.2.2 (Sum.inl (Sum.inl h))).isRight) :
    HalfEdge.hasFactor (graphSnd D) (behindInsertion true D.1.1 c τ₂ h) = true := by
  obtain ⟨r, e'⟩ := Sum.isRight_iff.1 e
  have hf : h.field = Sum.inl (D.1.1 r) :=
    (congrArg endField (eq_end₂_of_apply D e')).trans (D.field_end₂ r)
  simp [HalfEdge.hasFactor, field_behindInsertion, hf]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The insertions of the second piece with factors. -/
theorem filter_hasFactor_snd_perm :
    ((insertionList V₂ G₂ τ₂ c).filter fun h =>
        HalfEdge.hasFactor (graphSnd D) (behindInsertion true D.1.1 c τ₂ h)).Perm
      (((insertionList V₂ G₂ τ₂ c).filter fun h =>
          HalfEdge.hasFactor (graphSnd D) (behindInsertion true D.1.1 c τ₂ h) &&
            (D.1.2.2 (Sum.inl (Sum.inl h))).isLeft) ++ crossedListSnd D) := by
  refine ((List.Perm.of_eq (List.filter_congr fun h _ => ?_)).trans
    (filter_or_perm _ (fun h => (D.1.2.2 (Sum.inl (Sum.inl h))).isRight) _ fun h _ e => ?_)).trans
      ((filter_crossedSnd_perm D).append_left _)
  · rcases e : (D.1.2.2 (Sum.inl (Sum.inl h))) with x | r
    · simp
    · simp [hasFactor_crossedSnd D h (by rw [e]; rfl)]
  · simp only [Bool.and_eq_true] at e
    simpa using e.2

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The pairs of residual coordinates of the joined pairing are those at seam points. -/
theorem crossedPairs_perm :
    (crossedPairs side (joinedPairing S D)).Perm
      ((List.finRange k).flatMap fun r => (seamResidualPair S D r).toList) := by
  have hpair : ∀ r ab, seamResidualPair S D r = some ab → ∃ j j', D.end₂ r = Sum.inr j ∧
      D.end₁ r = Sum.inr j' ∧ ab = (S.posSnd j.1, S.posFst j'.1) := fun r ab e => by
    rcases e₂ : D.end₂ r with h | j <;> rcases e₁ : D.end₁ r with g | j' <;>
      simp [seamResidualPair, e₁, e₂] at e
    exact ⟨j, j', rfl, rfl, e.symm⟩
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun ab => ?_
  · refine (List.nodup_finRange _).filterMap fun x x' b hb hb' => ?_
    simp only [Option.mem_def] at hb hb'
    split at hb <;> [skip; simp at hb]
    split at hb <;> [skip; simp at hb]
    split at hb' <;> [skip; simp at hb']
    split at hb' <;> [skip; simp at hb']
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 hb'
    exact (congrArg Prod.fst e).symm
  · refine nodup_flatMap_toList _ fun r r' x e e' => end₂_injective D ?_
    obtain ⟨j, j', e₂, -, rfl⟩ := hpair r x e
    obtain ⟨i, i', e₂', -, h⟩ := hpair r' _ e'
    rw [e₂, e₂', Subtype.ext (S.strictMono_snd.injective (congrArg Prod.fst h))]
  · simp only [crossedPairs, List.mem_filterMap, List.mem_finRange, true_and, List.mem_flatMap,
      Option.mem_toList]
    constructor
    · rintro ⟨x, e⟩
      split at e <;> [skip; simp at e]
      rename_i hx
      split at e <;> [skip; simp at e]
      rename_i hs
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨z, hz⟩ := S.endEquiv.surjective (Sum.inr ⟨x, hx⟩)
      have hp := (congrArg (endPart side S.part) hz).symm.trans (S.endPart_endEquiv z)
      rw [← hz] at hb
      rcases z with z | (h | j)
      · exact absurd (hs.symm.trans hp) Bool.true_eq_false.mp
      · cases hz
      have hj : S.posSnd j.1 = x := congrArg Subtype.val (Sum.inr_injective hz)
      rw [joinedPairing_snd, Sum.getRight?_eq_some_iff] at hb
      rcases e₂ : D.1.2.2 (Sum.inl (Sum.inr j)) with y | r
      · rw [e₂, Sum.elim_inl] at hb
        have h3 := (D.2.2 (Sum.inl (Sum.inr j))).2.2
        rw [e₂] at h3
        rcases y with y | j'
        · cases hb
        · exact h3.elim
      · rw [e₂, Sum.elim_inr] at hb
        rcases e₁ : D.end₁ r with y | j'
        · rw [e₁] at hb
          cases hb
        · rw [e₁] at hb
          have hb' : S.posFst j'.1 = b.1 := congrArg Subtype.val (Sum.inr_injective hb)
          refine ⟨r, ?_⟩
          simp [seamResidualPair, ← eq_end₂_of_apply D e₂, e₁, hj, hb']
    · rintro ⟨r, e⟩
      obtain ⟨j, j', e₂, e₁, rfl⟩ := hpair r _ e
      refine ⟨S.posSnd j.1, ?_⟩
      have hs : variablePart side (l.get (S.posSnd j.1)).1 = true :=
        S.endPart_endEquiv (Sum.inr (Sum.inr j))
      have hn : CompositeIndex.block? (l.get (S.posSnd j.1)).1 = none :=
        (S.block_position (Sum.inr j.1)).trans j.2
      have hq : joinedPairing S D (Sum.inr ⟨S.posSnd j.1, hn⟩) =
          S.endEquiv (Sum.inl (Sum.inr j')) := by
        refine (joinedPairing_snd S D (Sum.inr j)).trans ?_
        rw [← e₂, seamPairings_apply_end₂, Sum.elim_inr, e₁]
      rw [dif_pos hn, if_pos hs, hq]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The factors of the joined graph** are those away from the seam and at the crossings. -/
theorem crossedIndices_perm : (crossedIndices S D).Perm (joinedIndices S D) := by
  have hV := finRange_perm_sum S.bulk
  have hB := finRange_perm_sum S.boundary
  have hI : ((insertionList V G τ l).filter
      (HalfEdge.hasFactor (pairingGraph (joinedPairing S D)))).Perm
      (((insertionList V₁ G₁ τ₁ a).filter fun g =>
          HalfEdge.hasFactor (graphFst D) (behindInsertion false D.1.1 a τ₁ g)).map
            (S.halfEdgeEquiv ∘ Sum.inl) ++
        (crossedListFst D).map (S.halfEdgeEquiv ∘ Sum.inl) ++
        (((insertionList V₂ G₂ τ₂ c).filter fun h =>
          HalfEdge.hasFactor (graphSnd D) (behindInsertion true D.1.1 c τ₂ h) &&
            (D.1.2.2 (Sum.inl (Sum.inl h))).isLeft).map (S.halfEdgeEquiv ∘ Sum.inr) ++
          (crossedListSnd D).map (S.halfEdgeEquiv ∘ Sum.inr))) := by
    refine ((insertionList_perm_parts S).filter _).trans ?_
    rw [List.filter_append, List.filter_map, List.filter_map, ← List.map_append,
      ← List.map_append]
    refine List.Perm.append (List.Perm.map _ ?_) (List.Perm.map _ ?_)
    · refine ((List.Perm.of_eq (List.filter_congr fun g _ => hasFactor_joined_fst S D g)).trans
        (filter_or_perm _ _ _ fun g _ e => residualCrossing_eq_false_of_hasFactor D g e)).trans
          ((filter_crossedFst_perm D).append_left _)
    · exact (List.Perm.of_eq (List.filter_congr fun h _ => hasFactor_joined_snd S D h)).trans
        (filter_hasFactor_snd_perm D)
  have hP := (crossedPairs_perm S D).flatMap_right
    fun ab => ([Sum.inr ab.1, Sum.inr ab.2] : List (GraphSlot V G τ l ⊕ Fin l.length))
  rw [crossedIndices, joinedIndices, graphSlots]
  refine (((((hV.map _).append (hB.map _)).append (hI.map _)).map Sum.inl).append hP).trans ?_
  refine List.Perm.trans ?_ ((flatMap_mergedIndices_perm S D).symm.append_left _)
  simp only [uncrossedIndices, uncrossedFst, uncrossedSnd, List.map_append, List.map_map,
    ← Multiset.coe_eq_coe, ← Multiset.coe_add]
  have hs : ∀ z, slotEquiv S z = Sum.elim
      (Sum.map (Sum.map (S.bulk ∘ Sum.inl) (S.boundary ∘ Sum.inl))
        (S.halfEdgeEquiv ∘ Sum.inl))
      (Sum.map (Sum.map (S.bulk ∘ Sum.inr) (S.boundary ∘ Sum.inr))
        (S.halfEdgeEquiv ∘ Sum.inr)) z := by
    rintro (((_ | _) | _) | ((_ | _) | _)) <;> rfl
  simp only [comp_def, hs, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr]
  abel

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Every insertion in front has a factor in the first piece. -/
theorem hasFactor_seamFst (r : Fin k) :
    HalfEdge.hasFactor (graphFst D) (seamInsertion false D.1.1 a τ₁ r) = true := by
  simp [HalfEdge.hasFactor, field_seamInsertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- An insertion in front has a factor in the second piece against a residual coordinate. -/
theorem hasFactor_seamSnd (r : Fin k) :
    HalfEdge.hasFactor (graphSnd D) (seamInsertion true D.1.1 c τ₂ r) = (D.end₂ r).isRight := by
  simp only [HalfEdge.hasFactor, graphSnd, frontGraph_seam, D.apply_inr₂, field_seamInsertion]
  rcases D.end₂ r with h | j <;> simp [behindJoin]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The slots of the second piece at the seam points. -/
theorem crossSlotSnd_perm :
    ((List.finRange k).map (crossSlotSnd D)).Perm
      ((crossedListSnd D).map (fun h => Sum.inr (behindInsertion true D.1.1 c τ₂ h)) ++
        ((List.finRange k).filter fun r => (D.end₂ r).isRight).map
          fun r => Sum.inr (seamInsertion true D.1.1 c τ₂ r)) := by
  rw [crossedListSnd, List.map_flatMap]
  refine List.Perm.trans ?_ (List.Perm.append_left _ (List.Perm.of_eq
    (show (List.finRange k).flatMap (fun r => if (D.end₂ r).isRight then
        [(Sum.inr (seamInsertion true D.1.1 c τ₂ r) : GraphSlot V₂ G₂ τ₂ _)] else []) = _ from ?_)))
  · refine List.Perm.trans ?_ (List.flatMap_append_perm _ _ _).symm
    rw [List.map_eq_flatMap]
    refine List.Perm.of_eq (List.flatMap_congr fun r _ => ?_)
    rcases e : D.end₂ r with h | j <;> simp [crossSlotSnd, e]
  · induction List.finRange k with
    | nil => rfl
    | cons r L ih =>
      by_cases e : (D.end₂ r).isRight <;> simp [List.flatMap_cons, e, ih]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The factors of the pieces** are those away from the seam and the open crossings. -/
theorem pieceIndices_perm : (pieceIndices D).Perm (openedIndices D) := by
  have h₁ : ((insertionList V₁ G₁ τ₁ (frontRef false D.1.1 a)).filter
      (HalfEdge.hasFactor (graphFst D))).Perm
      (((insertionList V₁ G₁ τ₁ a).filter fun g =>
          HalfEdge.hasFactor (graphFst D) (behindInsertion false D.1.1 a τ₁ g)).map
            (behindInsertion false D.1.1 a τ₁) ++
        (List.finRange k).map (seamInsertion false D.1.1 a τ₁)) := by
    refine ((insertionList_frontRef_perm false D.1.1 a τ₁).filter _).trans (List.Perm.of_eq ?_)
    rw [List.filter_append, List.filter_map, List.filter_map]
    exact congrArg₂ _ rfl (congrArg _ (List.filter_eq_self.2 fun r _ => hasFactor_seamFst D r))
  have h₂ : ((insertionList V₂ G₂ τ₂ (frontRef true D.1.1 c)).filter
      (HalfEdge.hasFactor (graphSnd D))).Perm
      (((insertionList V₂ G₂ τ₂ c).filter fun h =>
          HalfEdge.hasFactor (graphSnd D) (behindInsertion true D.1.1 c τ₂ h) &&
            (D.1.2.2 (Sum.inl (Sum.inl h))).isLeft).map (behindInsertion true D.1.1 c τ₂) ++
        (crossedListSnd D).map (behindInsertion true D.1.1 c τ₂) ++
        ((List.finRange k).filter fun r => (D.end₂ r).isRight).map
          (seamInsertion true D.1.1 c τ₂)) := by
    refine ((insertionList_frontRef_perm true D.1.1 c τ₂).filter _).trans ?_
    rw [List.filter_append, List.filter_map, List.filter_map, ← List.map_append]
    exact ((filter_hasFactor_snd_perm D).map _).append
      (List.Perm.of_eq (congrArg _ (List.filter_congr fun r _ => hasFactor_seamSnd D r)))
  have hc : ((List.finRange k).flatMap fun r =>
      ([Sum.inr (crossSlotSnd D r), Sum.inl (crossSlotFst D r)] : List (JoinedItem D))).Perm
      (((List.finRange k).map (crossSlotSnd D)).map Sum.inr ++
        ((List.finRange k).map (crossSlotFst D)).map Sum.inl) := by
    rw [List.map_map, List.map_map, List.map_eq_flatMap, List.map_eq_flatMap]
    exact (List.flatMap_append_perm _ (fun r => [(Sum.inr (crossSlotSnd D r) : JoinedItem D)])
      fun r => [Sum.inl (crossSlotFst D r)]).symm
  rw [pieceIndices, frontRest, frontRest, openedIndices, filter_boundary_frontRef,
    filter_boundary_frontRef]
  refine ((((h₁.map Sum.inr).append_left _).map Sum.inl).append
    (((h₂.map Sum.inr).append_left _).map Sum.inr)).trans ?_
  refine List.Perm.trans ?_ (((hc.trans (((crossSlotSnd_perm D).map Sum.inr).append_right _)
    ).symm).append_left _)
  simp only [uncrossedFst, uncrossedSnd, List.map_append, List.map_map, behindSlot,
    ← Multiset.coe_eq_coe, ← Multiset.coe_add, comp_def, Sum.map_inl, Sum.map_inr, id_eq,
    crossSlotFst]
  abel

/-- The position of a variable behind the fields, renamed. -/
theorem renamePosition_add {A L : ℕ} (pos : Fin A → Fin L) {k : ℕ} (j : Fin A) :
    renamePosition pos k (k + j) = (pos j : ℕ) := by
  simp [renamePosition]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The variable at a position behind the fields. -/
theorem get_behindPosition {k : ℕ} (inA : Bool) (i : Fin k → ι)
    (b : List (G.variables ι).Point) (j : Fin b.length) :
    (frontRef inA i b).get (behindPosition inA i b j) = b.get j :=
  get_frontList_behind inA i b _ _ _ j rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁] in
/-- A renamed index has the same degrees. -/
theorem variableData_partIndex {f : G₁.Res → G.Res} (hf : ∀ r, G.deg (f r) = G₁.deg r)
    {x : CompositeIndex ι G.Res} {y : CompositeIndex ι G₁.Res} (e : x = partIndex ι f y) :
    variableFormDegree G x = variableFormDegree G₁ y ∧
      (G.variables ι).degree x = (G₁.variables ι).degree y := by
  subst e
  rcases y with ⟨_ | _, i, r⟩ | q <;>
    simp [partIndex, variableFormDegree, GaugeData.variables, compositeSpace, hf]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- An item of a part as an item of a piece. -/
theorem joinedEmb_slotEquiv (z : GraphSlot V₁ G₁ τ₁ a ⊕ GraphSlot V₂ G₂ τ₂ c) :
    joinedEmb S D (slotEquiv S z) =
      z.map (behindSlot false D.1.1 a τ₁) (behindSlot true D.1.1 c τ₂) := by
  simp [joinedEmb]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A factor away from the seam of the first piece is that of the joined graph. -/
theorem pieceFactor_behind_fst (hres₁ : ∀ r, G.deg (S.resFst r) = G₁.deg r)
    (hc₁ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inl v))) = V₁.coeffDegree (τ₁ v))
    (z : GraphSlot V₁ G₁ τ₁ a)
    (hf : ∀ g, z = Sum.inr g →
      HalfEdge.hasFactor (graphFst D) (behindInsertion false D.1.1 a τ₁ g)) :
    pieceFactor S D (Sum.inl (behindSlot false D.1.1 a τ₁ z)) =
      crossedFactor S D (Sum.inl (slotEquiv S (Sum.inl z))) := by
  have hpos : ∀ j : Fin a.length, renamePosition S.posFst k (k + j) = (S.posFst j : ℕ) :=
    renamePosition_add _
  rcases z with (v | b) | g
  · exact Prod.ext (congrArg (fun d : ℕ => ((d : ℤ), (none : Option (ℤ × ℕ)))) (hc₁ v).symm)
      (congrArg (fun x => [x]) (joinedEmb_slotEquiv S D (Sum.inl (Sum.inl (Sum.inl v)))).symm)
  · obtain ⟨e₁, e₂⟩ := variableData_partIndex hres₁
      (S.index_fst ((boundaryPositions G₁ a).get b))
    have hl : l.get ((boundaryPositions G l).get (S.boundary (Sum.inl b))) =
        l.get (S.posFst ((boundaryPositions G₁ a).get b)) := by
      rw [S.get_boundaryPositions_boundary]
      rfl
    refine Prod.ext (Prod.ext ?_ ?_)
      (congrArg (fun x => [x]) (joinedEmb_slotEquiv S D (Sum.inl (Sum.inl (Sum.inr b)))).symm)
    · show ((variableFormDegree G₁ _ : ℕ) : ℤ) =
        ((variableFormDegree G (l.get ((boundaryPositions G l).get _)).1 : ℕ) : ℤ)
      rw [get_boundaryPositions_frontRef_behind, get_behindPosition, ← e₁]
      exact congrArg _ (congrArg _ (congrArg _ hl.symm))
    · show some ((G₁.variables ι).degree _, _) =
        some ((G.variables ι).degree (l.get ((boundaryPositions G l).get _)).1, _)
      rw [get_boundaryPositions_frontRef_behind, get_behindPosition, ← e₂]
      refine congrArg some (Prod.ext ?_ ?_)
      · exact congrArg (fun x : (G.variables ι).Point => (G.variables ι).degree x.1) hl.symm
      · refine (hpos _).trans (congrArg Fin.val ?_)
        exact (S.get_boundaryPositions_boundary (Sum.inl b)).symm
  · rcases e : D.1.2.1 (Sum.inl (Sum.inl g)) with x | r
    swap
    · have hF : g.field = Sum.inr (D.1.1 r) :=
        (congrArg endField (eq_end₁_of_apply D e)).trans (D.field_end₁ r)
      have := hf g rfl
      simp [HalfEdge.hasFactor, graphFst, frontGraph_behind, e, behindJoin,
        field_behindInsertion, hF] at this
    have hP : graphFst D (behindInsertion false D.1.1 a τ₁ g) =
        x.map (behindInsertion false D.1.1 a τ₁)
          (fun j => behindPosition false D.1.1 a j.1) := by
      rw [graphFst, frontGraph_behind, e]
      rfl
    have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inl g)) =
        x.map (fun g' => S.halfEdgeEquiv (Sum.inl g')) (fun j => S.posFst j.1) := by
      have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
        joinedPairing_fst S D (Sum.inl g)
      rw [pairingGraph, e', e]
      rcases x with x | x <;> rfl
    have hi : ∀ y, joinedEmb S D (Sum.inr (S.halfEdgeEquiv (Sum.inl y))) =
        Sum.inl (Sum.inr (behindInsertion false D.1.1 a τ₁ y)) := fun y =>
      joinedEmb_slotEquiv S D (Sum.inl (Sum.inr y))
    show ((_, _), _) = renameItems _ (slotItems _ (Sum.inr (S.halfEdgeEquiv (Sum.inl g))))
    simp only [renameItems, slotItems, slotData, slotDegree, slotPosition, slotBlock, behindSlot,
      Sum.map_inr, hP, hQ]
    rcases x with g' | j
    · simp [insertionDegree, hi]
    · obtain ⟨e₁, e₂⟩ := variableData_partIndex hres₁ (S.index_fst j.1)
      simp only [Sum.map_inr, insertionDegree, Option.map_some, parameterDegree,
        get_behindPosition, ← e₁, ← e₂]
      simp [hi, hpos, behindPosition]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A factor away from the seam of the second piece is that of the joined graph. -/
theorem pieceFactor_behind_snd (hres₂ : ∀ r, G.deg (S.resSnd r) = G₂.deg r)
    (hc₂ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inr v))) = V₂.coeffDegree (τ₂ v))
    (z : GraphSlot V₂ G₂ τ₂ c)
    (hx : ∀ g, z = Sum.inr g → (D.1.2.2 (Sum.inl (Sum.inl g))).isLeft) :
    pieceFactor S D (Sum.inr (behindSlot true D.1.1 c τ₂ z)) =
      crossedFactor S D (Sum.inl (slotEquiv S (Sum.inr z))) := by
  have hpos : ∀ j : Fin c.length, renamePosition S.posSnd k (k + j) = (S.posSnd j : ℕ) :=
    renamePosition_add _
  rcases z with (v | b) | g
  · exact Prod.ext (congrArg (fun d : ℕ => ((d : ℤ), (none : Option (ℤ × ℕ)))) (hc₂ v).symm)
      (congrArg (fun x => [x]) (joinedEmb_slotEquiv S D (Sum.inr (Sum.inl (Sum.inl v)))).symm)
  · obtain ⟨e₁, e₂⟩ := variableData_partIndex hres₂
      (S.index_snd ((boundaryPositions G₂ c).get b))
    have hl : l.get ((boundaryPositions G l).get (S.boundary (Sum.inr b))) =
        l.get (S.posSnd ((boundaryPositions G₂ c).get b)) := by
      rw [S.get_boundaryPositions_boundary]
      rfl
    refine Prod.ext (Prod.ext ?_ ?_)
      (congrArg (fun x => [x]) (joinedEmb_slotEquiv S D (Sum.inr (Sum.inl (Sum.inr b)))).symm)
    · show ((variableFormDegree G₂ _ : ℕ) : ℤ) =
        ((variableFormDegree G (l.get ((boundaryPositions G l).get _)).1 : ℕ) : ℤ)
      rw [get_boundaryPositions_frontRef_behind, get_behindPosition, ← e₁]
      exact congrArg _ (congrArg _ (congrArg _ hl.symm))
    · show some ((G₂.variables ι).degree _, _) =
        some ((G.variables ι).degree (l.get ((boundaryPositions G l).get _)).1, _)
      rw [get_boundaryPositions_frontRef_behind, get_behindPosition, ← e₂]
      refine congrArg some (Prod.ext ?_ ?_)
      · exact congrArg (fun x : (G.variables ι).Point => (G.variables ι).degree x.1) hl.symm
      · refine (hpos _).trans (congrArg Fin.val ?_)
        exact (S.get_boundaryPositions_boundary (Sum.inr b)).symm
  · rcases e : D.1.2.2 (Sum.inl (Sum.inl g)) with x | r
    swap
    · have := hx g rfl
      simp [e] at this
    have hP : graphSnd D (behindInsertion true D.1.1 c τ₂ g) =
        x.map (behindInsertion true D.1.1 c τ₂)
          (fun j => behindPosition true D.1.1 c j.1) := by
      rw [graphSnd, frontGraph_behind, e]
      rfl
    have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inr g)) =
        x.map (fun g' => S.halfEdgeEquiv (Sum.inr g')) (fun j => S.posSnd j.1) := by
      have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr g))) = _ :=
        joinedPairing_snd S D (Sum.inl g)
      rw [pairingGraph, e', e]
      rcases x with x | x <;> rfl
    have hi : ∀ y, joinedEmb S D (Sum.inr (S.halfEdgeEquiv (Sum.inr y))) =
        Sum.inr (Sum.inr (behindInsertion true D.1.1 c τ₂ y)) := fun y =>
      joinedEmb_slotEquiv S D (Sum.inr (Sum.inr y))
    show ((_, _), _) = renameItems _ (slotItems _ (Sum.inr (S.halfEdgeEquiv (Sum.inr g))))
    simp only [renameItems, slotItems, slotData, slotDegree, slotPosition, slotBlock, behindSlot,
      Sum.map_inr, hP, hQ]
    rcases x with g' | j
    · simp [insertionDegree, hi]
    · obtain ⟨e₁, e₂⟩ := variableData_partIndex hres₂ (S.index_snd j.1)
      simp only [Sum.map_inr, insertionDegree, Option.map_some, parameterDegree,
        get_behindPosition, ← e₁, ← e₂]
      simp [hi, hpos, behindPosition]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The two factors at a seam point are those of the crossing. -/
theorem map_pieceFactor_crossSlots (r : Fin k) :
    [pieceFactor S D (Sum.inr (crossSlotSnd D r)), pieceFactor S D (Sum.inl (crossSlotFst D r))] =
      (seamCrossing S D r).opened := by
  have h₂ : (pieceFactor S D (Sum.inr (crossSlotSnd D r))).2 =
      (seamCrossing S D r).firstItems ++ [(seamCrossing S D r).left] := by
    rcases e : D.end₂ r with h | j
    · have hP : graphSnd D (behindInsertion true D.1.1 c τ₂ h) =
          Sum.inl (seamInsertion true D.1.1 c τ₂ r) := by
        have h' := seamPairings_apply_end₂ D r
        rw [e] at h'
        rw [graphSnd, frontGraph_behind, h']
        rfl
      simp [pieceFactor, crossSlotSnd, seamCrossing, e, slotBlock, hP]
    · have hP : (graphSnd D (seamInsertion true D.1.1 c τ₂ r)).getLeft? = none := by
        rw [graphSnd, frontGraph_seam, D.apply_inr₂, e]
        rfl
      simp [pieceFactor, crossSlotSnd, seamCrossing, e, slotBlock, hP]
  have h₁ : (pieceFactor S D (Sum.inl (crossSlotFst D r))).2 =
      (seamCrossing S D r).right :: (seamCrossing S D r).secondItems := by
    have hP : graphFst D (seamInsertion false D.1.1 a τ₁ r) =
        behindJoin false D.1.1 a τ₁ (Sum.inl (D.end₁ r)) := by
      rw [graphFst, frontGraph_seam, D.apply_inr₁]
    rcases e : D.end₁ r with g | j <;>
      simp [pieceFactor, crossSlotFst, seamCrossing, e, slotBlock, hP, behindJoin]
  exact congrArg₂ (fun x y => [x, y]) (Prod.ext rfl h₂) (Prod.ext rfl h₁)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **Away from the seam the pieces have the factors of the joined graph.** -/
theorem map_pieceFactor_openedIndices
    (hres₁ : ∀ r, G.deg (S.resFst r) = G₁.deg r) (hres₂ : ∀ r, G.deg (S.resSnd r) = G₂.deg r)
    (hc₁ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inl v))) = V₁.coeffDegree (τ₁ v))
    (hc₂ : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inr v))) = V₂.coeffDegree (τ₂ v)) :
    (openedIndices D).map (pieceFactor S D) =
      (uncrossedIndices S D).map (crossedFactor S D) ++
        (List.ofFn (seamCrossing S D)).flatMap Crossing.opened := by
  simp only [openedIndices, uncrossedIndices, List.map_append, List.map_map, List.map_flatMap]
  refine congrArg₂ _ (congrArg₂ _ (List.map_congr_left fun z hz => ?_)
    (List.map_congr_left fun z hz => ?_)) ?_
  · refine pieceFactor_behind_fst S D hres₁ hc₁ z fun g e => ?_
    subst e
    simp [uncrossedFst, List.mem_filter] at hz
    exact hz.2
  · refine pieceFactor_behind_snd S D hres₂ hc₂ z fun g e => ?_
    subst e
    simp [uncrossedSnd, List.mem_filter] at hz
    exact hz.2.2
  · rw [List.ofFn_eq_map, List.flatMap_map]
    exact List.flatMap_congr fun r _ => map_pieceFactor_crossSlots S D r

end QuantisationTheory.BVBFV
