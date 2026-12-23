/-
The order of the action of insertions joined in pairs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphContraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Basic

/-!
# The action of insertions joined in pairs

For insertions joined in pairs of opposite fields, the others carrying variables, the sign of the
order of the action is the sign of sorting the items into the factors.  Residual variables need not
all be carried, as when two of them are paired with each other.

## Main definitions

* `QuantisationTheory.BVBFV.slotItems`: the data and items of the factor at a slot.

## Main results

* `QuantisationTheory.BVBFV.sortingSign_actionOrder_eq_itemSign`
* `QuantisationTheory.BVBFV.isBalanced_slotItems`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Any key that increases along the items of the factors gives the sign of sorting into them. -/
theorem itemSign_eq_sortingSign_key {J : Type*} [DecidableEq J] (deg : J → ℤ)
    {F : List (ItemFactor J)} {act : List J} (key : J → ℕ)
    (hF : (factorsItems F).Pairwise fun s t => key s < key t)
    (hact : ∀ z ∈ act, z ∈ factorsItems F) :
    itemSign deg F act = sortingSign (keyed deg key act) := by
  have hnd : (factorsItems F).Nodup := hF.imp fun h e => h.ne (congrArg _ e)
  refine sortingSign_congr_key deg _ fun a ha b hb => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (hact a ha)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (hact b hb)
  simp only [hnd.idxOf_getElem]
  refine ⟨fun h => List.pairwise_iff_getElem.1 hF i j hi hj h, fun h => ?_⟩
  rcases lt_trichotomy i j with e | e | e
  · exact e
  · subst e; exact absurd h (lt_irrefl _)
  · exact absurd h (List.pairwise_iff_getElem.1 hF j i hj hi e).not_gt

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)

/-- The data and items of the factor at a slot. -/
def slotItems (z : GraphSlot V G τ l) : ItemFactor (GraphSlot V G τ l) :=
  (slotData P z, slotBlock P z)

variable {P} (hP : ∀ h h', P h = Sum.inl h' → P h' = Sum.inl h ∧ h.CanJoin h')

include hP

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Of two joined insertions the one with the factor comes first. -/
theorem joined_rank {h : HalfEdge V G τ l} (hh : HalfEdge.hasFactor P h) :
    HalfEdge.rank P h = k + boundaryCount G l + 2 * h.position ∧
      ∀ h', P h = Sum.inl h' → HalfEdge.hasFactor P h' = false ∧
        HalfEdge.rank P h' = k + boundaryCount G l + (2 * h.position + 1) := by
  refine ⟨?_, fun h' e => ?_⟩
  · rcases hPh : P h with h' | a <;> rcases hf : h.field with i | i <;>
      simp_all [HalfEdge.rank, HalfEdge.hasFactor]
  · obtain ⟨e', ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP h h' e <;>
      simp_all [HalfEdge.rank, HalfEdge.hasFactor]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions in the factors are all, by increasing rank. -/
theorem perm_and_pairwise_insertionBlocks :
    ((((insertionList V G τ l).filter (HalfEdge.hasFactor P)).flatMap
        fun h => h :: (P h).getLeft?.toList).Perm (insertionList V G τ l)) ∧
      (((insertionList V G τ l).filter (HalfEdge.hasFactor P)).flatMap
        fun h => h :: (P h).getLeft?.toList).Pairwise
          fun h h' => HalfEdge.rank P h < HalfEdge.rank P h' := by
  classical
  have hval : ∀ h, HalfEdge.hasFactor P h → ∀ z ∈ h :: (P h).getLeft?.toList,
      k + boundaryCount G l + 2 * h.position ≤ HalfEdge.rank P z ∧
        HalfEdge.rank P z ≤ k + boundaryCount G l + (2 * h.position + 1) := fun h hh z hz => by
    obtain ⟨e1, e2⟩ := joined_rank hP hh
    simp only [List.mem_cons, Option.mem_toList, Sum.getLeft?_eq_some_iff] at hz
    rcases hz with rfl | hz
    · omega
    · rw [(e2 z hz).2]; omega
  have hsorted : (((insertionList V G τ l).filter (HalfEdge.hasFactor P)).flatMap
      fun h => h :: (P h).getLeft?.toList).Pairwise
        fun h h' => HalfEdge.rank P h < HalfEdge.rank P h' := by
    refine List.pairwise_flatMap.2 ⟨fun h hh => ?_,
      (pairwise_position_insertionList.filter _).imp_of_mem fun {h h'} hh hh' hlt z hz z' hz' => ?_⟩
    · obtain ⟨e1, e2⟩ := joined_rank hP (List.mem_filter.1 hh).2
      rcases hPh : P h with h' | a
      · simp only [Sum.getLeft?_inl, Option.toList_some, List.pairwise_pair]
        rw [e1, (e2 h' hPh).2]
        omega
      · simp
    · have h1 := hval h (List.mem_filter.1 hh).2 z hz
      have h2 := hval h' (List.mem_filter.1 hh').2 z' hz'
      omega
  refine ⟨(List.perm_ext_iff_of_nodup (hsorted.imp fun h e => h.ne (congrArg _ e))
    nodup_insertionList).2 fun a => ⟨fun _ => mem_insertionList a, fun _ => ?_⟩, hsorted⟩
  by_cases ha : HalfEdge.hasFactor P a
  · exact List.mem_flatMap.2 ⟨a, List.mem_filter.2 ⟨mem_insertionList a, ha⟩, List.mem_cons_self⟩
  · rcases hPa : P a with h | b
    · obtain ⟨e', hj, -⟩ := hP a h hPa
      refine List.mem_flatMap.2 ⟨h, List.mem_filter.2 ⟨mem_insertionList h, ?_⟩,
        List.mem_cons_of_mem _ (by simp [e'])⟩
      rcases hj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp_all [HalfEdge.hasFactor]
    · simp [HalfEdge.hasFactor, hPa] at ha

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of the factors are those of the action. -/
theorem perm_factorsItems_slotItems :
    (factorsItems ((graphSlots V G τ l P).map (slotItems P))).Perm (actionSlots V G τ l) := by
  refine List.Perm.trans ?_ actionSlots_perm.symm
  have e : factorsItems ((graphSlots V G τ l P).map (slotItems P)) =
      (graphSlots V G τ l P).flatMap (slotBlock P) := by
    simp [factorsItems, slotItems, List.flatMap_map]
  rw [e]
  simp only [graphSlots, List.flatMap_append, List.flatMap_map, slotBlock, List.map_append,
    List.map_map]
  refine List.Perm.append ?_ ?_
  · rw [← List.map_eq_flatMap, ← List.map_eq_flatMap]
    rfl
  · refine List.Perm.trans (List.Perm.of_eq ?_)
      ((perm_and_pairwise_insertionBlocks hP).1.map Sum.inr)
    rw [List.map_flatMap]
    refine List.flatMap_congr fun h _ => ?_
    rcases P h with h' | a <;> rfl

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of the order of the action** is that of sorting the items into the factors. -/
theorem sortingSign_actionOrder_eq_itemSign :
    sortingSign (actionOrder V G τ l (HalfEdge.rank P)) =
      itemSign slotItemDegree ((graphSlots V G τ l P).map (slotItems P))
        (actionSlots V G τ l) := by
  set F := factorsItems ((graphSlots V G τ l P).map (slotItems P))
  have hF : F.Pairwise fun s s' =>
      slotKey (HalfEdge.rank P) s < slotKey (HalfEdge.rank P) s' := by
    have e : F = ((List.finRange k).map fun v => Sum.inl (Sum.inl v)) ++
        ((List.finRange (boundaryCount G l)).map fun b => Sum.inl (Sum.inr b)) ++
          (((insertionList V G τ l).filter (HalfEdge.hasFactor P)).flatMap
            fun h => h :: (P h).getLeft?.toList).map Sum.inr := by
      simp only [F, slotItems, graphSlots, List.flatMap_append,
        List.flatMap_map, slotBlock, ← List.map_eq_flatMap, List.map_flatMap]
      congr 1
      exact List.flatMap_congr fun h _ => by rcases P h with h' | a <;> rfl
    have hk : ∀ z, k + boundaryCount G l ≤ HalfEdge.rank P z := fun z => by
      unfold HalfEdge.rank
      omega
    rw [e, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨List.pairwise_map.2 ((List.pairwise_lt_finRange k).imp fun h => h),
      List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h k),
      fun a ha b hb => ?_⟩, List.pairwise_map.2 (perm_and_pairwise_insertionBlocks hP).2,
      fun a ha b hb => ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hb
      simp only [slotKey]
      omega
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hb
      have := hk g
      rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha <;>
        simp only [slotKey] <;> omega
  rw [actionOrder_eq_keyed]
  exact (itemSign_eq_sortingSign_key slotItemDegree _ hF fun z hz =>
    (perm_factorsItems_slotItems hP).mem_iff.2 hz).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The items of a factor have the parity of its form and parameter.** -/
theorem isBalanced_slotItems (hleaf : ∀ h a, P h = Sum.inr a → h.CanBeLeaf a)
    (hdeg : ∀ r, G.deg r ≤ n + 1) {z : GraphSlot V G τ l}
    (hz : z ∈ graphSlots V G τ l P) : IsBalanced slotItemDegree (slotItems P z) := by
  have hp : degreeTotal (slotData P z).2.toList = parameterDegree l (slotPosition P z) := by
    cases e : slotPosition P z <;> simp [slotData, e, degreeTotal, parameterDegree]
  simp only [IsBalanced, slotItems, hp]
  rcases z with (v | b) | g
  · simp [slotBlock, slotItemDegree, slotData, slotDegree, slotPosition, parameterDegree]
  · have hb : blockAt G l b = ((CompositeIndex.block?
        (l.get ((boundaryPositions G l).get b)).1).getD (true, [])) := rfl
    simp only [slotBlock, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      slotItemDegree, slotData, slotDegree, slotPosition, parameterDegree, hb]
    have hsome := isSome_block_boundaryPositions (G := G) (l := l) b
    revert hsome
    rcases l.get ((boundaryPositions G l).get b) with ⟨(⟨_, _, _⟩ | ⟨inA, I, q⟩), v⟩ <;>
      intro hsome
    · simp [CompositeIndex.block?] at hsome
    · simp only [CompositeIndex.block?, Option.getD_some, variableFormDegree]
      rw [show (G.variables ι).degree (Sum.inr (inA, I, q)) =
        compositeDegree n inA I.1.length - (q : ℤ) from rfl]
      push_cast
      ring
  · have hf : HalfEdge.hasFactor P g := by
      simp only [graphSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
        and_false, exists_false, false_or, exists_eq_right, List.mem_filter] at hz
      exact hz.2
    rcases hPg : P g with g' | a
    · obtain ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP g g' hPg
      · simp [slotBlock, hPg, slotItemDegree, slotData, slotDegree, insertionDegree,
          slotPosition, parameterDegree, fieldDegree, h1, h2]
      · simp [HalfEdge.hasFactor, hPg, h1] at hf
    · obtain ⟨i, r, hl⟩ := hleaf g a hPg
      simp only [slotBlock, hPg, Sum.getLeft?_inr, Option.map_none, Option.toList_none,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, slotItemDegree, slotData,
        slotDegree, insertionDegree, slotPosition, parameterDegree]
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [variableFormDegree, h1, h2, fieldDegree]
        rw [show (G.variables ι).degree (Sum.inl (true, i, r)) = 1 - (G.deg r : ℤ) from rfl]
        push_cast
        ring
      · simp only [variableFormDegree, h1, h2, fieldDegree]
        rw [show (G.variables ι).degree (Sum.inl (false, i, r)) = (G.deg r : ℤ) - 2 from rfl]
        push_cast [Nat.cast_sub (hdeg r)]
        ring_nf

end QuantisationTheory.BVBFV
