/-
An edge cut into the coordinates of two representatives.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutEdgeIntegrand
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.CutGraphs

/-!
# Two coordinates of different basis elements in front

For two basis elements `r` and `r'` the list `z⁺_{r'} :: z_r :: l` has the boundary vertices and
the insertions of `l`, and its graphs are those of the list `z⁺_r :: z_r :: l`, so the cuttable
edges on `l` with one end carrying the form of `r` and the other that of `r'`.

## Main definitions

* `QuantisationTheory.BVBFV.pairList`: the list.
* `QuantisationTheory.BVBFV.pairGraph`: the graph with an edge cut into the two coordinates.

## Main results

* `QuantisationTheory.BVBFV.pairGraph_apply`
* `QuantisationTheory.BVBFV.sum_isGraph_pairList`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} {τ : Fin k → V.Monomial}

section Transport

variable {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding items have one degree. -/
theorem slotItemDegree_slotTransport (s : GraphSlot V G τ l) :
    slotItemDegree (slotTransport V hf hblock τ s) = slotItemDegree s := by
  rcases s with (v | b) | h
  · rfl
  · exact congrArg (fun z : Bool × List ι => compositeDegree n z.1 z.2.length)
      (blockAt_relabel hf hblock b)
  · exact congrArg (fieldDegree n) (field_relabel hf hblock h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items in the order of the action correspond. -/
theorem actionSlots_slotTransport :
    actionSlots V G τ l' = (actionSlots V G τ l).map (slotTransport V hf hblock τ) := by
  have hfin : List.finRange (boundaryCount G l') = (List.finRange (boundaryCount G l)).map
      (Fin.cast (boundaryCount_relabel hf).symm) := by
    apply List.ext_getElem <;> simp [boundaryCount_relabel hf]
  simp only [actionSlots, List.map_append, List.map_flatMap, List.map_cons, List.map_map]
  congr 1
  · refine List.flatMap_congr fun v _ => ?_
    simp only [bulkInsertions, List.map_map]
    rfl
  · rw [hfin, List.flatMap_map]
    refine List.flatMap_congr fun b _ => ?_
    have hlen : (blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b)).2.length =
        (blockAt G l b).2.length := congrArg (fun z => z.2.length) (blockAt_relabel hf hblock b)
    simp only [boundaryInsertions, List.map_map]
    rw [show List.finRange (blockAt G l' (Fin.cast (boundaryCount_relabel hf).symm b)).2.length =
      (List.finRange (blockAt G l b).2.length).map (Fin.cast hlen.symm) by
        apply List.ext_getElem <;> simp [hlen], List.map_map]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding joins have corresponding blocks. -/
theorem slotBlock_slotTransport {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    {P' : HalfEdge V G τ l' → HalfEdge V G τ l' ⊕ Fin l'.length} (s : GraphSlot V G τ l)
    (hs : ∀ h, s = Sum.inr h →
      P' (relabel V hf hblock τ h) = Sum.map (relabel V hf hblock τ) f (P h)) :
    slotBlock P' (slotTransport V hf hblock τ s) =
      (slotBlock P s).map (slotTransport V hf hblock τ) := by
  rcases s with v | h
  · rfl
  · show Sum.inr (relabel V hf hblock τ h) :: _ = _
    rw [hs h rfl]
    rcases hP : P h with h' | a <;> simp [slotBlock, hP, slotTransport]

end Transport

/-- The list with the coordinates `z⁺` of `r'` and `z` of `r` of one component in front. -/
abbrev pairList (l : List (G.variables ι).Point) (j : ι) (r r' : G.Res) :
    List (G.variables ι).Point :=
  residualPoint G false j r' :: residualPoint G true j r :: l

variable {l : List (G.variables ι).Point} {j : ι} {r r' : G.Res}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices are those of the list. -/
theorem boundaryPositions_pairList :
    boundaryPositions G (pairList l j r r') =
      (boundaryPositions G l).map (fun a => (a.succ.succ : Fin (pairList l j r r').length)) := by
  have hfin : List.finRange (pairList l j r r').length =
      0 :: 1 :: (List.finRange l.length).map
        (fun a => (a.succ.succ : Fin (pairList l j r r').length)) := by
    show List.finRange (l.length + 1 + 1) = _
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map]
    rfl
  rw [boundaryPositions, boundaryPositions, hfin,
    List.filter_cons_of_neg (by simp [residualPoint, CompositeIndex.block?]),
    List.filter_cons_of_neg (by simp [residualPoint, CompositeIndex.block?]), List.filter_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The variables keep their words. -/
theorem block_pairList (a : Fin l.length) :
    CompositeIndex.block? ((pairList l j r r').get a.succ.succ).1 =
      CompositeIndex.block? (l.get a).1 :=
  rfl

variable (V j r r') in
/-- The insertions on the longer list. -/
abbrev pairRelabel : HalfEdge V G τ l ≃ HalfEdge V G τ (pairList l j r r') :=
  relabel V boundaryPositions_pairList block_pairList τ

variable (V j r r') in
/-- The slots on the longer list. -/
abbrev pairSlot : GraphSlot V G τ l → GraphSlot V G τ (pairList l j r r') :=
  slotTransport V boundaryPositions_pairList block_pairList τ

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices of the two lists with coordinates in front. -/
theorem boundaryPositions_cutToPair :
    boundaryPositions G (pairList l j r r') = (boundaryPositions G (cutList l j r)).map
      (Equiv.refl (Fin (l.length + 1 + 1))) := by
  rw [boundaryPositions_pairList, boundaryPositions_cutList, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The variables of the two lists with coordinates in front have the same words. -/
theorem block_cutToPair (a : Fin (cutList l j r).length) :
    CompositeIndex.block? ((pairList l j r r').get (Equiv.refl (Fin (l.length + 1 + 1)) a)).1 =
      CompositeIndex.block? ((cutList l j r).get a).1 := by
  rcases cutPosition_cases a with ⟨c, rfl⟩ | rfl | rfl <;> rfl

variable (V j r r') in
/-- The correspondence of the joins on the two lists with coordinates in front. -/
abbrev cutToPair :
    (HalfEdge V G τ (cutList l j r) →
        HalfEdge V G τ (cutList l j r) ⊕ Fin (cutList l j r).length) ≃
      (HalfEdge V G τ (pairList l j r r') →
        HalfEdge V G τ (pairList l j r r') ⊕ Fin (pairList l j r r').length) :=
  graphTransport V boundaryPositions_cutToPair block_cutToPair τ

/-- The graph with the edge from `g` to `g'` cut: `g` carries the coordinate of `r` and `g'` that
of `r'`. -/
def pairGraph (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (g g' : HalfEdge V G τ l)
    (j : ι) (r r' : G.Res) :
    HalfEdge V G τ (pairList l j r r') →
      HalfEdge V G τ (pairList l j r r') ⊕ Fin (pairList l j r r').length :=
  cutToPair V j r r' (cutGraph P g g' j r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The correspondence of the insertions in two steps. -/
theorem relabel_cutRelabel (h : HalfEdge V G τ l) :
    relabel V (boundaryPositions_cutToPair (r' := r')) block_cutToPair τ (cutRelabel V j r h) =
      pairRelabel V j r r' h := by
  rcases h with h | h <;> rfl

variable {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} {g g' : HalfEdge V G τ l}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The joins of the cut graph**: the two ends carry the coordinates, the other insertions are
joined as before. -/
theorem pairGraph_apply (hne : g' ≠ g) :
    pairGraph P g g' j r r' (pairRelabel V j r r' g) = Sum.inr (Fin.succ 0) ∧
      pairGraph P g g' j r r' (pairRelabel V j r r' g') = Sum.inr 0 ∧
      ∀ h, h ≠ g → h ≠ g' → pairGraph P g g' j r r' (pairRelabel V j r r' h) =
        Sum.map (pairRelabel V j r r')
          (fun a => (a.succ.succ : Fin (pairList l j r r').length)) (P h) := by
  refine ⟨?_, ?_, fun h h₁ h₂ => ?_⟩
  · rw [pairGraph, ← relabel_cutRelabel, cutToPair, graphTransport_apply, cutGraph_left]
    rfl
  · rw [pairGraph, ← relabel_cutRelabel, cutToPair, graphTransport_apply, cutGraph_right hne]
    rfl
  · rw [pairGraph, ← relabel_cutRelabel, cutToPair, graphTransport_apply, cutGraph_of_ne h₁ h₂]
    rcases P h with u | u
    · exact congrArg Sum.inl (relabel_cutRelabel u)
    · rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The graphs of the two lists with coordinates in front agree. -/
theorem isGraph_cutToPair
    (Q : HalfEdge V G τ (cutList l j r) →
      HalfEdge V G τ (cutList l j r) ⊕ Fin (cutList l j r).length) :
    IsGraph V G τ (pairList l j r r') (cutToPair V j r r' Q) ↔
      IsGraph V G τ (cutList l j r) Q := by
  refine isGraph_graphTransport_of_canBeLeaf _ _ (fun u a => ?_) Q
  simp only [HalfEdge.CanBeLeaf, field_relabel]
  rcases cutPosition_cases a with ⟨c, rfl⟩ | rfl | rfl
  · exact Iff.rfl
  · constructor <;> rintro ⟨i, t, ⟨hu, e⟩ | ⟨hu, e⟩⟩
    · cases (Sum.inl.inj e : ((false, j, r') : Bool × ι × G.Res) = (true, i, t))
    · cases (Sum.inl.inj e : ((false, j, r') : Bool × ι × G.Res) = (false, i, t))
      exact ⟨j, r, Or.inr ⟨hu, rfl⟩⟩
    · cases (Sum.inl.inj e : ((false, j, r) : Bool × ι × G.Res) = (true, i, t))
    · cases (Sum.inl.inj e : ((false, j, r) : Bool × ι × G.Res) = (false, i, t))
      exact ⟨j, r', Or.inr ⟨hu, rfl⟩⟩
  · exact Iff.rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The cut graph is a graph.** -/
theorem isGraph_pairGraph (hc : IsCuttable P g g' j) :
    IsGraph V G τ (pairList l j r r') (pairGraph P g g' j r r') :=
  (isGraph_cutToPair _).2 (isGraph_cutGraph hc)

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The graphs on the longer list** are the cut cuttable edges. -/
theorem sum_isGraph_pairList {A : Type*} [AddCommMonoid A]
    (F : (HalfEdge V G τ (pairList l j r r') →
      HalfEdge V G τ (pairList l j r r') ⊕ Fin (pairList l j r r').length) → A) :
    ∑ P' ∈ Finset.univ.filter (IsGraph V G τ (pairList l j r r')), F P' =
      ∑ t ∈ cuttableEdges V τ l j, F (pairGraph t.1 t.2.1 t.2.2 j r r') :=
  ((Finset.sum_equiv (cutToPair V j r r')
    (fun Q => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, isGraph_cutToPair])
    fun _ _ => rfl).symm).trans (sum_isGraph_cutList fun Q => F (cutToPair V j r r' Q))

end QuantisationTheory.BVBFV
