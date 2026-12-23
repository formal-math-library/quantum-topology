/-
A part of a graph that is joined only within itself.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.SplitSlots
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport

/-!
# Subgraphs closed under joining

Some bulk vertices and some variables of a graph carry a graph of their own when all their
insertions are joined among themselves.  The factors at their places are then those of this
graph, pulled back to the smaller configurations.

## Main definitions

* `QuantisationTheory.BVBFV.Union.placeMap`: the place of a slot of the part among all slots.
* `QuantisationTheory.BVBFV.Union.IsSubgraph`: the part is joined only within itself.

## Main results

* `QuantisationTheory.BVBFV.Union.IsSubgraph.slotHom_placeMap`: the factors of the part.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {S l : List (G.variables ι).Point} (f : VariableEmbedding S l) {a K : ℕ} (ev : Fin a → Fin K)
  {τ : Fin K → V.Monomial}

/-- The place among all slots of a slot of the part. -/
def placeMap : GraphSlot V G (fun i => τ (ev i)) S → GraphSlot V G τ l :=
  Sum.map (Sum.map ev f.vertex) (f.insertion ev)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Different slots of the part have different places. -/
theorem injective_placeMap (hev : Injective ev) :
    Injective (placeMap f ev (V := V) (τ := τ)) :=
  (hev.sumMap f.strictMono_vertex.injective).sumMap (f.injective_insertion hev)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An item keeps its degree. -/
theorem slotItemDegree_placeMap (s : GraphSlot V G (fun i => τ (ev i)) S) :
    slotItemDegree (placeMap f ev s) = slotItemDegree s := by
  rcases s with (v | b) | g
  · rfl
  · simp only [placeMap, Sum.map_inl, Sum.map_inr, slotItemDegree, f.blockAt_vertex]
  · simp only [placeMap, Sum.map_inr, slotItemDegree, f.field_insertion]

/-- The insertions of the part are joined as in `Q`, so only among themselves. -/
def IsSubgraph (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (Q : HalfEdge V G (fun i => τ (ev i)) S → HalfEdge V G (fun i => τ (ev i)) S ⊕ Fin S.length) :
    Prop :=
  ∀ g, P (f.insertion ev g) = (Q g).map (f.insertion ev) f.position

variable {f ev} {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  {Q : HalfEdge V G (fun i => τ (ev i)) S → HalfEdge V G (fun i => τ (ev i)) S ⊕ Fin S.length}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions with a factor correspond. -/
theorem IsSubgraph.hasFactor_insertion (h : IsSubgraph f ev P Q)
    (g : HalfEdge V G (fun i => τ (ev i)) S) :
    HalfEdge.hasFactor P (f.insertion ev g) = HalfEdge.hasFactor Q g := by
  simp only [HalfEdge.hasFactor, h g, f.field_insertion]
  rcases Q g with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of a factor of the part. -/
theorem IsSubgraph.slotBlock_placeMap (h : IsSubgraph f ev P Q)
    (s : GraphSlot V G (fun i => τ (ev i)) S) :
    slotBlock P (placeMap f ev s) = (slotBlock Q s).map (placeMap f ev) := by
  rcases s with s | g
  · rfl
  · simp only [placeMap, Sum.map_inr, slotBlock, h g]
    rcases Q g with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A factor keeps its degree. -/
theorem IsSubgraph.slotDegree_placeMap (h : IsSubgraph f ev P Q)
    (s : GraphSlot V G (fun i => τ (ev i)) S) :
    slotDegree P (placeMap f ev s) = slotDegree Q s := by
  rcases s with (v | b) | g
  · rfl
  · simp only [placeMap, Sum.map_inl, Sum.map_inr, slotDegree, f.get_vertex, f.get_position]
  · simp only [placeMap, Sum.map_inr, slotDegree, h g]
    rcases Q g with u | u
    · rfl
    · simp only [Sum.map_inr, insertionDegree, f.get_position]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A factor keeps its variable. -/
theorem IsSubgraph.slotPosition_placeMap (h : IsSubgraph f ev P Q)
    (s : GraphSlot V G (fun i => τ (ev i)) S) :
    slotPosition P (placeMap f ev s) = (slotPosition Q s).map f.position := by
  rcases s with (v | b) | g
  · rfl
  · simp only [placeMap, Sum.map_inl, Sum.map_inr, slotPosition, f.get_vertex, Option.map_some]
  · simp only [placeMap, Sum.map_inr, slotPosition, h g]
    rcases Q g with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data at a factor of the part, for variables at the positions that `φ` gives. -/
theorem IsSubgraph.slotData_placeMap_of_position (h : IsSubgraph f ev P Q) {φ : ℕ → ℕ}
    (hφ : ∀ i, (f.position i).1 = φ i.1) (s : GraphSlot V G (fun i => τ (ev i)) S) :
    slotData P (placeMap f ev s) =
      ((slotData Q s).1, (slotData Q s).2.map fun p => (p.1, φ p.2)) := by
  refine Prod.ext (congrArg Nat.cast (h.slotDegree_placeMap s)) ?_
  simp only [slotData, h.slotPosition_placeMap, Option.map_map]
  refine congrArg (Option.map · (slotPosition Q s)) (funext fun i => Prod.ext ?_ (hφ i))
  simp only [comp_apply, parameterDegree, f.get_position]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data at a factor of the part, for variables standing together from `c` on. -/
theorem IsSubgraph.slotData_placeMap (h : IsSubgraph f ev P Q) {c : ℕ}
    (hc : ∀ i, (f.position i).1 = c + i.1) (s : GraphSlot V G (fun i => τ (ev i)) S) :
    slotData P (placeMap f ev s) =
      ((slotData Q s).1, (slotData Q s).2.map fun p => (p.1, c + p.2)) :=
  h.slotData_placeMap_of_position hc s

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The factors of the part** are those of its graph, pulled back. -/
theorem IsSubgraph.slotHom_placeMap (h : IsSubgraph f ev P Q)
    (hQ : IsGraph V G (fun i => τ (ev i)) S Q) (x : Fin K → M)
    (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G (fun i => τ (ev i)) S) :
    slotHom P x y (placeMap f ev s) =
      (slotHom Q (x ∘ ev) (y ∘ f.vertex) s).comp (f.restrict ev) := by
  rcases s with (v | b) | g
  · rfl
  · show slotHom P x y (Sum.inl (Sum.inr (f.vertex b))) = _
    rw [slotHom_boundary, slotHom_boundary]
    refine (congrArg (fun c => (boundaryForm c _).comp _) (f.get_vertex b)).trans ?_
    rw [boundaryForm_congr (f.get_position _)]
    rfl
  · show slotHom P x y (Sum.inr (f.insertion ev g)) = _
    rcases hu : Q g with u | u
    · show (⟨insertionDegree (P (f.insertion ev g)),
          insertionFormAt x y (f.insertion ev g) (P (f.insertion ev g))⟩ : HomForm _) =
        HomForm.comp ⟨insertionDegree (Q g), insertionFormAt (x ∘ ev) _ g (Q g)⟩ _
      rw [h g, hu, Sum.map_inl]
      show HalfEdge.edgeForm x y (f.insertion ev g) (f.insertion ev u) =
        (HalfEdge.edgeForm (x ∘ ev) (y ∘ f.vertex) g u).comp _
      unfold HalfEdge.edgeForm
      rw [f.point_insertion, f.point_insertion, f.pointDeriv_insertion, f.pointDeriv_insertion]
      rfl
    · have hb := block_eq_none_of_isGraph hQ g u hu
      have hu' : P (f.insertion ev g) = Sum.inr (f.position u) := by rw [h g, hu]; rfl
      rw [slotHom_leaf hu' (by rw [f.get_position]; exact hb), slotHom_leaf hu hb,
        residualForm_congr (f.get_position u), f.point_insertion, f.pointDeriv_insertion]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The places with a factor correspond. -/
theorem IsSubgraph.placeMap_mem_graphSlots (h : IsSubgraph f ev P Q)
    (s : GraphSlot V G (fun i => τ (ev i)) S) :
    placeMap f ev s ∈ graphSlots V G τ l P ↔ s ∈ graphSlots V G (fun i => τ (ev i)) S Q := by
  rcases s with (v | b) | g
  · simp [graphSlots, placeMap]
  · simp [graphSlots, placeMap]
  · simp [graphSlots, placeMap, mem_insertionList, h.hasFactor_insertion]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The action of the vertices of the part. -/
theorem flatMap_unitBlock_map :
    ((actionUnits G a S).map (Sum.map ev f.vertex)).flatMap (unitBlock (τ := τ)) =
      (actionSlots V G (fun i => τ (ev i)) S).map (placeMap f ev) := by
  simp only [actionUnits, actionSlots, List.map_append, List.flatMap_append, List.flatMap_map,
    List.map_flatMap]
  congr 1
  · refine List.flatMap_congr fun v _ => ?_
    simp only [Sum.map_inl, unitBlock, bulkInsertions, List.map_cons, List.map_map]
    rfl
  · refine List.flatMap_congr fun b _ => ?_
    simp only [Sum.map_inr, unitBlock, boundaryInsertions, List.map_cons, List.map_map]
    rw [show List.finRange (blockAt G l (f.vertex b)).2.length =
      (List.finRange (blockAt G S b).2.length).map (Fin.cast (f.length_blockAt_vertex b).symm) by
        apply List.ext_getElem <;> simp [f.length_blockAt_vertex], List.map_map]
    rfl

end QuantisationTheory.BVBFV.Union
