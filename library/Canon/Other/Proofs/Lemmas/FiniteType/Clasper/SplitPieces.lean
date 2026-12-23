import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLink
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Squeeze
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.YGraphClasper

/-!
# Cutting the edges between nodes

A pair of embeddings of space in itself cuts the middle of an edge into two short edges, each with
a new end. Cutting in this way every edge between two nodes of a graph clasper leaves one star
with a single node for each node of the clasper.

## Main definitions

* `Canon.Clasper.IsEdgeCut`: a pair of maps that cuts an edge;
* `Canon.GraphClasper.splitPiece`: the star left at a node.

## Main results

* `Canon.GraphClasper.disjoint_endSet`: pieces at different ends of edges are disjoint;
* `Canon.GraphClasper.disjoint_splitPiece`: the stars at two nodes are disjoint.
-/

noncomputable section

open Set Topology Module Function
open scoped Manifold ContDiff

namespace Canon

namespace Clasper

open UnknotTube (V)

/-- Where the chart of the new end at the side `b` of a cut lies in the chart of the short edge. -/
def leafPlace (b : Bool) (p : V) : V := edgeTurn (!b) (joinMap false p)

/-- The short edge and the box of the new end at the side `b` of a cut, before they are moved. -/
def cutDomain (b : Bool) (S : Set V) : Set V := edgeRegion ∪ leafPlace b '' S

/-- Two embeddings of space cut an edge: each fixes the joint at its own side and moves its short
edge and new end into the edge, off the other joint, and the two cut pieces with leaves at their
new ends are disjoint. -/
structure IsEdgeCut (K : Bool → V → V) : Prop where
  isPositiveEmbeddingOn : ∀ b, IsPositiveEmbeddingOn (standardOrientation 3) univ (K b)
  fix_joint : ∀ b, EqOn (K b) id (edgeTurn b '' joint)
  mapsTo : ∀ b, MapsTo (K b) (cutDomain b slab) edgeRegion
  avoid : ∀ b, Disjoint (K b '' cutDomain b slab) (edgeTurn (!b) '' joint)
  disjoint : Disjoint (K false '' cutDomain false Constituent.leaf.region)
    (K true '' cutDomain true Constituent.leaf.region)

theorem IsEdgeCut.injective {K : Bool → V → V} (hK : IsEdgeCut K) (b : Bool) :
    Injective (K b) :=
  injOn_univ.1 (hK.isPositiveEmbeddingOn b).injOn

theorem IsEdgeCut.disjoint_not {K : Bool → V → V} (hK : IsEdgeCut K) (b : Bool) :
    Disjoint (K b '' cutDomain b Constituent.leaf.region)
      (K (!b) '' cutDomain (!b) Constituent.leaf.region) := by
  cases b
  exacts [hK.disjoint, hK.disjoint.symm]

theorem cutDomain_mono {b : Bool} {S T : Set V} (h : S ⊆ T) : cutDomain b S ⊆ cutDomain b T :=
  union_subset_union_right _ (image_mono h)

theorem joinMap_mem_joint (s : Bool) {p : V} (hp : p ∈ joint) : joinMap s p ∈ joint := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := hp
  refine ⟨?_, ?_, ?_⟩ <;> cases s <;> simp [joinMap] <;> constructor <;> linarith

/-- The place of a new end as an affine map. -/
theorem isPositiveEmbeddingOn_leafPlace (b : Bool) {U : Set V} (hU : IsOpen U) :
    IsPositiveEmbeddingOn (standardOrientation 3) U (leafPlace b) := by
  let A : V →ₗ[ℝ] V :=
    { toFun := fun p => cond b !₂[p 0, -p 1, -p 2] !₂[-p 0, -p 2, -p 1]
      map_add' := fun p q => by cases b <;> ext i <;> fin_cases i <;> simp [add_comm]
      map_smul' := fun c p => by cases b <;> ext i <;> fin_cases i <;> simp }
  have heq : leafPlace b = fun p => cond b !₂[(-10 : ℝ), 0, 0] !₂[(10 : ℝ), 0, 0] +
      LinearMap.toContinuousLinearMap A p := by
    funext p
    cases b <;> ext i <;> fin_cases i <;> simp [A, leafPlace, edgeTurn, joinMap] <;> ring
  have hdet : 0 < LinearMap.det A := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    cases b <;> simp [A, LinearMap.toMatrix_apply]
  refine isPositiveEmbeddingOn_of_det_pos hU ?_ ?_ fun p _ =>
    ⟨LinearMap.toContinuousLinearMap A, ?_, hdet⟩
  · rw [heq]
    exact (contDiff_const.add (LinearMap.toContinuousLinearMap A).contDiff).contDiffOn
  · refine fun p _ q _ h => ?_
    rw [← joinMap_joinMap false p, edgeTurn_injective _ h, joinMap_joinMap]
  · rw [heq]
    exact ((LinearMap.toContinuousLinearMap A).hasFDerivAt).const_add _

/-- The box of a new end meets the short edge in the joint alone. -/
theorem mem_joint_of_leafPlace {b : Bool} {p : V} (hp : p ∈ slab)
    (h : leafPlace b p ∈ edgeRegion) : p ∈ joint := by
  obtain ⟨⟨-, h0'⟩, h1, h2⟩ := hp
  obtain ⟨⟨e0, e0'⟩, -, -⟩ := ClasperModels.mem_edgeRegion.1 h
  refine ⟨⟨?_, h0'⟩, h1, h2⟩
  cases b <;> simp [leafPlace, edgeTurn, joinMap] at e0 e0' <;> linarith

/-- The box of a new end misses the joint at the side of the node. -/
theorem leafPlace_notMem_joint {b : Bool} {p : V} (hp : p ∈ slab) :
    leafPlace b p ∉ edgeTurn b '' joint := by
  rintro ⟨m, ⟨⟨h4, -⟩, -, -⟩, e⟩
  obtain ⟨⟨-, h6⟩, -, -⟩ := hp
  have e0 := congrArg (fun r : V => r 0) e
  cases b <;> simp [leafPlace, edgeTurn, joinMap] at e0 <;> linarith

end Clasper

open Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace GraphClasper

variable (G : GraphClasper o) (K : Bool → V → V) (i : Fin G.numEdges × Bool)

/-- The other end of the edge of the end `i`. -/
def farEnd : Fin G.numEdges × Bool := (i.1, !i.2)

/-- The edge of the end `i` is to be cut: its other end is at a node. -/
def IsCutEnd : Prop := G.kind (G.attach (G.farEnd i)).1 = .node

open Classical in
/-- The edge that leaves the end `i` after the cut. -/
def pieceEdge : V → M :=
  if G.IsCutEnd i then G.edgeChart i.1 ∘ K i.2 else G.edgeChart i.1

open Classical in
/-- The chart of the outer end opposite the end `i` after the cut. -/
def pieceLeaf : V → M :=
  if G.IsCutEnd i then G.edgeChart i.1 ∘ K i.2 ∘ leafPlace i.2
  else G.constituentChart (G.attach (G.farEnd i)).1

/-- The kind `κ` may be given to the outer end opposite the end `i`. -/
def IsEndKind (κ : Constituent) : Prop :=
  κ ≠ .node ∧ (¬ G.IsCutEnd i → κ = G.kind (G.attach (G.farEnd i)).1)

/-- The short edge and the outer end that leave the end `i` after the cut. -/
def endSet (κ : Constituent) : Set M :=
  G.pieceEdge K i '' edgeRegion ∪ G.pieceLeaf K i '' κ.region

variable {G K i} {κ κ' : Constituent}

theorem endEquiv_attach : G.endEquiv (G.attach i) = i := G.endEquiv.apply_symm_apply i

theorem attach_endEquiv {x : Σ v, Fin (G.kind v).numEnds} : G.attach (G.endEquiv x) = x :=
  G.endEquiv.symm_apply_apply x

/-- A constituent with one end has no other. -/
theorem eq_of_numEnds_one {u : Fin G.numConstituents} (hu : G.kind u ≠ .node)
    (a b : Fin (G.kind u).numEnds) : a = b := by
  have := ClasperModels.numEnds_eq_one hu
  exact Fin.ext (by omega)

theorem edgeChart_injective (e : Fin G.numEdges) : Injective (G.edgeChart e) :=
  injOn_univ.1 (G.edgeChart_isPositiveEmbeddingOn e).injOn

/-- The joints of an edge, seen in its chart. -/
theorem exists_joint_of_mem {u : Fin G.numConstituents} {e : Fin G.numEdges} {x : V}
    (h : G.edgeChart e x ∈ G.constituentChart u '' (G.kind u).region) (hx : x ∈ edgeRegion) :
    ∃ j b, G.endEquiv ⟨u, j⟩ = (e, b) ∧ x ∈ edgeTurn b '' joint ∧
      G.edgeChart e x ∈ G.constituentChart u '' ((G.kind u).turn j '' joint) := by
  obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 (G.inter_subset u e ⟨h, mem_image_of_mem _ hx⟩)
  obtain ⟨_, ⟨p, hp, rfl⟩, hpx⟩ := hm
  refine ⟨j, (G.endEquiv ⟨u, j⟩).2, Prod.ext hj rfl, ?_,
    hpx ▸ mem_image_of_mem _ (mem_image_of_mem _ hp)⟩
  obtain ⟨s, hs⟩ := G.joined ⟨u, j⟩
  rw [hs p hp, hj] at hpx
  exact ⟨joinMap s p, joinMap_mem_joint s hp, edgeChart_injective e hpx⟩

variable (hK : IsEdgeCut K)
include hK

/-- A cut piece meets a constituent only at the joint of its own end. -/
theorem mem_constituent_of_cut {u : Fin G.numConstituents} {r : V}
    (hr : r ∈ cutDomain i.2 slab)
    (h : G.edgeChart i.1 (K i.2 r) ∈ G.constituentChart u '' (G.kind u).region) :
    ∃ j, G.endEquiv ⟨u, j⟩ = i ∧ r ∈ edgeTurn i.2 '' joint ∧
      G.edgeChart i.1 (K i.2 r) ∈ G.constituentChart u '' ((G.kind u).turn j '' joint) := by
  obtain ⟨j, b, hj, hb, hmem⟩ := exists_joint_of_mem h (hK.mapsTo _ hr)
  have hbi : b = i.2 := by
    by_contra hne
    rw [show b = !i.2 by cases b <;> cases h' : i.2 <;> simp_all] at hb
    exact disjoint_left.1 (hK.avoid _) (mem_image_of_mem _ hr) hb
  subst hbi
  refine ⟨j, hj, ?_, hmem⟩
  obtain ⟨m, hm, e⟩ := hb
  refine ⟨m, hm, hK.injective i.2 ?_⟩
  rw [hK.fix_joint _ (mem_image_of_mem _ hm), id, e]

/-- A cut piece lies in the old edge. -/
theorem endSet_subset_of_cut (hc : G.IsCutEnd i) (hκ : κ ≠ .node) :
    G.endSet K i κ ⊆ (fun r => G.edgeChart i.1 (K i.2 r)) '' cutDomain i.2 κ.region ∧
      (fun r => G.edgeChart i.1 (K i.2 r)) '' cutDomain i.2 κ.region ⊆
        G.edgeChart i.1 '' edgeRegion := by
  refine ⟨?_, ?_⟩
  · rintro x (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, .inl hr, by simp [pieceEdge, hc]⟩
    · exact ⟨leafPlace i.2 r, .inr (mem_image_of_mem _ hr), by simp [pieceLeaf, hc]⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact mem_image_of_mem _
      (hK.mapsTo _ (cutDomain_mono (ClasperModels.region_subset_slab hκ) hr))

/-- What leaves an end misses every node but its own. -/
theorem disjoint_node_endSet {u : Fin G.numConstituents} (hu : G.kind u = .node)
    (hne : u ≠ (G.attach i).1) (hκ : G.IsEndKind i κ) :
    Disjoint (G.constituentChart u '' (G.kind u).region) (G.endSet K i κ) := by
  refine disjoint_left.2 fun x hxu hx => ?_
  by_cases hc : G.IsCutEnd i
  · obtain ⟨r, hr, rfl⟩ := (endSet_subset_of_cut hK hc hκ.1).1 hx
    obtain ⟨j, hj, -, -⟩ :=
      mem_constituent_of_cut hK (cutDomain_mono (ClasperModels.region_subset_slab hκ.1) hr) hxu
    exact hne (by rw [← hj, attach_endEquiv])
  · rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · simp only [pieceEdge, hc, if_false] at hxu
      obtain ⟨j, b, hj, -, -⟩ := exists_joint_of_mem hxu hr
      rcases eq_or_ne b i.2 with rfl | hb
      · exact hne (by rw [show i = G.endEquiv ⟨u, j⟩ from hj.symm, attach_endEquiv])
      · refine hc ?_
        rw [IsCutEnd, show G.farEnd i = G.endEquiv ⟨u, j⟩ from
          (by rw [hj]; exact Prod.ext rfl (by cases b <;> cases h : i.2 <;> simp_all [farEnd])),
          attach_endEquiv]
        exact hu
    · simp only [pieceLeaf, hc, if_false] at hxu
      rw [hκ.2 hc] at hr
      exact disjoint_left.1 (G.constituents_disjoint (i := u) fun e => hc (by
        rw [IsCutEnd, ← e]; exact hu)) hxu (mem_image_of_mem _ hr)

/-- The pieces that leave two different ends at nodes are disjoint; if the two ends are those of
one edge, both new ends must be leaves. -/
theorem disjoint_endSet {i' : Fin G.numEdges × Bool} (hne : i ≠ i')
    (hn : G.kind (G.attach i).1 = .node) (hn' : G.kind (G.attach i').1 = .node)
    (hκ : G.IsEndKind i κ) (hκ' : G.IsEndKind i' κ')
    (hloop : i.1 = i'.1 → κ = .leaf ∧ κ' = .leaf) :
    Disjoint (G.endSet K i κ) (G.endSet K i' κ') := by
  have hS := ClasperModels.region_subset_slab hκ.1
  have hS' := ClasperModels.region_subset_slab hκ'.1
  rcases eq_or_ne i.1 i'.1 with he | he
  · -- the two halves of one edge
    obtain ⟨e, b⟩ := i
    obtain ⟨e', b'⟩ := i'
    obtain rfl : e = e' := he
    obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
    obtain ⟨rfl, rfl⟩ := hloop rfl
    have hc : G.IsCutEnd (e, b) := hn'
    have hc' : G.IsCutEnd (e, !b) := by
      show G.kind (G.attach (e, !!b)).1 = .node
      rw [Bool.not_not]
      exact hn
    refine Disjoint.mono (endSet_subset_of_cut hK hc hκ.1).1
      (endSet_subset_of_cut hK hc' hκ'.1).1 ?_
    rw [← image_image (G.edgeChart e) (K b), ← image_image (G.edgeChart e) (K !b)]
    exact (disjoint_image_iff (edgeChart_injective e)).2 (hK.disjoint_not b)
  refine disjoint_left.2 fun x hx hx' => ?_
  -- an edge and an end that keep their charts
  have key : ∀ {a a' : Fin G.numEdges × Bool} {μ : Constituent} {r : V}, a.1 ≠ a'.1 →
      ¬ G.IsCutEnd a' → G.IsEndKind a' μ → r ∈ edgeRegion →
      G.edgeChart a.1 r ∈
        G.constituentChart (G.attach (G.farEnd a')).1 '' μ.region → False := by
    intro a a' μ r ha hc' hμ hr h
    rw [hμ.2 hc'] at h
    obtain ⟨j, c, hj, -, -⟩ := exists_joint_of_mem h hr
    obtain rfl := eq_of_numEnds_one (hμ.2 hc' ▸ hμ.1) j (G.attach (G.farEnd a')).2
    rw [Sigma.eta, endEquiv_attach] at hj
    exact ha (congrArg Prod.fst hj).symm
  -- a moved piece and a constituent
  have key' : ∀ {a a' : Fin G.numEdges × Bool} {μ : Constituent} {r : V},
      G.kind (G.attach a).1 = .node → ¬ G.IsCutEnd a' → G.IsEndKind a' μ →
      r ∈ cutDomain a.2 slab → G.edgeChart a.1 (K a.2 r) ∈
        G.constituentChart (G.attach (G.farEnd a')).1 '' μ.region → False := by
    intro a a' μ r ha hc' hμ hr h
    rw [hμ.2 hc'] at h
    obtain ⟨j, hj, -, -⟩ := mem_constituent_of_cut hK hr h
    rw [← hj, attach_endEquiv] at ha
    exact hc' ha
  by_cases hc : G.IsCutEnd i <;> by_cases hc' : G.IsCutEnd i'
  · obtain ⟨h1, h2⟩ := endSet_subset_of_cut hK hc hκ.1
    obtain ⟨h1', h2'⟩ := endSet_subset_of_cut hK hc' hκ'.1
    exact disjoint_left.1 (G.edges_disjoint he) (h2 (h1 hx)) (h2' (h1' hx'))
  · obtain ⟨h1, h2⟩ := endSet_subset_of_cut hK hc hκ.1
    obtain ⟨r, hr, rfl⟩ := h1 hx
    simp only [endSet, pieceEdge, pieceLeaf, hc', if_false] at hx'
    rcases hx' with hx' | hx'
    · exact disjoint_left.1 (G.edges_disjoint he) (h2 ⟨r, hr, rfl⟩) hx'
    · exact key' hn hc' hκ' (cutDomain_mono hS hr) hx'
  · obtain ⟨h1', h2'⟩ := endSet_subset_of_cut hK hc' hκ'.1
    obtain ⟨r, hr, rfl⟩ := h1' hx'
    simp only [endSet, pieceEdge, pieceLeaf, hc, if_false] at hx
    rcases hx with hx | hx
    · exact disjoint_left.1 (G.edges_disjoint he) hx (h2' ⟨r, hr, rfl⟩)
    · exact key' hn' hc hκ (cutDomain_mono hS' hr) hx
  · simp only [endSet, pieceEdge, pieceLeaf, hc, hc', if_false] at hx hx'
    rcases hx with ⟨r, hr, rfl⟩ | hx <;> rcases hx' with hx' | hx'
    · exact disjoint_left.1 (G.edges_disjoint he) (mem_image_of_mem _ hr) hx'
    · exact key he hc' hκ' hr hx'
    · obtain ⟨r, hr, rfl⟩ := hx'
      exact key he.symm hc hκ hr hx
    · rw [hκ.2 hc] at hx
      rw [hκ'.2 hc'] at hx'
      refine disjoint_left.1 (G.constituents_disjoint fun e => he ?_) hx hx'
      have hk : G.kind (G.attach (G.farEnd i)).1 ≠ .node := hκ.2 hc ▸ hκ.1
      have : G.attach (G.farEnd i) = G.attach (G.farEnd i') := by
        generalize G.attach (G.farEnd i) = p at e hk ⊢
        generalize G.attach (G.farEnd i') = q at e ⊢
        obtain ⟨u, a⟩ := p
        obtain ⟨u', a'⟩ := q
        obtain rfl : u = u' := e
        rw [eq_of_numEnds_one hk a a']
      have h2 := congrArg Prod.fst (G.endEquiv.symm.injective this)
      exact h2

end GraphClasper

/-- The ends of a star whose edges run from the node at their ends `b`. -/
def Clasper.pieceEnds (k : Fin 3 → Constituent) (hk : ∀ j, k j ≠ .node) (b : Fin 3 → Bool) :
    (Σ v, Fin (ClasperModels.starKind k v).numEnds) ≃ Fin 3 × Bool :=
  (ClasperModels.starEnds k hk).trans
    (Equiv.prodCongrRight fun j => cond (b j) (Bool.involutive_not.toPerm _) (Equiv.refl Bool))

theorem Clasper.pieceEnds_node (k : Fin 3 → Constituent) (hk : ∀ j, k j ≠ .node) (b : Fin 3 → Bool)
    (j : Fin 3) : pieceEnds k hk b ⟨0, j⟩ = (j, b j) := by
  show ((j : Fin 3), (cond (b j) (Bool.involutive_not.toPerm _) (Equiv.refl Bool) : Bool ≃ Bool)
      false) = _
  cases b j <;> rfl

theorem Clasper.pieceEnds_leaf (k : Fin 3 → Constituent) (hk : ∀ j, k j ≠ .node) (b : Fin 3 → Bool)
    (j : Fin 3) (a : Fin (ClasperModels.starKind k j.succ).numEnds) :
    pieceEnds k hk b ⟨j.succ, a⟩ = (j, !b j) := by
  show ((j : Fin 3), (cond (b j) (Bool.involutive_not.toPerm _) (Equiv.refl Bool) : Bool ≃ Bool)
      true) = _
  cases b j <;> rfl

namespace GraphClasper

variable {G : GraphClasper o} {K : Bool → V → V} {v : Fin G.numConstituents}

/-- The end of an edge at the `j`th end of a node. -/
def nodeEnd (hv : G.kind v = .node) (j : Fin 3) : Fin G.numEdges × Bool :=
  G.endEquiv ⟨v, Fin.cast (by rw [hv]; rfl) j⟩

/-- The kinds `k` may be given to the three outer ends of the piece at a node: the two new ends of
a cut loop are leaves. -/
def IsPieceKind (hv : G.kind v = .node) (k : Fin 3 → Constituent) : Prop :=
  ∀ j, G.IsEndKind (G.nodeEnd hv j) (k j) ∧
    ∀ j', j ≠ j' → (G.nodeEnd hv j).1 = (G.nodeEnd hv j').1 → k j = .leaf

theorem nodeEnd_injective (hv : G.kind v = .node) : Injective (G.nodeEnd hv) := fun a b h => by
  have := eq_of_heq (Sigma.mk.inj_iff.1 (G.endEquiv.injective h)).2
  exact Fin.cast_injective _ this

theorem attach_nodeEnd (hv : G.kind v = .node) (j : Fin 3) :
    G.attach (G.nodeEnd hv j) = ⟨v, Fin.cast (by rw [hv]; rfl) j⟩ := attach_endEquiv

theorem kind_attach_nodeEnd (hv : G.kind v = .node) (j : Fin 3) :
    G.kind (G.attach (G.nodeEnd hv j)).1 = .node := by rw [attach_nodeEnd]; exact hv

theorem turn_node (j : Fin 3) (a : Fin (G.kind v).numEnds)
    (ha : (a : ℕ) = j) : (G.kind v).turn a = nodeTurn j := by
  rw [Constituent.turn_eq]
  congr 1
  exact Fin.ext ha

theorem endSet_self (hK : IsEdgeCut K) {i : Fin G.numEdges × Bool} {κ : Constituent}
    (hκ : G.IsEndKind i κ) {p : V} (hp : p ∈ κ.region)
    (he : G.pieceLeaf K i p ∈ G.pieceEdge K i '' edgeRegion) : p ∈ joint := by
  obtain ⟨r, hr, e⟩ := he
  have hs := ClasperModels.region_subset_slab hκ.1 hp
  by_cases hc : G.IsCutEnd i
  · simp only [pieceEdge, pieceLeaf, hc, if_true, comp_apply] at e
    exact mem_joint_of_leafPlace hs (hK.injective _ (edgeChart_injective _ e) ▸ hr)
  · simp only [pieceEdge, pieceLeaf, hc, if_false] at e
    rw [hκ.2 hc] at hp
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 (G.inter_subset _ i.1
      ⟨mem_image_of_mem (G.constituentChart _) hp, r, hr, e⟩)
    obtain ⟨_, ⟨m, hm, rfl⟩, hmp⟩ := hm
    have hk : G.kind (G.attach (G.farEnd i)).1 ≠ .node := hκ.2 hc ▸ hκ.1
    rw [ClasperModels.turn_eq_self hk] at hmp
    have hmd : m ∈ (G.kind (G.attach (G.farEnd i)).1).domain := by
      cases hkind : G.kind (G.attach (G.farEnd i)).1
      · exact absurd hkind hk
      · exact .inl (by linarith [hm.1.1] : m 0 ≠ 0)
      · trivial
    rwa [← (G.constituentChart_isPositiveEmbeddingOn _).injOn hmd
      (Constituent.region_subset_domain _ hp) hmp]

/-- The star left at a node when the edges to other nodes are cut, with outer ends of kinds `k`. -/
def splitPiece (hK : IsEdgeCut K) (hv : G.kind v = .node) (k : Fin 3 → Constituent)
    (hk : G.IsPieceKind hv k) : GraphClasper o where
  numConstituents := 4
  numEdges := 3
  kind := ClasperModels.starKind k
  endEquiv := pieceEnds k (fun j => (hk j).1.1) fun j => (G.nodeEnd hv j).2
  constituentChart := Fin.cons (G.constituentChart v) fun j => G.pieceLeaf K (G.nodeEnd hv j)
  edgeChart j := G.pieceEdge K (G.nodeEnd hv j)
  constituentChart_isPositiveEmbeddingOn u := by
    cases u using Fin.cases with
    | zero =>
      show IsPositiveEmbeddingOn o Constituent.node.domain (G.constituentChart v)
      exact hv ▸ G.constituentChart_isPositiveEmbeddingOn v
    | succ j =>
      show IsPositiveEmbeddingOn o (k j).domain (G.pieceLeaf K (G.nodeEnd hv j))
      by_cases hc : G.IsCutEnd (G.nodeEnd hv j)
      · simp only [pieceLeaf, hc, if_true]
        have hU := Constituent.isOpen_chartDomain (k j)
        exact ((isPositiveEmbeddingOn_leafPlace _ hU).comp_on hU isOpen_univ
          (fun _ _ => trivial) (hK.isPositiveEmbeddingOn _)).comp_on hU isOpen_univ
          (fun _ _ => trivial) (G.edgeChart_isPositiveEmbeddingOn _)
      · simp only [pieceLeaf, hc, if_false]
        rw [(hk j).1.2 hc]
        exact G.constituentChart_isPositiveEmbeddingOn _
  edgeChart_isPositiveEmbeddingOn j := by
    by_cases hc : G.IsCutEnd (G.nodeEnd hv j)
    · simp only [pieceEdge, hc, if_true]
      exact (hK.isPositiveEmbeddingOn _).comp_on isOpen_univ isOpen_univ
        (fun _ _ => trivial) (G.edgeChart_isPositiveEmbeddingOn _)
    · simp only [pieceEdge, hc, if_false]
      exact G.edgeChart_isPositiveEmbeddingOn _
  constituents_disjoint a b hab := by
    have node_leaf : ∀ j, Disjoint (G.constituentChart v '' Constituent.node.region)
        (G.pieceLeaf K (G.nodeEnd hv j) '' (k j).region) := fun j => by
      have hκ := (hk j).1
      rw [← hv]
      by_cases hc : G.IsCutEnd (G.nodeEnd hv j)
      · refine disjoint_left.2 ?_
        rintro _ hx ⟨p, hp, rfl⟩
        have hs := ClasperModels.region_subset_slab hκ.1 hp
        simp only [pieceLeaf, hc, if_true, comp_apply] at hx
        obtain ⟨a, -, hr, -⟩ :=
          mem_constituent_of_cut hK (.inr (mem_image_of_mem _ hs)) hx
        exact leafPlace_notMem_joint hs hr
      · simp only [pieceLeaf, hc, if_false]
        rw [hκ.2 hc]
        exact G.constituents_disjoint fun e => hc (by rw [IsCutEnd, ← e]; exact hv)
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ j => exact node_leaf j
    | succ i =>
      cases b using Fin.cases with
      | zero => exact (node_leaf i).symm
      | succ j =>
        have hij : i ≠ j := fun e => hab (congrArg Fin.succ e)
        exact (disjoint_endSet hK ((nodeEnd_injective hv).ne hij) (kind_attach_nodeEnd hv i)
          (kind_attach_nodeEnd hv j) (hk i).1 (hk j).1
          fun e => ⟨(hk i).2 j hij e, (hk j).2 i hij.symm e.symm⟩).mono
            subset_union_right subset_union_right
  edges_disjoint i j hij :=
    (disjoint_endSet hK ((nodeEnd_injective hv).ne hij) (kind_attach_nodeEnd hv i)
      (kind_attach_nodeEnd hv j) (hk i).1 (hk j).1
      fun e => ⟨(hk i).2 j hij e, (hk j).2 i (Ne.symm hij) e.symm⟩).mono
        subset_union_left subset_union_left
  joined := by
    rintro ⟨u, a⟩
    cases u using Fin.cases with
    | zero =>
      obtain ⟨s, hs⟩ := G.joined ⟨v, Fin.cast (by rw [hv]; rfl) (a : Fin 3)⟩
      refine ⟨s, fun p hp => ?_⟩
      have hq : edgeTurn (G.nodeEnd hv a).2 (joinMap s p) ∈
          edgeTurn (G.nodeEnd hv a).2 '' joint := mem_image_of_mem _ (joinMap_mem_joint s hp)
      rw [pieceEnds_node k (fun j => (hk j).1.1) _ (a : Fin 3)]
      show G.constituentChart v ((Constituent.node).turn a p) = _
      have h := hs p hp
      rw [turn_node (a : Fin 3) _ rfl] at h
      refine h.trans ?_
      show G.edgeChart (G.nodeEnd hv a).1 _ = G.pieceEdge K (G.nodeEnd hv a) _
      by_cases hc : G.IsCutEnd (G.nodeEnd hv a)
      · simp only [pieceEdge, hc, if_true, comp_apply]
        rw [hK.fix_joint _ hq]
        rfl
      · simp only [pieceEdge, hc, if_false]
        rfl
    | succ j =>
      have hkn : k j ≠ .node := (hk j).1.1
      have ht : ∀ p, Constituent.turn (ClasperModels.starKind k j.succ) a p = p :=
        ClasperModels.turn_eq_self hkn a
      by_cases hc : G.IsCutEnd (G.nodeEnd hv j)
      · refine ⟨false, fun p _ => ?_⟩
        rw [pieceEnds_leaf]
        show G.pieceLeaf K (G.nodeEnd hv j)
          (Constituent.turn (ClasperModels.starKind k j.succ) a p) = _
        rw [ht]
        simp only [pieceEdge, pieceLeaf, hc, if_true, comp_apply]
        rfl
      · obtain ⟨s, hs⟩ := G.joined (G.attach (G.farEnd (G.nodeEnd hv j)))
        refine ⟨s, fun p hp => ?_⟩
        rw [pieceEnds_leaf]
        show G.pieceLeaf K (G.nodeEnd hv j)
          (Constituent.turn (ClasperModels.starKind k j.succ) a p) = _
        rw [ht]
        have h := hs p hp
        rw [endEquiv_attach, ClasperModels.turn_eq_self ((hk j).1.2 hc ▸ hkn)] at h
        simp only [pieceEdge, pieceLeaf, hc, if_false]
        exact h
  inter_subset u j := by
    rintro x ⟨hu, hx⟩
    cases u using Fin.cases with
    | zero =>
      change x ∈ G.constituentChart v '' Constituent.node.region at hu
      rw [← hv] at hu
      suffices x ∈ G.constituentChart v '' (nodeTurn j '' joint) by
        refine mem_iUnion₂.2 ⟨j, ?_, this⟩
        rw [pieceEnds_node k (fun j => (hk j).1.1)]
      obtain ⟨r, hr, rfl⟩ := hx
      obtain ⟨a, ha, hm⟩ : ∃ a, G.endEquiv ⟨v, a⟩ = G.nodeEnd hv j ∧
          G.pieceEdge K (G.nodeEnd hv j) r ∈
            G.constituentChart v '' ((G.kind v).turn a '' joint) := by
        by_cases hc : G.IsCutEnd (G.nodeEnd hv j)
        · simp only [pieceEdge, hc, if_true, comp_apply] at hu ⊢
          obtain ⟨a, ha, -, hm⟩ := mem_constituent_of_cut hK (.inl hr) hu
          exact ⟨a, ha, hm⟩
        · simp only [pieceEdge, hc, if_false] at hu ⊢
          obtain ⟨a, b, ha, -, hm⟩ := exists_joint_of_mem hu hr
          refine ⟨a, ?_, hm⟩
          rcases eq_or_ne b (G.nodeEnd hv j).2 with rfl | hb
          · exact ha
          · refine absurd ?_ hc
            rw [IsCutEnd, show G.farEnd (G.nodeEnd hv j) = G.endEquiv ⟨v, a⟩ from ha ▸
              Prod.ext rfl (by cases b <;> cases h : (G.nodeEnd hv j).2 <;> simp_all [farEnd]),
              attach_endEquiv]
            exact hv
      obtain rfl : a = Fin.cast (by rw [hv]; rfl) j :=
        eq_of_heq (Sigma.mk.inj_iff.1 (G.endEquiv.injective ha)).2
      rwa [turn_node j _ rfl] at hm
    | succ i =>
      change x ∈ G.pieceLeaf K (G.nodeEnd hv i) '' (k i).region at hu
      have hkn : k i ≠ .node := (hk i).1.1
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (disjoint_endSet hK ((nodeEnd_injective hv).ne hij)
          (kind_attach_nodeEnd hv i) (kind_attach_nodeEnd hv j) (hk i).1 (hk j).1
          fun e => ⟨(hk i).2 j hij e, (hk j).2 i (Ne.symm hij) e.symm⟩) (.inr hu) (.inl hx)
      obtain ⟨p, hp, rfl⟩ := hu
      refine mem_iUnion₂.2 ⟨⟨0, ?_⟩, ?_, p,
        ⟨p, endSet_self hK (hk i).1 hp hx, ?_⟩, rfl⟩
      · show 0 < (k i).numEnds
        rw [ClasperModels.numEnds_eq_one hkn]; norm_num
      · rw [pieceEnds_leaf]
      · exact ClasperModels.turn_eq_self hkn _ p

variable (hK : IsEdgeCut K) (hv : G.kind v = .node) {k : Fin 3 → Constituent}
  (hk : G.IsPieceKind hv k)

theorem splitPiece_isTree : (G.splitPiece hK hv k hk).IsTree := by
  let P := G.splitPiece hK hv k hk
  have h : ∀ j : Fin 3, P.Adjacent (0 : Fin 4) j.succ ∧ P.Adjacent j.succ (0 : Fin 4) := by
    intro j
    let a : Fin (ClasperModels.starKind k j.succ).numEnds :=
      ⟨0, by show 0 < (k j).numEnds; rw [ClasperModels.numEnds_eq_one (hk j).1.1]; norm_num⟩
    have e : (P.endEquiv ⟨(0 : Fin 4), (j : Fin 3)⟩).1 = (P.endEquiv ⟨j.succ, a⟩).1 := by
      show (pieceEnds k _ _ ⟨0, j⟩).1 = (pieceEnds k _ _ ⟨j.succ, a⟩).1
      rw [pieceEnds_node, pieceEnds_leaf]
    exact ⟨⟨(j : Fin 3), a, e⟩, ⟨a, (j : Fin 3), e.symm⟩⟩
  have h0 : ∀ u : Fin 4, P.InSameComponent (0 : Fin 4) u ∧ P.InSameComponent u (0 : Fin 4) := by
    intro u
    cases u using Fin.cases with
    | zero => exact ⟨.refl, .refl⟩
    | succ j => exact ⟨.single (h j).1, .single (h j).2⟩
  exact ⟨⟨(by decide : 0 < 4), fun a b => (h0 a).2.trans (h0 b).1⟩, rfl⟩

theorem splitPiece_numNodes : (G.splitPiece hK hv k hk).numNodes = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟨(0 : Fin 4), rfl⟩⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  change Fin 4 at a b
  cases a using Fin.cases with
  | zero => cases b using Fin.cases with
    | zero => rfl
    | succ j => exact absurd hb (hk j).1.1
  | succ j => exact absurd ha (hk j).1.1

/-- A piece with three leaves is allowable. -/
theorem splitPiece_isAllowable (h : ∀ j, k j = .leaf) :
    (G.splitPiece hK hv k hk).IsAllowable := by
  refine ⟨fun u => ?_, fun u => ⟨(0 : Fin 4), (splitPiece_isTree hK hv hk).1.2 u _, rfl⟩⟩
  change Fin 4 at u
  cases u using Fin.cases with
  | zero => exact Constituent.noConfusion
  | succ j => show k j ≠ .diskLeaf; rw [h j]; exact Constituent.noConfusion

/-- A piece with a disk-leaf is admissible. -/
theorem splitPiece_isAdmissible {j : Fin 3} (h : k j = .diskLeaf) :
    (G.splitPiece hK hv k hk).IsAdmissible :=
  fun u => ⟨(j.succ : Fin 4), (splitPiece_isTree hK hv hk).1.2 u _, h⟩

theorem mem_splitPiece_region {x : M} (hx : x ∈ (G.splitPiece hK hv k hk).region) :
    x ∈ G.constituentChart v '' (G.kind v).region ∨
      ∃ j, x ∈ G.endSet K (G.nodeEnd hv j) (k j) := by
  rcases hx with h | h
  · obtain ⟨u, hu⟩ := mem_iUnion.1 h
    change Fin 4 at u
    cases u using Fin.cases with
    | zero => exact .inl (by rw [hv]; exact hu)
    | succ j => exact .inr ⟨j, .inr hu⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact .inr ⟨j, .inl hj⟩

/-- The pieces at two nodes are disjoint, if new ends facing each other are leaves. -/
theorem disjoint_splitPiece {w : Fin G.numConstituents} (hw : G.kind w = .node) (hvw : v ≠ w)
    {k' : Fin 3 → Constituent} (hk' : G.IsPieceKind hw k')
    (hloop : ∀ j j', (G.nodeEnd hv j).1 = (G.nodeEnd hw j').1 → k j = .leaf ∧ k' j' = .leaf) :
    Disjoint (G.splitPiece hK hv k hk).region (G.splitPiece hK hw k' hk').region := by
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases mem_splitPiece_region hK hv hk hx with hx | ⟨j, hx⟩ <;>
    rcases mem_splitPiece_region hK hw hk' hx' with hx' | ⟨j', hx'⟩
  · exact disjoint_left.1 (G.constituents_disjoint hvw) hx hx'
  · exact disjoint_left.1 (disjoint_node_endSet hK hv (by rw [attach_nodeEnd]; exact hvw)
      (hk' j').1) hx hx'
  · exact disjoint_left.1 (disjoint_node_endSet hK hw (by rw [attach_nodeEnd]; exact hvw.symm)
      (hk j).1) hx' hx
  · refine disjoint_left.1 (disjoint_endSet hK (fun e => hvw ?_) (kind_attach_nodeEnd hv j)
      (kind_attach_nodeEnd hw j') (hk j).1 (hk' j').1 (hloop j j')) hx hx'
    have := congrArg (fun i => (G.attach i).1) e
    simpa only [attach_nodeEnd] using this

/-- The two halves of an edge of a piece: at the node, and at the outer end. -/
theorem halfEdgeImage_splitPiece (j : Fin 3) (S : Set V) :
    (G.splitPiece hK hv k hk).halfEdgeImage (j, (G.nodeEnd hv j).2) S =
        G.constituentChart v '' (nodeTurn j '' S) ∪
          G.pieceEdge K (G.nodeEnd hv j) '' (edgeTurn (G.nodeEnd hv j).2 '' S) ∧
      (G.splitPiece hK hv k hk).halfEdgeImage (j, !(G.nodeEnd hv j).2) S =
        G.pieceLeaf K (G.nodeEnd hv j) '' S ∪
          G.pieceEdge K (G.nodeEnd hv j) '' (edgeTurn (!(G.nodeEnd hv j).2) '' S) := by
  let P := G.splitPiece hK hv k hk
  have h1 : P.endEquiv.symm (j, (G.nodeEnd hv j).2) = ⟨(0 : Fin 4), (j : Fin 3)⟩ :=
    P.endEquiv.symm_apply_eq.2 (pieceEnds_node k (fun j => (hk j).1.1) (fun j => (G.nodeEnd hv j).2)
        j).symm
  let a : Fin (ClasperModels.starKind k j.succ).numEnds :=
    ⟨0, by show 0 < (k j).numEnds; rw [ClasperModels.numEnds_eq_one (hk j).1.1]; norm_num⟩
  have h2 : P.endEquiv.symm (j, !(G.nodeEnd hv j).2) = ⟨j.succ, a⟩ :=
    P.endEquiv.symm_apply_eq.2 (pieceEnds_leaf k (fun j => (hk j).1.1) (fun j => (G.nodeEnd hv j).2)
        j a).symm
  refine ⟨?_, ?_⟩
  · show P.halfEdgeImage _ S = _
    rw [halfEdgeImage, h1]
    rfl
  · show P.halfEdgeImage _ S = _
    rw [halfEdgeImage, h2]
    show G.pieceLeaf K _ '' ((fun p => (ClasperModels.starKind k j.succ).turn a p) '' S) ∪ _ = _
    simp only [ClasperModels.turn_eq_self (show ClasperModels.starKind k j.succ ≠ .node from
      (hk j).1.1) a, image_id']
    rfl

/-- The outer kinds do not matter for the halves of the edges. -/
theorem halfEdgeImage_congr {k' : Fin 3 → Constituent} (hk' : G.IsPieceKind hv k')
    (i : Fin 3 × Bool) (S : Set V) :
    (G.splitPiece hK hv k hk).halfEdgeImage i S =
      (G.splitPiece hK hv k' hk').halfEdgeImage i S := by
  obtain ⟨j, c⟩ := i
  obtain ⟨h1, h2⟩ := halfEdgeImage_splitPiece hK hv hk j S
  obtain ⟨h1', h2'⟩ := halfEdgeImage_splitPiece hK hv hk' j S
  rcases Bool.eq_or_eq_not c (G.nodeEnd hv j).2 with rfl | rfl
  exacts [h1.trans h1'.symm, h2.trans h2'.symm]

end GraphClasper

end Canon
