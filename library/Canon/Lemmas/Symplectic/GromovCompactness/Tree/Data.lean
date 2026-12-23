/-
Nodal discs from rooted data.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.DiscAutomorphism
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Parent

/-!
# Nodal discs from rooted data

The limit of a sequence of discs is found as a family of components indexed by the vertices of
rooted trees.  This file numbers them as the components of a nodal disc and translates each
condition in the definition of Gromov convergence into one on a vertex or on the edge from a
vertex to its parent.

## Main definitions

* `Symplectic.GromovCompactness.RootedData M`: the components with the edges to the parents.
* `RootedData.toNodalDisc`: the nodal disc.

## Main results

* `RootedData.isHolomorphic_toNodalDisc`, `RootedData.isStable_toNodalDisc`,
  `RootedData.isCollapsed_toNodalDisc`.
* `RootedData.energy_toNodalDisc`, `RootedData.homologyClass_toNodalDisc`.
* `RootedData.isGromovLimit_toNodalDisc`.
-/

open Filter Topology Set Metric Matrix JHolomorphic AlgebraicTopology
open Canon.Models.RiemannSphereOnePoint (sphereInv)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Symplectic.GromovCompactness

/-- Components indexed by a finite set, a distinguished one of them, for each other one its
parent with the two points of the node, and the choice of those that are discs. -/
structure RootedData (M : Type u) where
  /-- The components. -/
  vertex : Type
  /-- There are finitely many. -/
  fintype : Fintype vertex
  /-- The root. -/
  root : vertex
  /-- The parent. -/
  parent : vertex → vertex
  /-- A height above the root. -/
  rank : vertex → ℕ
  /-- A parent is nearer the root. -/
  isRootedBy : IsRootedBy parent root rank
  /-- The discs. -/
  isDisc : vertex → Prop
  /-- The root is a disc. -/
  isDisc_root : isDisc root
  /-- The parent of a disc is a disc. -/
  isDisc_parent : ∀ v, v ≠ root → isDisc v → isDisc (parent v)
  /-- The maps. -/
  comp : vertex → OnePoint ℂ → M
  /-- The point at which a component meets its parent. -/
  up : vertex → OnePoint ℂ
  /-- The point of the parent at which a component meets it. -/
  down : vertex → OnePoint ℂ
  /-- A disc meets its parent at its boundary. -/
  up_disc : ∀ v, v ≠ root → isDisc v → ∃ z : ℂ, ‖z‖ = 1 ∧ up v = z
  /-- A disc meets a child disc at its boundary. -/
  down_disc : ∀ v, v ≠ root → isDisc v → ∃ z : ℂ, ‖z‖ = 1 ∧ down v = z
  /-- A disc meets a child sphere inside. -/
  down_sphere : ∀ v, v ≠ root → ¬isDisc v → isDisc (parent v) → ∃ z : ℂ, ‖z‖ < 1 ∧ down v = z
  /-- The children of one component sit at different points. -/
  down_inj : ∀ v w, v ≠ root → w ≠ root → parent v = parent w → down v = down w → v = w
  /-- No child sits at the point towards the parent. -/
  down_ne_up : ∀ v, v ≠ root → parent v ≠ root → down v ≠ up (parent v)
  /-- The two maps agree at a node. -/
  comp_up : ∀ v, v ≠ root → comp v (up v) = comp (parent v) (down v)

namespace RootedData

variable {M : Type u} (D : RootedData M)

attribute [local instance] RootedData.fintype

open Classical in
/-- The number of discs. -/
def numDiscs : ℕ := Fintype.card {v : D.vertex // D.isDisc v}

open Classical in
/-- The number of spheres. -/
def numSpheres : ℕ := Fintype.card {v : D.vertex // ¬D.isDisc v}

open Classical in
/-- The numbering of the components. -/
def label : Fin D.numDiscs ⊕ Fin D.numSpheres ≃ D.vertex :=
  ((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm).trans (Equiv.sumCompl D.isDisc)

/-- A label on the left is a disc. -/
theorem isDisc_label_inl (i : Fin D.numDiscs) : D.isDisc (D.label (Sum.inl i)) := by
  classical
  exact ((Fintype.equivFin {v : D.vertex // D.isDisc v}).symm i).2

/-- A label on the right is a sphere. -/
theorem not_isDisc_label_inr (j : Fin D.numSpheres) : ¬D.isDisc (D.label (Sum.inr j)) := by
  classical
  exact ((Fintype.equivFin {v : D.vertex // ¬D.isDisc v}).symm j).2

/-- The labels on the left are the discs. -/
theorem isDisc_label_iff (α : Fin D.numDiscs ⊕ Fin D.numSpheres) :
    D.isDisc (D.label α) ↔ α ∈ range Sum.inl := by
  cases α with
  | inl i => simp [D.isDisc_label_inl i]
  | inr j => simp [D.not_isDisc_label_inr j]

/-- The graph of the data. -/
def graph : SimpleGraph D.vertex := parentGraph D.parent D.root

open Classical in
/-- The point of `v` at which it meets its neighbour `w`. -/
def nodeOf (v w : D.vertex) : OnePoint ℂ :=
  if v ≠ D.root ∧ D.parent v = w then D.up v else D.down w

/-- Towards the parent the node is the upper point. -/
theorem nodeOf_parent {v : D.vertex} (hv : v ≠ D.root) : D.nodeOf v (D.parent v) = D.up v := by
  classical
  exact if_pos ⟨hv, rfl⟩

/-- Towards a child the node is the lower point. -/
theorem nodeOf_child {v : D.vertex} (hv : v ≠ D.root) : D.nodeOf (D.parent v) v = D.down v := by
  classical
  refine if_neg fun ⟨hp, he⟩ => ?_
  have := D.isRootedBy _ hp
  rw [he] at this
  exact lt_asymm this (D.isRootedBy v hv)

/-- Neighbours are parent and child. -/
theorem adj_cases {v w : D.vertex} (h : D.graph.Adj v w) :
    v ≠ D.root ∧ w = D.parent v ∧ D.nodeOf v w = D.up v ∨
      w ≠ D.root ∧ v = D.parent w ∧ D.nodeOf v w = D.down w := by
  rcases D.isRootedBy.adj_iff.1 h with ⟨hv, rfl⟩ | ⟨hw, rfl⟩
  · exact Or.inl ⟨hv, rfl, D.nodeOf_parent hv⟩
  · exact Or.inr ⟨hw, rfl, D.nodeOf_child hw⟩

/-- **The nodal disc of the data.**  It is reducible, so that its components are the labels. -/
@[reducible] def toNodalDisc : NodalDisc M where
  numDiscs := D.numDiscs
  numSpheres := D.numSpheres
  disc i z := D.comp (D.label (Sum.inl i)) (z : OnePoint ℂ)
  sphere j := D.comp (D.label (Sum.inr j))
  tree := D.graph.comap D.label
  isTree := (SimpleGraph.Iso.comap D.label D.graph).isTree_iff.2 D.isRootedBy.isTree
  connected_discs := by
    have hA := D.isRootedBy.connected_induce (A := {v | D.isDisc v}) D.isDisc_root
      fun v hv hr => D.isDisc_parent v hr hv
    refine hA.map (H := (D.graph.comap D.label).induce (range Sum.inl))
      ⟨fun v => ⟨D.label.symm v.1, (D.isDisc_label_iff _).1 ?_⟩, ?_⟩ ?_
    · rw [Equiv.apply_symm_apply]
      exact v.2
    · intro a b hab
      simpa [graph] using hab
    · rintro ⟨α, hα⟩
      exact ⟨⟨D.label α, (D.isDisc_label_iff α).2 hα⟩, Subtype.ext (D.label.symm_apply_apply α)⟩
  node α β := D.nodeOf (D.label α) (D.label β)
  node_disc_disc i j h := by
    rcases D.adj_cases h with ⟨hv, -, hn⟩ | ⟨hw, -, hn⟩ <;> rw [hn]
    · exact D.up_disc _ hv (D.isDisc_label_inl i)
    · exact D.down_disc _ hw (D.isDisc_label_inl j)
  node_disc_sphere i j h := by
    rcases D.adj_cases h with ⟨hv, he, -⟩ | ⟨hw, he, hn⟩
    · exact absurd (he ▸ D.isDisc_parent _ hv (D.isDisc_label_inl i)) (D.not_isDisc_label_inr j)
    · rw [hn]
      exact D.down_sphere _ hw (D.not_isDisc_label_inr j) (he ▸ D.isDisc_label_inl i)
  node_injOn α := by
    intro β hβ γ hγ he
    simp only [] at he
    apply D.label.injective
    rcases D.adj_cases hβ with ⟨hv, h1, hn⟩ | ⟨hw, h1, hn⟩ <;>
      rcases D.adj_cases hγ with ⟨hv', h2, hn'⟩ | ⟨hw', h2, hn'⟩ <;> rw [hn, hn'] at he
    · exact h1.trans h2.symm
    · exact absurd he.symm (h2 ▸ D.down_ne_up _ hw' (h2 ▸ hv))
    · exact absurd he (h1 ▸ D.down_ne_up _ hw (h1 ▸ hv'))
    · exact D.down_inj _ _ hw hw' (h1.symm.trans h2) he
  node_value α β h := by
    have key : ∀ γ δ, D.graph.Adj (D.label γ) (D.label δ) →
        Sum.elim (fun i (x : OnePoint ℂ) => D.comp (D.label (Sum.inl i)) ((x.elim 0 id : ℂ) : OnePoint ℂ))
          (fun j => D.comp (D.label (Sum.inr j))) γ (D.nodeOf (D.label γ) (D.label δ)) =
        D.comp (D.label γ) (D.nodeOf (D.label γ) (D.label δ)) := by
      rintro (i | j) δ hadj
      · suffices ∃ z : ℂ, D.nodeOf (D.label (Sum.inl i)) (D.label δ) = z by
          obtain ⟨z, hz⟩ := this
          simp [hz]
        rcases D.adj_cases hadj with ⟨hv, -, hn⟩ | ⟨hw, he, hn⟩ <;> rw [hn]
        · exact (D.up_disc _ hv (D.isDisc_label_inl i)).imp fun _ hz => hz.2
        · by_cases hd : D.isDisc (D.label δ)
          · exact (D.down_disc _ hw hd).imp fun _ hz => hz.2
          · exact (D.down_sphere _ hw hd (he ▸ D.isDisc_label_inl i)).imp fun _ hz => hz.2
      · rfl
    refine (key α β h).trans (Eq.trans ?_ (key β α h.symm).symm)
    rcases D.isRootedBy.adj_iff.1 h with ⟨hv, he⟩ | ⟨hw, he⟩ <;> rw [← he]
    · rw [D.nodeOf_parent hv, D.nodeOf_child hv]
      exact D.comp_up _ hv
    · rw [D.nodeOf_parent hw, D.nodeOf_child hw]
      exact (D.comp_up _ hw).symm

/-- The set of the nodes on a component. -/
def nodeSet (v : D.vertex) : Set (OnePoint ℂ) :=
  {x | v ≠ D.root ∧ x = D.up v} ∪ {x | ∃ w, w ≠ D.root ∧ D.parent w = v ∧ x = D.down w}

/-- The nodes of the nodal disc. -/
theorem nodes_toNodalDisc (α : Fin D.toNodalDisc.numDiscs ⊕ Fin D.toNodalDisc.numSpheres) :
    D.toNodalDisc.nodes α = D.nodeSet (D.label α) := by
  ext x
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rcases D.adj_cases hβ with ⟨hv, -, hn⟩ | ⟨hw, he, hn⟩
    · exact Or.inl ⟨hv, hn⟩
    · exact Or.inr ⟨_, hw, he.symm, hn⟩
  · rintro (⟨hv, rfl⟩ | ⟨w, hw, he, rfl⟩)
    · refine ⟨D.label.symm (D.parent (D.label α)), ?_, ?_⟩
      · show D.graph.Adj (D.label α) (D.label _)
        erw [Equiv.apply_symm_apply]
        exact D.isRootedBy.adj_parent hv
      · simpa [toNodalDisc] using D.nodeOf_parent hv
    · refine ⟨D.label.symm w, ?_, ?_⟩
      · show D.graph.Adj (D.label α) (D.label _)
        erw [Equiv.apply_symm_apply]
        exact he ▸ (D.isRootedBy.adj_parent hw).symm
      · simpa [toNodalDisc, ← he] using D.nodeOf_child hw

/-- A component is constant: a disc on the closed disc, a sphere everywhere. -/
def IsConstantAt (v : D.vertex) (p : M) : Prop :=
  (D.isDisc v → ∀ z ∈ closedBall (0 : ℂ) 1, D.comp v (z : OnePoint ℂ) = p) ∧
    (¬D.isDisc v → ∀ x, D.comp v x = p)

/-- The ghosts of the nodal disc. -/
theorem isConstant_toNodalDisc (α : Fin D.toNodalDisc.numDiscs ⊕ Fin D.toNodalDisc.numSpheres) :
    D.toNodalDisc.IsConstant α ↔ ∃ p, D.IsConstantAt (D.label α) p := by
  cases α with
  | inl i =>
    exact exists_congr fun p => ⟨fun h => ⟨fun _ => h, fun hn => absurd (D.isDisc_label_inl i) hn⟩,
      fun h => h.1 (D.isDisc_label_inl i)⟩
  | inr j =>
    exact exists_congr fun p => ⟨fun h => ⟨fun hd => absurd hd (D.not_isDisc_label_inr j),
      fun _ => h⟩, fun h => h.2 (D.not_isDisc_label_inr j)⟩

/-- The disc neighbours of a disc are counted on the vertices. -/
theorem ncard_adj_inl (α : Fin D.toNodalDisc.numDiscs ⊕ Fin D.toNodalDisc.numSpheres) :
    {i | D.toNodalDisc.tree.Adj α (Sum.inl i)}.ncard =
      {w | D.graph.Adj (D.label α) w ∧ D.isDisc w}.ncard := by
  refine ncard_congr (fun i _ => D.label (Sum.inl i)) (fun i hi => ⟨hi, D.isDisc_label_inl i⟩)
    (fun a b _ _ h => Sum.inl_injective (D.label.injective h)) fun w hw => ?_
  obtain ⟨β, rfl⟩ := D.label.surjective w
  obtain ⟨i, rfl⟩ := (D.isDisc_label_iff β).1 hw.2
  exact ⟨i, hw.1, rfl⟩

/-- The sphere neighbours of a component are counted on the vertices. -/
theorem ncard_adj_inr (α : Fin D.toNodalDisc.numDiscs ⊕ Fin D.toNodalDisc.numSpheres) :
    {j | D.toNodalDisc.tree.Adj α (Sum.inr j)}.ncard =
      {w | D.graph.Adj (D.label α) w ∧ ¬D.isDisc w}.ncard := by
  refine ncard_congr (fun j _ => D.label (Sum.inr j)) (fun j hj => ⟨hj, D.not_isDisc_label_inr j⟩)
    (fun a b _ _ h => Sum.inr_injective (D.label.injective h)) fun w hw => ?_
  obtain ⟨β, rfl⟩ := D.label.surjective w
  cases β with
  | inl i => exact absurd (D.isDisc_label_inl i) hw.2
  | inr j => exact ⟨j, hw.1, rfl⟩

/-- The neighbours of a component are counted on the vertices. -/
theorem ncard_neighborSet_toNodalDisc (α : Fin D.toNodalDisc.numDiscs ⊕ Fin D.toNodalDisc.numSpheres) :
    (D.toNodalDisc.tree.neighborSet α).ncard = (D.graph.neighborSet (D.label α)).ncard := by
  refine ncard_congr (fun β _ => D.label β) (fun β hβ => hβ)
    (fun a b _ _ h => D.label.injective h) fun w hw => ?_
  obtain ⟨β, rfl⟩ := D.label.surjective w
  exact ⟨β, hw, rfl⟩

/-- The children of a vertex. -/
def children (v : D.vertex) : Set D.vertex := {w | w ≠ D.root ∧ D.parent w = v}

/-- **Stability from the children.**  A constant component off the root has two children, or is a
disc with a child sphere; a constant root has three disc children, or one and a sphere, or two
spheres. -/
theorem isStable_toNodalDisc
    (hroot : (¬∃ p, D.IsConstantAt D.root p) ∨
      3 ≤ {w ∈ D.children D.root | D.isDisc w}.ncard +
        2 * {w ∈ D.children D.root | ¬D.isDisc w}.ncard)
    (hdisc : ∀ v, v ≠ D.root → D.isDisc v → (¬∃ p, D.IsConstantAt v p) ∨
      2 ≤ (D.children v).ncard ∨ ∃ w ∈ D.children v, ¬D.isDisc w)
    (hsphere : ∀ v, ¬D.isDisc v → (¬∃ p, D.IsConstantAt v p) ∨ 2 ≤ (D.children v).ncard) :
    D.toNodalDisc.IsStable := by
  classical
  refine ⟨fun j => ?_, fun i => ?_⟩
  · have hne : D.label (Sum.inr j) ≠ D.root := fun he =>
      D.not_isDisc_label_inr j (he ▸ D.isDisc_root)
    refine (hsphere _ (D.not_isDisc_label_inr j)).imp
      (fun h hc => h ((D.isConstant_toNodalDisc _).1 hc)) fun h => ?_
    rw [D.ncard_neighborSet_toNodalDisc, graph, D.isRootedBy.ncard_neighborSet hne]
    exact Nat.succ_le_succ h
  · rcases eq_or_ne (D.label (Sum.inl i)) D.root with he | hne
    · refine hroot.imp (fun h hc => h (he ▸ (D.isConstant_toNodalDisc _).1 hc)) fun h => ?_
      have hset : ∀ P : D.vertex → Prop,
          {w | D.graph.Adj D.root w ∧ P w} = {w ∈ D.children D.root | P w} := fun P => by
        ext w
        have := congrArg (w ∈ ·) D.isRootedBy.neighborSet_root
        simp only [SimpleGraph.mem_neighborSet, eq_iff_iff] at this
        simp [graph, children, this]
      rw [D.ncard_adj_inl, D.ncard_adj_inr, he, hset, hset]
      exact h
    · have hd := D.isDisc_label_inl i
      refine (hdisc _ hne hd).imp (fun h hc => h ((D.isConstant_toNodalDisc _).1 hc)) fun h => ?_
      rw [D.ncard_adj_inl, D.ncard_adj_inr]
      set v := D.label (Sum.inl i)
      have hsub : ∀ P : D.vertex → Prop, {w ∈ D.children v | P w} ⊆ {w | D.graph.Adj v w ∧ P w} :=
        fun P w hw => ⟨D.isRootedBy.adj_iff.2 (Or.inr hw.1), hw.2⟩
      have hpar : D.parent v ∈ {w | D.graph.Adj v w ∧ D.isDisc w} :=
        ⟨D.isRootedBy.adj_parent hne, D.isDisc_parent v hne hd⟩
      have hnot : D.parent v ∉ {w ∈ D.children v | D.isDisc w} := fun hw => by
        have h1 := D.isRootedBy _ hw.1.1
        rw [hw.1.2] at h1
        exact lt_asymm h1 (D.isRootedBy v hne)
      have h1 : {w ∈ D.children v | D.isDisc w}.ncard + 1 ≤
          {w | D.graph.Adj v w ∧ D.isDisc w}.ncard := by
        rw [← ncard_insert_of_notMem hnot (toFinite _)]
        exact ncard_le_ncard (insert_subset hpar (hsub _)) (toFinite _)
      have h2 : {w ∈ D.children v | ¬D.isDisc w}.ncard ≤
          {w | D.graph.Adj v w ∧ ¬D.isDisc w}.ncard := ncard_le_ncard (hsub _) (toFinite _)
      have hsum : {w ∈ D.children v | D.isDisc w}.ncard +
          {w ∈ D.children v | ¬D.isDisc w}.ncard = (D.children v).ncard := by
        rw [← ncard_union_eq ?_ (toFinite _) (toFinite _)]
        · congr 1
          ext w
          by_cases hw : D.isDisc w <;> simp [hw]
        · exact disjoint_left.2 fun w h1 h2 => h2.2 h1.2
      rcases h with h | ⟨w, hw, hws⟩
      · omega
      · have : 1 ≤ {w ∈ D.children v | ¬D.isDisc w}.ncard :=
          (ncard_pos (toFinite _)).2 ⟨w, hw, hws⟩
        omega

/-- **The collapsed case**: one disc, constant at `p`, and stable spheres. -/
theorem isCollapsed_toNodalDisc (p : M) (honly : ∀ v, D.isDisc v → v = D.root)
    (hp : ∀ z ∈ closedBall (0 : ℂ) 1, D.comp D.root (z : OnePoint ℂ) = p)
    (hsphere : ∀ v, ¬D.isDisc v → (¬∃ q, D.IsConstantAt v q) ∨ 2 ≤ (D.children v).ncard) :
    D.toNodalDisc.IsCollapsed p := by
  classical
  refine ⟨Fintype.card_eq_one_iff.2 ⟨⟨D.root, D.isDisc_root⟩, fun v => Subtype.ext (honly v v.2)⟩,
    fun i z hz => ?_, fun j => ?_⟩
  · show D.comp _ _ = p
    rw [honly _ (D.isDisc_label_inl i)]
    exact hp z hz
  · have hne : D.label (Sum.inr j) ≠ D.root := fun he =>
      D.not_isDisc_label_inr j (he ▸ D.isDisc_root)
    refine (hsphere _ (D.not_isDisc_label_inr j)).imp
      (fun h hc => h ((D.isConstant_toNodalDisc _).1 hc)) fun h => ?_
    rw [D.ncard_neighborSet_toNodalDisc, graph, D.isRootedBy.ncard_neighborSet hne]
    exact Nat.succ_le_succ h

section Homology

variable [TopologicalSpace M]

open Classical in
/-- The class of a component in the homology relative to `L`. -/
def classAt (L : Set M) (v : D.vertex) :
    relativeHomology ℤ (univ : Set M) L (subset_univ L) 2 :=
  if D.isDisc v then discClass L fun z : ℂ => D.comp v (z : OnePoint ℂ)
  else (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ ∅) (subset_univ L)
    (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass (D.comp v))

/-- **The class of the nodal disc** is the sum over the vertices. -/
theorem homologyClass_toNodalDisc (L : Set M) :
    D.toNodalDisc.homologyClass L = ∑ v, D.classAt L v := by
  classical
  rw [← D.label.sum_comp (D.classAt L), Fintype.sum_sum_type]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · rw [classAt, if_pos (D.isDisc_label_inl i)]
  · rw [classAt, if_neg (D.not_isDisc_label_inr j)]

end Homology

variable [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- **Holomorphy** is checked vertex by vertex. -/
theorem isHolomorphic_toNodalDisc {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    {L : Set M}
    (hd : ∀ v, D.isDisc v → IsDisc J L fun z : ℂ => D.comp v (z : OnePoint ℂ))
    (hs : ∀ v, ¬D.isDisc v → IsSphere J (D.comp v)) : D.toNodalDisc.IsHolomorphic J L :=
  ⟨fun i => hd _ (D.isDisc_label_inl i), fun j => hs _ (D.not_isDisc_label_inr j)⟩

open Classical in
/-- The energy of a component. -/
def energyAt (σ : SymplecticForm I M) (v : D.vertex) : ℝ :=
  if D.isDisc v then σ.area (fun z : ℂ => D.comp v (z : OnePoint ℂ)) (closedBall 0 1)
  else σ.area (fun z : ℂ => D.comp v (z : OnePoint ℂ)) univ

/-- The energy of a numbered component. -/
theorem componentEnergy_toNodalDisc (σ : SymplecticForm I M)
    (α : Fin D.toNodalDisc.numDiscs ⊕ Fin D.toNodalDisc.numSpheres) :
    D.toNodalDisc.componentEnergy σ α = D.energyAt σ (D.label α) := by
  classical
  cases α with
  | inl i => rw [energyAt, if_pos (D.isDisc_label_inl i)]; rfl
  | inr j => rw [energyAt, if_neg (D.not_isDisc_label_inr j)]; rfl

/-- **The energy of the nodal disc** is the sum over the vertices. -/
theorem energy_toNodalDisc (σ : SymplecticForm I M) :
    D.toNodalDisc.energy σ = ∑ v, D.energyAt σ v :=
  (Finset.sum_congr rfl fun α _ => D.componentEnergy_toNodalDisc σ α).trans
    (D.label.sum_comp (D.energyAt σ))

open Classical in
/-- A branch energy is the sum over a side of an edge of the vertices. -/
theorem branchEnergy_toNodalDisc (σ : SymplecticForm I M)
    (α β : Fin D.toNodalDisc.numDiscs ⊕ Fin D.toNodalDisc.numSpheres) :
    D.toNodalDisc.branchEnergy σ α β =
      ∑ x with (D.graph.deleteEdges {s(D.label α, D.label β)}).Reachable (D.label β) x,
        D.energyAt σ x := by
  let φ : D.toNodalDisc.tree.deleteEdges {s(α, β)} ≃g
      D.graph.deleteEdges {s(D.label α, D.label β)} :=
    { toEquiv := D.label
      map_rel_iff' := fun {a b} => by simp [toNodalDisc] }
  rw [NodalDisc.branchEnergy, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv D.label _ _ fun γ => ?_
  simp only [D.componentEnergy_toNodalDisc σ γ]
  exact if_congr (φ.reachable_iff).symm rfl rfl

open Classical in
/-- **Gromov convergence from data on the vertices and the edges to the parents.**  It suffices
that the changes of parameters collapse towards the parents, and to know for each edge the
energies about its two ends, that of the branch and the rest. -/
theorem isGromovLimit_toNodalDisc (σ : SymplecticForm I M) {u : ℕ → ℂ → M}
    (ψ : D.vertex → ℕ → GL (Fin 2) ℂ)
    (hauto : ∀ v, D.isDisc v → ∀ n, IsDiscAutomorphism (ψ v n))
    (hdisc : ∀ v, D.isDisc v → Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.comp v (z : OnePoint ℂ)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hin : ∀ v, ¬D.isDisc v → ∀ x ∉ D.nodeSet v,
      ∀ᶠ q : ℕ × OnePoint ℂ in atTop ×ˢ 𝓝 x, ψ v q.1 • q.2 ∈ closedDisc)
    (hsphere : ∀ v, ¬D.isDisc v → Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (z : OnePoint ℂ))
      (fun z : ℂ => D.comp v (z : OnePoint ℂ)) atTop {z : ℂ | (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hinfty : ∀ v, ¬D.isDisc v → Manifold.TendstoSmoothlyOn I
      (fun n (z : ℂ) => reparametrise (u n) (ψ v n) (sphereInv (z : OnePoint ℂ)))
      (fun z : ℂ => D.comp v (sphereInv (z : OnePoint ℂ))) atTop
      {z : ℂ | sphereInv (z : OnePoint ℂ) ∉ D.nodeSet v})
    (hcollapse : ∀ v, v ≠ D.root →
      CollapsesTo (fun n => (ψ (D.parent v) n)⁻¹ * ψ v n) atTop (D.up v) (D.down v))
    (henergy : ∀ v, v ≠ D.root →
      (∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
        (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun n => σ.area (u n) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
          (ψ (D.parent v) n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.down v) ε}) atTop (𝓝 (m ε))) ∧
          Tendsto m (𝓝[>] 0)
            (𝓝 (∑ x with IsBelow D.parent D.root v x, D.energyAt σ x))) ∧
      ∃ ε₀ > (0 : ℝ), ∃ m : ℝ → ℝ,
        (∀ ε ∈ Ioo 0 ε₀, Tendsto (fun n => σ.area (u n) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
          (ψ v n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.up v) ε}) atTop (𝓝 (m ε))) ∧
          Tendsto m (𝓝[>] 0)
            (𝓝 (∑ x with ¬IsBelow D.parent D.root v x, D.energyAt σ x))) :
    IsGromovLimit σ u D.toNodalDisc := by
  refine ⟨fun α => ψ (D.label α), fun i => hauto _ (D.isDisc_label_inl i), fun i => ?_,
    fun j x hx => ?_, fun j => ?_, fun j => ?_, fun α β h x hx => ?_, fun α β h => ?_⟩
  · rw [D.nodes_toNodalDisc]
    exact hdisc _ (D.isDisc_label_inl i)
  · rw [D.nodes_toNodalDisc] at hx
    exact hin _ (D.not_isDisc_label_inr j) x hx
  · rw [D.nodes_toNodalDisc]
    exact hsphere _ (D.not_isDisc_label_inr j)
  · rw [D.nodes_toNodalDisc]
    exact hinfty _ (D.not_isDisc_label_inr j)
  · change x ≠ D.nodeOf (D.label β) (D.label α) at hx
    change Tendsto _ _ (𝓝 (D.nodeOf (D.label α) (D.label β)))
    rcases D.isRootedBy.adj_iff.1 h with ⟨hv, he⟩ | ⟨hw, he⟩
    · rw [← he, D.nodeOf_child hv] at hx
      rw [← he, D.nodeOf_parent hv]
      have hc := (hcollapse _ hv).inv x hx
      simpa only [_root_.mul_inv_rev, inv_inv, he] using hc
    · rw [← he, D.nodeOf_parent hw] at hx
      rw [← he, D.nodeOf_child hw]
      simpa only [he] using hcollapse _ hw x hx
  · rw [show D.toNodalDisc.node α β = D.nodeOf (D.label α) (D.label β) from rfl,
      D.branchEnergy_toNodalDisc]
    rcases D.isRootedBy.adj_iff.1 h with ⟨hv, he⟩ | ⟨hw, he⟩
    · rw [← he, D.nodeOf_parent hv]
      simpa only [graph, D.isRootedBy.reachable_parent_iff hv] using (henergy _ hv).2
    · rw [← he, D.nodeOf_child hw]
      have hr := fun x => D.isRootedBy.reachable_child_iff (v := x) hw
      rw [he] at hr
      simpa only [graph, hr, he] using (henergy _ hw).1

end RootedData

end Symplectic.GromovCompactness
