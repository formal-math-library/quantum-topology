import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChartGluing
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitPieces
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine

/-!
# Splitting a graph clasper into claspers with one node

Suppose surgery in space on the two short components of a cut edge gives space back by a map with
support inside the edge which carries the two long components, with their planes, to those of
the edge. Then cutting every edge between two nodes of a connected allowable graph clasper does
not change the result of surgery, and in every proper family of the pieces some piece has a new
end facing a piece outside the family, which may be made a disk-leaf.

## Main results

* `Canon.GraphClasper.exists_node_leaving`
* `Canon.GraphClasper.exists_split_of_model`
-/

noncomputable section

open Set Topology Module Function Filter
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}

namespace GraphClasper

variable {G : GraphClasper o}

/-- Each end at a node is the end at one of its three places. -/
theorem exists_nodeEnd {i : Fin G.numEdges × Bool} (hi : G.kind (G.attach i).1 = .node) :
    ∃ j, G.nodeEnd hi j = i :=
  ⟨Fin.cast (by rw [hi]; rfl) (G.attach i).2,
    (congrArg G.endEquiv (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))).trans
      (G.endEquiv.apply_symm_apply i)⟩

theorem farEnd_farEnd (i : Fin G.numEdges × Bool) : G.farEnd (G.farEnd i) = i := by
  simp [farEnd]

/-- Two ends of one edge are equal or opposite. -/
theorem eq_or_eq_farEnd {i k : Fin G.numEdges × Bool} (h : k.1 = i.1) :
    k = i ∨ k = G.farEnd i := by
  obtain ⟨e, b⟩ := i
  obtain ⟨e', b'⟩ := k
  obtain rfl : e' = e := h
  cases b <;> cases b' <;> simp [farEnd]

/-- In an allowable clasper, one of the two ends of each edge is at a node. -/
theorem IsAllowable.node_or_node (ha : G.IsAllowable) (i : Fin G.numEdges × Bool) :
    G.kind (G.attach i).1 = .node ∨ G.kind (G.attach (G.farEnd i)).1 = .node := by
  by_contra h
  push Not at h
  obtain ⟨w, hw, hwn⟩ := ha.2 (G.attach i).1
  suffices w = (G.attach i).1 ∨ w = (G.attach (G.farEnd i)).1 by
    rcases this with rfl | rfl
    exacts [h.1 hwn, h.2 hwn]
  clear hwn
  induction hw with
  | refl => exact .inl rfl
  | @tail x y _ hxy ih =>
    obtain ⟨p, q, hpq⟩ := hxy
    have hp : (G.endEquiv ⟨x, p⟩).1 = i.1 := by
      rcases ih with hx | hx
      · rw [attach_inj_of_ne_node (i := G.endEquiv ⟨x, p⟩) (k := i)
          (by rw [attach_endEquiv]; exact hx) h.1]
      · rw [attach_inj_of_ne_node (i := G.endEquiv ⟨x, p⟩) (k := G.farEnd i)
          (by rw [attach_endEquiv]; exact hx) h.2]
        rfl
    rcases eq_or_eq_farEnd (hpq.symm.trans hp) with e | e
    · exact .inl (by rw [← e, attach_endEquiv])
    · exact .inr (by rw [← e, attach_endEquiv])

/-- An edge leaves every proper set of nodes of a connected clasper for a node outside it. -/
theorem exists_node_leaving (hc : G.IsConnected) {S : Set {v // G.kind v = .node}}
    (hS : S.Nonempty) (hS' : S ≠ univ) :
    ∃ v ∈ S, ∃ j, ∃ w ∉ S, (G.attach (G.farEnd (G.nodeEnd v.2 j))).1 = w.1 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := hS
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 hS'
  have hclosed : ∀ u, G.InSameComponent v.1 u → (∀ hu : G.kind u = .node, ⟨u, hu⟩ ∈ S) ∧
      ∀ i, (G.attach i).1 = u → G.kind u ≠ .node →
        ∀ hn : G.kind (G.attach (G.farEnd i)).1 = .node, ⟨_, hn⟩ ∈ S ∧
          ∃ z, z ∈ S ∧ z.1 = (G.attach (G.farEnd i)).1 := by
    intro u hu
    induction hu with
    | refl => exact ⟨fun _ => hv, fun i _ hn => absurd v.2 hn⟩
    | @tail x y _ hxy ih =>
      obtain ⟨p, q, hpq⟩ := hxy
      set a := G.endEquiv ⟨x, p⟩ with ha'
      have hax : (G.attach a).1 = x := by rw [ha', attach_endEquiv]
      rcases eq_or_eq_farEnd (G := G) (i := a) (k := G.endEquiv ⟨y, q⟩) hpq.symm with e | e
      · obtain rfl : y = x := congrArg Sigma.fst (G.endEquiv.injective e)
        exact ih
      have hay : (G.attach (G.farEnd a)).1 = y := by rw [← e, attach_endEquiv]
      refine ⟨fun hy => ?_, fun i hi hyn hn => ?_⟩
      · by_cases hx : G.kind x = .node
        · have hn : G.kind (G.attach a).1 = .node := hax.symm ▸ hx
          obtain ⟨j, hj⟩ := exists_nodeEnd hn
          by_contra hyS
          refine h ⟨_, hn⟩ ?_ j ⟨y, hy⟩ hyS (by rw [hj]; exact hay)
          convert ih.1 hx
        · have := (ih.2 a hax hx (by rw [hay]; exact hy)).1
          convert this
          exact hay.symm
      · have hia : G.farEnd i = a := by
          have e' : i = G.farEnd a :=
            attach_inj_of_ne_node (hi.trans hay.symm) (by rw [hay]; exact hyn)
          rw [e', farEnd_farEnd]
        have hxn : G.kind x = .node := by rw [← hax, ← hia]; exact hn
        have hmem := ih.1 hxn
        have hx' : (G.attach (G.farEnd i)).1 = x := (congrArg (fun k => (G.attach k).1) hia).trans
            hax
        have heq : (⟨_, hn⟩ : {v // G.kind v = .node}) = ⟨x, hxn⟩ := Subtype.ext hx'
        exact ⟨heq ▸ hmem, ⟨x, hxn⟩, hmem, hx'.symm⟩
  exact hw ((hclosed w.1 (hc.2 v.1 w.1)).1 w.2)

/-- A non-node of an allowable clasper is a leaf. -/
theorem IsAllowable.eq_leaf (ha : G.IsAllowable) {v : Fin G.numConstituents}
    (hv : G.kind v ≠ .node) : G.kind v = .leaf := by
  have := ha.1 v
  cases h : G.kind v <;> simp_all

/-- At a node all three outer ends of the piece may be leaves. -/
theorem IsAllowable.isPieceKind_leaf (ha : G.IsAllowable) {v : Fin G.numConstituents}
    (hv : G.kind v = .node) : G.IsPieceKind hv fun _ => .leaf :=
  fun _ => ⟨⟨Constituent.noConfusion, fun hn => (ha.eq_leaf hn).symm⟩, fun _ _ _ => rfl⟩

/-- The component of the link at a place of a node. -/
theorem halfEdgeImage_nodeEnd {v : Fin G.numConstituents} (hv : G.kind v = .node) (j : Fin 3)
    (S : Set V) : G.halfEdgeImage (G.nodeEnd hv j) S =
      G.constituentChart v '' (nodeTurn j '' S) ∪
        G.edgeChart (G.nodeEnd hv j).1 '' (edgeTurn (G.nodeEnd hv j).2 '' S) := by
  rw [halfEdgeImage, show G.endEquiv.symm (G.nodeEnd hv j) = _ from G.attach_nodeEnd hv j,
    turn_node j _ rfl]

/-- The component of the link at an end which is not at a node. -/
theorem halfEdgeImage_of_ne_node {i : Fin G.numEdges × Bool}
    (hi : G.kind (G.attach i).1 ≠ .node) (S : Set V) :
    G.halfEdgeImage i S =
      G.constituentChart (G.attach i).1 '' S ∪ G.edgeChart i.1 '' (edgeTurn i.2 '' S) := by
  show G.constituentChart (G.attach i).1 ''
    ((fun p => (G.kind (G.attach i).1).turn (G.attach i).2 p) '' S) ∪ _ = _
  simp only [ClasperModels.turn_eq_self hi, image_id']

/-- The ends at nodes are distinct. -/
theorem nodeEnd_injective₂ {v w : {v // G.kind v = .node}} {j k : Fin 3}
    (h : G.nodeEnd v.2 j = G.nodeEnd w.2 k) : v = w ∧ j = k := by
  have hv := congrArg (fun i => (G.attach i).1) h
  simp only [attach_nodeEnd] at hv
  obtain rfl : v = w := Subtype.ext hv
  exact ⟨rfl, nodeEnd_injective v.2 h⟩

/-- Both ends of the edge of an end to be cut are at nodes. -/
theorem IsCutEnd.node_of_fst_eq {v : Fin G.numConstituents} {hv : G.kind v = .node} {j : Fin 3}
    (h : G.IsCutEnd (G.nodeEnd hv j)) {i : Fin G.numEdges × Bool}
    (hi : i.1 = (G.nodeEnd hv j).1) : G.kind (G.attach i).1 = .node := by
  rcases eq_or_eq_farEnd hi with rfl | rfl
  exacts [kind_attach_nodeEnd hv j, h]

end GraphClasper

/-- The hairpin lies in the region of a leaf. -/
theorem Clasper.hairpin_subset_leafRegion : hairpin ⊆ Constituent.leaf.region := fun p hp => by
  have h0 := Clasper.neg_three_half_le_of_mem hp
  obtain ⟨h6, h1, h2⟩ := hp
  refine ⟨⟨⟨by linarith, h6⟩, abs_le.1 (abs_le_of_sq_le_sq
    (by linarith [profile_le_one (p 0)]) (by norm_num)), by simp [h2]⟩, ?_⟩
  show 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2
  by_cases hq : -1 ≤ p 0
  · linarith [half_le_profile hq, sq_nonneg (p 0)]
  · nlinarith [sq_nonneg (p 1)]

/-- The framing plane lies in the region of a leaf. -/
theorem Clasper.framingPlane_subset_leafRegion : framingPlane ⊆ Constituent.leaf.region :=
  fun _ hp => ⟨hp.1, hp.2.2⟩

namespace GraphClasper

variable {G : GraphClasper o} {K : Bool → V → V} {τ σ : Bool → Circle × ℂ → V} {φ : V → V}
  {ψ : M → M} {v : Fin G.numConstituents} {hv : G.kind v = .node}
  {k : Fin 3 → Constituent} {hk : G.IsPieceKind hv k}

/-- A half of the model at a node lies in the region of the node. -/
theorem nodeTurn_image_subset {S : Set V} (hS : S ⊆ slab) (hv : G.kind v = .node) (j : Fin 3) :
    G.constituentChart v '' (nodeTurn j '' S) ⊆ G.constituentChart v '' (G.kind v).region := by
  rw [hv]
  exact image_mono ((image_mono hS).trans (subset_iUnion (fun i => nodeTurn i '' slab) j))

/-- A component of a piece on an edge that is not cut is that of the clasper, and a map fixing
the constituents and the edges that are not cut fixes it. -/
theorem piece_component_of_not_cut (hK : IsEdgeCut K) (ha : G.IsAllowable) (j : Fin 3) (c : Bool)
    (hcut : ¬ G.IsCutEnd (G.nodeEnd hv j))
    (hfixC : ∀ u, EqOn ψ id (G.constituentChart u '' (G.kind u).region))
    (hfixE : ∀ f, (∃ b, G.kind (G.attach (f, b)).1 ≠ .node) →
      EqOn ψ id (G.edgeChart f '' edgeRegion))
    {S : Set V} (hS : S ⊆ Constituent.leaf.region) :
    (G.splitPiece hK hv k hk).halfEdgeImage (j, c) S =
        G.halfEdgeImage ((G.nodeEnd hv j).1, c) S ∧
      EqOn ψ id (G.halfEdgeImage ((G.nodeEnd hv j).1, c) S) := by
  have hslab : S ⊆ slab := fun p hp => (hS hp).1
  have hedge : ∀ d, G.edgeChart (G.nodeEnd hv j).1 '' (edgeTurn d '' S) ⊆
      G.edgeChart (G.nodeEnd hv j).1 '' edgeRegion := fun d =>
    image_mono ((image_mono hslab).trans (subset_iUnion (fun b => edgeTurn b '' slab) d))
  have hE := hfixE (G.nodeEnd hv j).1 ⟨!(G.nodeEnd hv j).2, hcut⟩
  obtain ⟨h1, h2⟩ := halfEdgeImage_splitPiece hK hv hk j S
  rcases Bool.eq_or_eq_not c (G.nodeEnd hv j).2 with rfl | rfl
  · rw [h1, Prod.mk.eta, halfEdgeImage_nodeEnd hv j S]
    refine ⟨by simp only [pieceEdge, hcut, if_false], ?_⟩
    exact eqOn_union.2 ⟨(hfixC v).mono (nodeTurn_image_subset hslab hv j), hE.mono (hedge _)⟩
  · rw [h2, show ((G.nodeEnd hv j).1, !(G.nodeEnd hv j).2) = G.farEnd (G.nodeEnd hv j) from rfl,
      halfEdgeImage_of_ne_node hcut]
    refine ⟨by simp only [pieceEdge, pieceLeaf, hcut, if_false]; rfl, ?_⟩
    refine eqOn_union.2 ⟨(hfixC (G.attach (G.farEnd (G.nodeEnd hv j))).1).mono ?_, hE.mono
        (hedge _)⟩
    rw [ha.eq_leaf hcut]
    exact image_mono hS

variable [T2Space M]

/-- The long component of a piece at a cut edge is carried to the component of the clasper, and
its plane, near the core, to the plane. -/
theorem piece_component_of_cut (hK : IsEdgeCut K) (j : Fin 3)
    (hcut : G.IsCutEnd (G.nodeEnd hv j))
    (hfixC : ∀ u, EqOn ψ id (G.constituentChart u '' (G.kind u).region))
    (hlong : ∀ b, φ '' (K b '' (edgeTurn b '' hairpin)) = edgeTurn b '' hairpin)
    (hW : ∀ b, ∃ W : Set V, IsOpen W ∧ hairpin ⊆ W ∧ ∀ p ∈ W ∩ framingPlane,
      φ (K b (edgeTurn b p)) ∈ edgeTurn b '' framingPlane)
    {ρ : Circle × ℂ → M} (hρ : Continuous ρ)
    (hcore : coreCircle ρ =
      (G.splitPiece hK hv k hk).halfEdgeImage (j, (G.nodeEnd hv j).2) hairpin)
    (hplane : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, ρ (z, (t : ℂ)) ∈
      (G.splitPiece hK hv k hk).halfEdgeImage (j, (G.nodeEnd hv j).2) framingPlane)
    (hmodel : ∀ q ∈ edgeRegion, G.edgeChart (G.nodeEnd hv j).1 q ∈ range ρ →
      ψ (G.edgeChart (G.nodeEnd hv j).1 q) = G.edgeChart (G.nodeEnd hv j).1 (φ q)) :
    coreCircle (ψ ∘ ρ) = G.halfEdgeImage (G.nodeEnd hv j) hairpin ∧
      ∀ z, ∀ᶠ t : ℝ in 𝓝 0,
        ψ (ρ (z, (t : ℂ))) ∈ G.halfEdgeImage (G.nodeEnd hv j) framingPlane := by
  set e := (G.nodeEnd hv j).1
  set b := (G.nodeEnd hv j).2
  let g : V → M := fun p => G.edgeChart e (K b (edgeTurn b p))
  have himage : ∀ S, (G.splitPiece hK hv k hk).halfEdgeImage (j, b) S =
      G.constituentChart v '' (nodeTurn j '' S) ∪ g '' S := fun S => by
    rw [(halfEdgeImage_splitPiece hK hv hk j S).1]
    simp only [pieceEdge, hcut, if_true, image_image, comp_apply, g]
    rfl
  have hhair : hairpin ⊆ slab := fun p hp => (hairpin_subset_leafRegion hp).1
  have hslab : ∀ {p}, p ∈ slab → K b (edgeTurn b p) ∈ edgeRegion := fun hp =>
    hK.mapsTo _ (.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ hp⟩))
  rw [himage] at hcore
  refine ⟨?_, fun z => ?_⟩
  · rw [show coreCircle (ψ ∘ ρ) = ψ '' coreCircle ρ from range_comp ψ fun z : Circle => ρ (z, 0),
      halfEdgeImage_nodeEnd hv j hairpin, hcore, image_union,
      ((hfixC v).mono (nodeTurn_image_subset hhair hv j)).image_eq, image_id]
    congr 1
    rw [← hlong b]
    simp only [g, image_image]
    refine image_congr fun p hp => hmodel _ (hslab (hhair hp)) ?_
    exact coreCircle_subset_range ρ (hcore.symm ▸ .inr (mem_image_of_mem g hp))
  obtain ⟨W, hWo, hWh, hWp⟩ := hW b
  have hg : Continuous g := by
    obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear b
    exact (continuousOn_univ.1 (G.edgeChart_isPositiveEmbeddingOn e).2.1.continuousOn).comp
      ((continuousOn_univ.1 (hK.isPositiveEmbeddingOn b).2.1.continuousOn).comp
        (hL ▸ L.continuous))
  have hcomp : IsCompact (g '' (framingPlane \ W)) := (isCompact_framingPlane.diff hWo).image hg
  have hx : ρ (z, 0) ∉ g '' (framingPlane \ W) := by
    rintro ⟨p, ⟨hp, hpW⟩, he⟩
    refine hpW (hWh (mem_hairpin_of_edgeChart (G := G.splitPiece hK hv k hk) (i := (j, b)) hp ?_))
    have hm : g p ∈ (G.splitPiece hK hv k hk).halfEdgeImage (j, b) hairpin := by
      rw [himage, ← hcore, he]
      exact ⟨z, rfl⟩
    have he' : (G.splitPiece hK hv k hk).edgeChart j (edgeTurn b p) = g p := by
      show G.pieceEdge K (G.nodeEnd hv j) (edgeTurn b p) = _
      simp only [pieceEdge, hcut, if_true]
      rfl
    exact he'.symm ▸ hm
  have ht : Tendsto (fun t : ℝ => ρ (z, (t : ℂ))) (𝓝 0) (𝓝 (ρ (z, 0))) := by
    simpa [Function.comp_def] using (hρ.comp
      (continuous_const.prodMk Complex.continuous_ofReal (f := fun _ : ℝ => z))).tendsto 0
  filter_upwards [ht.eventually (hcomp.isClosed.isOpen_compl.mem_nhds hx),
    Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t hC htI
  have hm := hplane z t htI
  rw [himage] at hm
  rw [halfEdgeImage_nodeEnd hv j framingPlane]
  rcases hm with hm | ⟨p, hp, he⟩
  · refine .inl ?_
    rw [hfixC v (nodeTurn_image_subset (fun _ hp => hp.1) hv j hm)]
    exact hm
  · refine .inr ?_
    rw [← he, hmodel _ (hslab hp.1) ⟨(z, (t : ℂ)), he.symm⟩]
    exact mem_image_of_mem _ (hWp p ⟨by_contra fun hn => hC ⟨p, ⟨hp, hn⟩, he⟩, hp⟩)

omit [T2Space M] in
/-- The components of the links of the pieces are the short ones, one at each end to be cut, and
one for each component of the clasper. -/
theorem IsAllowable.exists_numbering (ha : G.IsAllowable) :
    ∃ pos : Fin G.numEdges × Bool → ({v // G.kind v = .node} × Fin 3) × Bool,
      (∀ (s : {p : {v // G.kind v = .node} × Fin 3 // G.IsCutEnd (G.nodeEnd p.1.2 p.2)}) i,
        (s.1, !(G.nodeEnd s.1.1.2 s.1.2).2) ≠ pos i) ∧
      Bijective (Sum.elim
        (fun s : {p : {v // G.kind v = .node} × Fin 3 // G.IsCutEnd (G.nodeEnd p.1.2 p.2)} =>
          (s.1, !(G.nodeEnd s.1.1.2 s.1.2).2)) pos) ∧
      (∀ i, ((G.nodeEnd (pos i).1.1.2 (pos i).1.2).1, (pos i).2) = i) ∧
      ∀ i, (pos i).2 = (G.nodeEnd (pos i).1.1.2 (pos i).1.2).2 ∨
        ¬ G.IsCutEnd (G.nodeEnd (pos i).1.1.2 (pos i).1.2) := by
  classical
  have hlongIndex : ∀ i, ∃ x : ({v // G.kind v = .node} × Fin 3) × Bool,
      ((G.nodeEnd x.1.1.2 x.1.2).1, x.2) = i ∧
        (x.2 = (G.nodeEnd x.1.1.2 x.1.2).2 ∨ ¬ G.IsCutEnd (G.nodeEnd x.1.1.2 x.1.2)) := fun i => by
    by_cases hi : G.kind (G.attach i).1 = .node
    · obtain ⟨j, hj⟩ := exists_nodeEnd hi
      exact ⟨((⟨_, hi⟩, j), i.2), Prod.ext (congrArg Prod.fst hj :) rfl,
        .inl (congrArg Prod.snd hj :).symm⟩
    · have hf := (ha.node_or_node i).resolve_left hi
      obtain ⟨j, hj⟩ := exists_nodeEnd hf
      refine ⟨((⟨_, hf⟩, j), i.2), Prod.ext (congrArg Prod.fst hj :) rfl, .inr fun hcut => hi ?_⟩
      change G.kind (G.attach (G.farEnd (G.nodeEnd hf j))).1 = .node at hcut
      rwa [hj, farEnd_farEnd] at hcut
  choose pos hpos hposlong using hlongIndex
  let Short := {p : {v // G.kind v = .node} × Fin 3 // G.IsCutEnd (G.nodeEnd p.1.2 p.2)}
  let short : Short → ({v // G.kind v = .node} × Fin 3) × Bool :=
    fun s => (s.1, !(G.nodeEnd s.1.1.2 s.1.2).2)
  let F : Short ⊕ (Fin G.numEdges × Bool) → ({v // G.kind v = .node} × Fin 3) × Bool :=
    Sum.elim short pos
  have hne : ∀ s i, short s ≠ pos i := fun s i e => by
    rcases hposlong i with h | h <;> rw [← e] at h
    · simp [short] at h
    · exact h s.2
  have hF : Bijective F := by
    refine ⟨Injective.sumElim (fun s s' e => Subtype.ext (congrArg Prod.fst e :))
      (fun i l e => by rw [← hpos i, ← hpos l, e]) hne, fun ⟨⟨v, j⟩, c⟩ => ?_⟩
    by_cases hs : c = !(G.nodeEnd v.2 j).2 ∧ G.IsCutEnd (G.nodeEnd v.2 j)
    · exact ⟨.inl ⟨(v, j), hs.2⟩, Prod.ext rfl hs.1.symm⟩
    refine ⟨.inr ((G.nodeEnd v.2 j).1, c), ?_⟩
    show pos _ = _
    have h1 := hpos ((G.nodeEnd v.2 j).1, c)
    have h2 := hposlong ((G.nodeEnd v.2 j).1, c)
    revert h1 h2
    generalize pos ((G.nodeEnd v.2 j).1, c) = x
    obtain ⟨⟨w, l⟩, d⟩ := x
    intro h1 h2
    obtain ⟨he, rfl⟩ := Prod.mk.inj h1
    rcases eq_or_eq_farEnd (G := G) (i := G.nodeEnd v.2 j) (k := G.nodeEnd w.2 l) he with e | e
    · obtain ⟨rfl, rfl⟩ := nodeEnd_injective₂ e
      rfl
    · exfalso
      have hn : G.IsCutEnd (G.nodeEnd v.2 j) := by
        show G.kind (G.attach (G.farEnd (G.nodeEnd v.2 j))).1 = .node
        rw [← e]; exact kind_attach_nodeEnd w.2 l
      have hn' : G.IsCutEnd (G.nodeEnd w.2 l) := by
        show G.kind (G.attach (G.farEnd (G.nodeEnd w.2 l))).1 = .node
        rw [e, farEnd_farEnd]; exact kind_attach_nodeEnd v.2 j
      exact hs ⟨(h2.resolve_right (not_not_intro hn')).trans (congrArg Prod.snd e :), hn⟩
  exact ⟨pos, hne, hF, hpos, hposlong⟩

/-- The surgery of a clasper is surgery on tubes of the links of the pieces left by cutting all
edges between nodes, under the hypotheses on a surgery in one edge. -/
theorem exists_pieceLink (hK : IsEdgeCut K)
    (hφ : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    {B : Set V} (hB : IsCompact B) (hBE : B ⊆ edgeRegion)
    (hBJ : ∀ b, Disjoint B (edgeTurn b '' joint))
    (hout : ∀ p ∉ B, φ p = p) (hτB : ∀ b, range (τ b) ⊆ B)
    (hτc : ∀ b, coreCircle (τ b) =
      K b '' (leafPlace b '' hairpin ∪ edgeTurn (!b) '' hairpin))
    (hτp : ∀ b z (t : ℝ), τ b (z, (t : ℂ)) ∈
      K b '' (leafPlace b '' framingPlane ∪ edgeTurn (!b) '' framingPlane))
    (hlong : ∀ b, φ '' (K b '' (edgeTurn b '' hairpin)) = edgeTurn b '' hairpin)
    (hW : ∀ b, ∃ W : Set V, IsOpen W ∧ hairpin ⊆ W ∧ ∀ p ∈ W ∩ framingPlane,
      φ (K b (edgeTurn b p)) ∈ edgeTurn b '' framingPlane)
    (ha : G.IsAllowable) (hN : G.IsSurgery o') :
    ∃ R : ({v // G.kind v = .node} × Fin 3) × Bool → Circle × ℂ → M,
      IsFramedSurgery o o' R ∧
      ∀ v, (G.splitPiece hK v.2 _ (ha.isPieceKind_leaf v.2)).IsSurgeryLink
        fun x => R ((v, x.1), x.2) := by
  classical
  obtain ⟨τG, hτG, hsurg⟩ := hN
  let P : {v // G.kind v = .node} → GraphClasper o :=
    fun v => G.splitPiece hK v.2 _ (ha.isPieceKind_leaf v.2)
  choose ρ₀ hρ₀ using fun v => (P v).exists_isSurgeryLink
  let ρ : ({v // G.kind v = .node} × Fin 3) × Bool → Circle × ℂ → M :=
    fun x => ρ₀ x.1.1 (x.1.2, x.2)
  have hρd : Pairwise fun x y => Disjoint (range (ρ x)) (range (ρ y)) := by
    rintro ⟨⟨v, j⟩, c⟩ ⟨⟨w, l⟩, d⟩ hxy
    by_cases hvw : v = w
    · subst hvw
      exact (hρ₀ v).1.disjoint fun e => hxy (by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl)
    · exact (disjoint_splitPiece hK v.2 _ w.2 (fun h => hvw (Subtype.ext h)) _
        fun _ _ _ => ⟨rfl, rfl⟩).mono (((hρ₀ v).2 _).1.trans interior_subset)
          (((hρ₀ w).2 _).1.trans interior_subset)
  let CutEdge := {e : Fin G.numEdges // ∀ b, G.kind (G.attach (e, b)).1 = .node}
  let Short := {p : {v // G.kind v = .node} × Fin 3 // G.IsCutEnd (G.nodeEnd p.1.2 p.2)}
  let Ef : Short → CutEdge × Bool := fun s =>
    (⟨(G.nodeEnd s.1.1.2 s.1.2).1, fun _ => s.2.node_of_fst_eq rfl⟩, (G.nodeEnd s.1.1.2 s.1.2).2)
  have hEf : Bijective Ef := by
    refine ⟨fun s s' e => Subtype.ext (Prod.ext_iff.2 (nodeEnd_injective₂
      (Prod.ext (congrArg (fun x : CutEdge × Bool => x.1.1) e)
        (congrArg (fun x : CutEdge × Bool => x.2) e)))), fun ⟨⟨e, he⟩, b⟩ => ?_⟩
    obtain ⟨j, hj⟩ := exists_nodeEnd (he b)
    have hc : G.IsCutEnd (G.nodeEnd (he b) j) := by rw [hj]; exact he _
    exact ⟨⟨(⟨_, he b⟩, j), hc⟩, Prod.ext (Subtype.ext (congrArg Prod.fst hj :))
      (congrArg Prod.snd hj :)⟩
  obtain ⟨σ₀, ψ, hgl, hψ, hψout⟩ := IsPositiveEmbeddingOn.exists_gluing_family (o := o)
    (g := fun e : CutEdge => G.edgeChart e.1) (fun e => G.edgeChart_isPositiveEmbeddingOn e.1)
    (fun e f hef => (G.edges_disjoint fun h => hef (Subtype.ext h)).mono (image_mono hBE)
      (image_mono hBE)) hφ hB hτB hout
  have hfixC : ∀ u, EqOn ψ id (G.constituentChart u '' (G.kind u).region) := fun u y hy =>
    hψout y fun e hm => by
      obtain ⟨r, hr, rfl⟩ := hm
      obtain ⟨-, b, -, hb, -⟩ := exists_joint_of_mem hy (hBE hr)
      exact disjoint_left.1 (hBJ b) hr hb
  have hfixE : ∀ f, (∃ b, G.kind (G.attach (f, b)).1 ≠ .node) →
      EqOn ψ id (G.edgeChart f '' edgeRegion) := fun f ⟨b, hb⟩ y hy => hψout y fun e hm =>
    disjoint_left.1 (G.edges_disjoint (i := f) fun h => hb (h ▸ e.2 b)) hy (image_mono hBE hm)
  -- the short components
  let short : Short → ({v // G.kind v = .node} × Fin 3) × Bool :=
    fun s => (s.1, !(G.nodeEnd s.1.1.2 s.1.2).2)
  have hshortImage : ∀ (s : Short) (S : Set V), (P s.1.1).halfEdgeImage (s.1.2, (short s).2) S =
      G.edgeChart (Ef s).1.1 '' (K (Ef s).2 ''
        (leafPlace (Ef s).2 '' S ∪ edgeTurn (!(Ef s).2) '' S)) := fun s S => by
    refine (halfEdgeImage_splitPiece hK s.1.1.2 (ha.isPieceKind_leaf _) s.1.2 S).2.trans ?_
    simp only [pieceLeaf, pieceEdge, s.2, if_true, image_union, image_image, comp_apply]
    rfl
  have hTc : ∀ s, coreCircle (G.edgeChart (Ef s).1.1 ∘ τ (Ef s).2) = coreCircle (ρ (short s)) :=
    fun s => by
      rw [show coreCircle (G.edgeChart (Ef s).1.1 ∘ τ (Ef s).2) =
          G.edgeChart (Ef s).1.1 '' coreCircle (τ (Ef s).2) from
            range_comp (G.edgeChart (Ef s).1.1) fun z : Circle => τ (Ef s).2 (z, 0),
        hτc, ((hρ₀ s.1.1).2 (s.1.2, (short s).2)).2.1, hshortImage]
  obtain ⟨τs, σs, h₁, hτs, hτsc, hline⟩ := (hgl.reindex (Equiv.ofBijective Ef hEf)).exists_thin
    (W := fun s => range (ρ (short s)))
    (fun s => ((hρ₀ s.1.1).1.tube (s.1.2, (short s).2)).isOpenEmbedding.isOpen_range)
    fun s => (hTc s).subset.trans (coreCircle_subset_range _)
  obtain ⟨pos, hne, hF, hpos, hposlong⟩ := ha.exists_numbering
  let F : Short ⊕ (Fin G.numEdges × Bool) → ({v // G.kind v = .node} × Fin 3) × Bool :=
    Sum.elim short pos
  let R : ({v // G.kind v = .node} × Fin 3) × Bool → Circle × ℂ → M :=
    Sum.elim τs (fun i => ρ (pos i)) ∘ (Equiv.ofBijective F hF).symm
  have hR : ∀ y, R (F y) = Sum.elim τs (fun i => ρ (pos i)) y := fun y =>
    congrArg _ ((Equiv.ofBijective F hF).symm_apply_apply y)
  have hRprops : ∀ x : ({v // G.kind v = .node} × Fin 3) × Bool,
      IsOrientedTube o (coreCircle (R x)) (R x) ∧ range (R x) ⊆ range (ρ x) ∧
      coreCircle (R x) = (P x.1.1).halfEdgeImage (x.1.2, x.2) hairpin ∧
      ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1,
        R x (z, (t : ℂ)) ∈ (P x.1.1).halfEdgeImage (x.1.2, x.2) framingPlane := by
    intro x
    obtain ⟨s | i, rfl⟩ := hF.2 x <;> rw [hR]
    · refine ⟨h₁.link.tube s, (hτs s).trans inter_subset_left,
        (hτsc s).trans ((hTc s).trans ((hρ₀ s.1.1).2 (s.1.2, (short s).2)).2.1), fun z t _ => ?_⟩
      obtain ⟨t', ht'⟩ := hline s z t
      show τs s (z, (t : ℂ)) ∈ (P s.1.1).halfEdgeImage (s.1.2, (short s).2) framingPlane
      rw [ht', hshortImage]
      exact mem_image_of_mem _ (hτp _ z t')
    · exact ⟨(hρ₀ _).1.tube _, subset_rfl, ((hρ₀ _).2 _).2.1, ((hρ₀ _).2 _).2.2⟩
  have hlinkR : IsFramedLinkTubes o R :=
    ⟨fun x => (hRprops x).1, fun x y hxy => (hρd hxy).mono (hRprops x).2.1 (hRprops y).2.1,
      inferInstance⟩
  have hsum : IsFramedLinkTubes o (Sum.elim τs fun i => ρ (pos i)) := by
    rw [← show R ∘ F = Sum.elim τs fun i => ρ (pos i) from funext hR]
    exact ⟨fun y => hlinkR.tube (F y), fun y y' hy => hlinkR.disjoint (hF.1.ne hy),
      Finite.of_injective F hF.1⟩
  -- the long components are carried to those of the clasper
  have hsub : ∀ i, range (ρ (pos i)) ⊆ (⋃ s, coreCircle (τs s))ᶜ := fun i y hy hm => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hρd (hne s i)) ((hτs s) (coreCircle_subset_range _ hs)).1 hy
  have hmodel : ∀ i (e : CutEdge), ∀ q ∈ edgeRegion, G.edgeChart e.1 q ∈ range (ρ (pos i)) →
      ψ (G.edgeChart e.1 q) = G.edgeChart e.1 (φ q) := fun i e q hq hy => by
    refine hψ e q (fun b hm => hsub i hy (mem_iUnion.2 ?_)) fun f hf hm => ?_
    · obtain ⟨s, hs⟩ := hEf.2 (e, b)
      refine ⟨s, ?_⟩
      rw [hτsc]
      show _ ∈ coreCircle (G.edgeChart (Ef s).1.1 ∘ τ (Ef s).2)
      rw [hs]
      obtain ⟨z, rfl⟩ := hm
      exact ⟨z, rfl⟩
    · exact disjoint_left.1 (G.edges_disjoint fun h => hf (Subtype.ext h)) (image_mono hBE hm)
        (mem_image_of_mem _ hq)
  have hlk : IsFramedLinkTubes o fun i => ψ ∘ ρ (pos i) :=
    ⟨fun i => (hsum.tube (.inr i)).comp_of_subset (hsub i) h₁.injOn
        (fun _ hp => h₁.isLocalDiffeomorphAt hp) fun _ hp => h₁.preservesOrientationAt hp,
      fun i l hil => by
        simp only [range_comp]
        exact Disjoint.image (hsum.disjoint (Sum.inr_injective.ne hil)) h₁.injOn (hsub i) (hsub l),
      inferInstance⟩
  have hcarried : ∀ i, coreCircle (ψ ∘ ρ (pos i)) = G.halfEdgeImage i hairpin ∧
      ∀ z, ∀ᶠ t : ℝ in 𝓝 0, ψ (ρ (pos i) (z, (t : ℂ))) ∈ G.halfEdgeImage i framingPlane := by
    intro i
    have h1 := hpos i
    have h2 := hposlong i
    have h3 := hmodel i
    revert h1 h2 h3
    generalize pos i = x
    obtain ⟨⟨v, j⟩, c⟩ := x
    intro h1 h2 h3
    obtain rfl := h1
    by_cases hcut : G.IsCutEnd (G.nodeEnd v.2 j)
    · obtain rfl : c = (G.nodeEnd v.2 j).2 := h2.resolve_right (not_not_intro hcut)
      exact piece_component_of_cut hK j hcut hfixC hlong hW
        ((hρ₀ v).1.tube (j, (G.nodeEnd v.2 j).2)).isOpenEmbedding.continuous
        ((hρ₀ v).2 (j, (G.nodeEnd v.2 j).2)).2.1 ((hρ₀ v).2 (j, (G.nodeEnd v.2 j).2)).2.2
        (h3 ⟨_, fun _ => hcut.node_of_fst_eq rfl⟩)
    · have hh := piece_component_of_not_cut hK ha (hk := ha.isPieceKind_leaf v.2) j c hcut hfixC
        hfixE (S := hairpin) hairpin_subset_leafRegion
      have hp := piece_component_of_not_cut hK ha (hk := ha.isPieceKind_leaf v.2) j c hcut hfixC
        hfixE (S := framingPlane) framingPlane_subset_leafRegion
      refine ⟨?_, fun z => ?_⟩
      · rw [show coreCircle (ψ ∘ ρ ((v, j), c)) = ψ '' coreCircle (ρ ((v, j), c)) from
          range_comp ψ fun z : Circle => ρ ((v, j), c) (z, 0)]
        refine (congrArg (ψ '' ·) (((hρ₀ v).2 (j, c)).2.1.trans hh.1)).trans ?_
        rw [hh.2.image_eq, image_id]
      · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
        have hm := hp.1.subset (((hρ₀ v).2 (j, c)).2.2 z t ht)
        show ψ (ρ₀ v (j, c) (z, (t : ℂ))) ∈ _
        rw [hp.2 hm]
        exact hm
  obtain ⟨σ₂, φ₂, h₂⟩ := (hτG.isFramedSurgery_iff_of_plane hlk (fun i => (hcarried i).1)
    fun i => (hcarried i).2).1 hsurg
  have hsurgR : IsFramedSurgery o o' R :=
    IsFramedSurgery.reindex ⟨_, _, h₁.combine hsum h₂⟩ (Equiv.ofBijective F hF).symm
  refine ⟨R, hsurgR, fun v => ⟨⟨fun x => hlinkR.tube ((v, x.1), x.2),
    fun x y hxy => hlinkR.disjoint (i := ((v, x.1), x.2)) (j := ((v, y.1), y.2)) fun e =>
      hxy (Prod.ext (congrArg (fun z => z.1.2) e :) (congrArg Prod.snd e :)),
    inferInstanceAs (Finite (Fin 3 × Bool))⟩, fun x => ?_⟩⟩
  exact ⟨((hRprops ((v, x.1), x.2)).2.1).trans ((hρ₀ v).2 x).1, (hRprops ((v, x.1), x.2)).2.2.1,
    (hRprops ((v, x.1), x.2)).2.2.2⟩

omit [T2Space M] in
/-- In a proper family of pieces one piece has a new end facing a piece outside the family; made
a disk-leaf it gives a piece disjoint from the others with the same link. -/
theorem exists_diskLeafPiece (hK : IsEdgeCut K) (hc : G.IsConnected) (ha : G.IsAllowable)
    {S : Set {v // G.kind v = .node}} (hS : S.Nonempty) (hS' : S ≠ univ) :
    ∃ v ∈ S, ∃ (k : Fin 3 → Constituent) (hk : G.IsPieceKind v.2 k),
      (G.splitPiece hK v.2 k hk).IsAdmissible ∧
      (G.splitPiece hK v.2 _ (ha.isPieceKind_leaf v.2)).region ⊆
        (G.splitPiece hK v.2 k hk).region ∧
      ∀ w ∈ S, w ≠ v → Disjoint (G.splitPiece hK v.2 k hk).region
        (G.splitPiece hK w.2 _ (ha.isPieceKind_leaf w.2)).region := by
  obtain ⟨v, hv, j₀, w, hw, hfar⟩ := exists_node_leaving hc hS hS'
  have hwv : w ≠ v := fun e => hw (e ▸ hv)
  have hcut : G.IsCutEnd (G.nodeEnd v.2 j₀) := by rw [IsCutEnd, hfar]; exact w.2
  let k : Fin 3 → Constituent := fun j => if j = j₀ then .diskLeaf else .leaf
  have hends : ∀ (u : {v // G.kind v = .node}) l,
      (G.nodeEnd v.2 j₀).1 = (G.nodeEnd u.2 l).1 → u = v ∧ l = j₀ ∨ u = w := fun u l he => by
    rcases eq_or_eq_farEnd (G := G) (i := G.nodeEnd v.2 j₀) (k := G.nodeEnd u.2 l) he.symm
      with e | e
    · exact .inl (nodeEnd_injective₂ e)
    · refine .inr (Subtype.ext ?_)
      rw [← hfar, ← e, attach_nodeEnd]
  have hk : G.IsPieceKind v.2 k := fun j => by
    by_cases hj : j = j₀
    · subst hj
      refine ⟨⟨by simp [k], fun hn => absurd hcut hn⟩, fun l hne he => ?_⟩
      rcases hends v l he with ⟨-, h⟩ | h
      exacts [absurd h.symm hne, absurd h.symm hwv]
    · rw [show k j = .leaf from if_neg hj]
      exact ⟨((ha.isPieceKind_leaf v.2) j).1, fun _ _ _ => rfl⟩
  refine ⟨v, hv, k, hk, splitPiece_isAdmissible hK v.2 hk (j := j₀) (by simp [k]),
    union_subset_union_left _ (iUnion_mono fun u => ?_), fun u hu huv =>
      disjoint_splitPiece hK v.2 hk u.2 (fun e => huv (Subtype.ext e).symm)
        (ha.isPieceKind_leaf _) fun j l he => ⟨?_, rfl⟩⟩
  · change Fin 4 at u
    cases u using Fin.cases with
    | zero => exact subset_rfl
    | succ j =>
      refine image_mono (show Constituent.leaf.region ⊆ (k j).region from ?_)
      by_cases hj : j = j₀ <;> simp only [k, hj, if_true, if_false]
      exacts [inter_subset_left, subset_rfl]
  · by_cases hj : j = j₀
    · subst hj
      rcases hends u l he with ⟨h, -⟩ | h
      exacts [absurd h huv, absurd (h ▸ hu) hw]
    · simp [k, hj]

/-- If surgery in space on the short components of a cut edge gives space back by a map supported
in the edge which carries the long components to those of the edge, with their planes, then the
pieces left by cutting all edges between nodes have the same surgery as the clasper, and in each
proper family of pieces one piece has a new end that may be a disk-leaf. -/
theorem exists_split_of_model (hK : IsEdgeCut K)
    (hφ : IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) τ σ φ)
    {B : Set V} (hB : IsCompact B) (hBE : B ⊆ edgeRegion)
    (hBJ : ∀ b, Disjoint B (edgeTurn b '' joint))
    (hout : ∀ p ∉ B, φ p = p) (hτB : ∀ b, range (τ b) ⊆ B)
    (hτc : ∀ b, coreCircle (τ b) =
      K b '' (leafPlace b '' hairpin ∪ edgeTurn (!b) '' hairpin))
    (hτp : ∀ b z (t : ℝ), τ b (z, (t : ℂ)) ∈
      K b '' (leafPlace b '' framingPlane ∪ edgeTurn (!b) '' framingPlane))
    (hlong : ∀ b, φ '' (K b '' (edgeTurn b '' hairpin)) = edgeTurn b '' hairpin)
    (hW : ∀ b, ∃ W : Set V, IsOpen W ∧ hairpin ⊆ W ∧ ∀ p ∈ W ∩ framingPlane,
      φ (K b (edgeTurn b p)) ∈ edgeTurn b '' framingPlane)
    (hc : G.IsConnected) (ha : G.IsAllowable) (hN : G.IsSurgery o') :
    ∃ (P : Fin G.numNodes → GraphClasper o)
      (ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M),
      (∀ i, (P i).IsConnected ∧ (P i).IsAllowable ∧ (P i).numNodes = 1 ∧
        (P i).IsSurgeryLink (ρ i)) ∧
      (Pairwise fun i j => Disjoint (P i).region (P j).region) ∧
      IsFramedSurgery o o' (fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2) ∧
      ∀ T : Finset (Fin G.numNodes), T ≠ Finset.univ → T.Nonempty →
        ∃ i ∈ T, ∃ (Q : GraphClasper o) (e : Fin Q.numEdges × Bool ≃ Fin (P i).numEdges × Bool),
          Q.IsTree ∧ Q.numNodes = 1 ∧ Q.IsAdmissible ∧ Q.IsSurgeryLink (ρ i ∘ e) ∧
          ∀ j ∈ T, j ≠ i → Disjoint Q.region (P j).region := by
  obtain ⟨R, hR, hlink⟩ := exists_pieceLink hK hφ hB hBE hBJ hout hτB hτc hτp hlong hW ha hN
  let ν : Fin G.numNodes ≃ {v // G.kind v = .node} := (Finite.equivFin _).symm
  refine ⟨fun a => G.splitPiece hK (ν a).2 _ (ha.isPieceKind_leaf _),
    fun a x => R ((ν a, x.1), x.2),
    fun a => ⟨(splitPiece_isTree hK _ _).1, splitPiece_isAllowable hK _ _ fun _ => rfl,
      splitPiece_numNodes hK _ _, hlink (ν a)⟩,
    fun a b hab => disjoint_splitPiece hK _ _ (ν b).2
      (fun h => hab (ν.injective (Subtype.ext h))) _ fun _ _ _ => ⟨rfl, rfl⟩,
    hR.reindex (κ := Σ _ : Fin G.numNodes, Fin 3 × Bool)
        ⟨fun c => ((ν c.1, c.2.1), c.2.2), fun x => ⟨ν.symm x.1.1, (x.1.2, x.2)⟩,
      fun c => by
        obtain ⟨a, j, b⟩ := c
        simp,
      fun x => by simp⟩, fun T hT hne => ?_⟩
  obtain ⟨v, ⟨a, haT, rfl⟩, k, hk, hadm, hsub, hdis⟩ := exists_diskLeafPiece hK hc ha
    (S := ν '' T) (Set.Nonempty.image _ hne) fun h => hT (Finset.eq_univ_iff_forall.2 fun b => by
      obtain ⟨b', hb', e⟩ := h.ge (mem_univ (ν b))
      exact ν.injective e ▸ hb')
  refine ⟨a, haT, G.splitPiece hK (ν a).2 k hk, Equiv.refl _, splitPiece_isTree hK _ _,
    splitPiece_numNodes hK _ _, hadm, ⟨(hlink (ν a)).1, fun x => ?_⟩,
    fun b hb hba => hdis _ ⟨b, hb, rfl⟩ (ν.injective.ne hba)⟩
  obtain ⟨hr, hc', hp⟩ := (hlink (ν a)).2 x
  exact ⟨hr.trans (interior_mono hsub), hc'.trans (halfEdgeImage_congr hK _ _ hk x hairpin),
    fun z t ht => halfEdgeImage_congr hK _ _ hk x framingPlane ▸ hp z t ht⟩

end GraphClasper

end Canon
