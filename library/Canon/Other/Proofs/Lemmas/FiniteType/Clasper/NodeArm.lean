import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ArmChart
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Split
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PoincareStar.Longitudes

/-!
# The boxes along the arms of a clasper with one node

In a clasper of one node whose three edges run to leaves the glued chart at the node's end of an
edge is an embedding of a box, which holds the disc of the oval of that end. Of the associated
link the box meets only that oval, the oval of the leaf and, near the node, the other two ovals of
the node.

## Main definitions

* `Canon.GraphClasper.IsThreeArmed`: claspers of one node with three arms to leaves.

## Main results

* `Canon.GraphClasper.IsThreeArmed.isOpenEmbedding_arm`
* `Canon.GraphClasper.IsThreeArmed.mem_component_iff_node`,
  `Canon.GraphClasper.IsThreeArmed.mem_component_iff_leaf`,
  `Canon.GraphClasper.IsThreeArmed.exists_of_mem_component`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)
open PoincareStar (planeSide ovalSq mem_oval_iff)

/-- The box about the oval at the node's end of an edge. -/
def Clasper.armBox : Set V := {p | -3 < p 0 ∧ p 0 < 13 ∧ |p 1| < 2 ∧ |p 2| < 2}

theorem Clasper.isOpen_armBox : IsOpen armBox := by
  have c := fun i : Fin 3 => (UnknotTube.contDiff_coord i).continuous
  exact (isOpen_lt continuous_const (c 0)).inter ((isOpen_lt (c 0) continuous_const).inter
    ((isOpen_lt (c 1).abs continuous_const).inter (isOpen_lt (c 2).abs continuous_const)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace GraphClasper

/-- The node `v` is the only one, and its three edges, at their ends `a`, run to leaves. -/
structure IsThreeArmed (G : GraphClasper o) (v : Fin G.numConstituents)
    (a : Fin 3 → Fin G.numEdges × Bool) : Prop where
  kind_node : G.kind v = .node
  attach_fst : ∀ j, (G.attach (a j)).1 = v
  nearChart_eq : ∀ j p, G.nearChart (a j) p = G.constituentChart v (nodeTurn j p)
  kind_leaf : ∀ j, G.kind (G.attach (G.farEnd (a j))).1 = .leaf
  cover : ∀ i, ∃ j, i = a j ∨ i = G.farEnd (a j)
  edge_injective : Injective fun j => (a j).1

namespace IsThreeArmed

variable {G : GraphClasper o} {v : Fin G.numConstituents} {a : Fin 3 → Fin G.numEdges × Bool}
  (h : G.IsThreeArmed v a)
include h

theorem attach_ne (j : Fin 3) :
    (G.attach ((a j).1, false)).1 ≠ (G.attach ((a j).1, true)).1 := fun e => by
  have hne : (G.attach (a j)).1 ≠ (G.attach (G.farEnd (a j))).1 := fun e' => by
    have := h.kind_leaf j
    rw [← e', h.attach_fst, h.kind_node] at this
    exact Constituent.noConfusion this
  revert hne e
  unfold farEnd
  rcases a j with ⟨f, _ | _⟩ <;> intro e hne
  exacts [hne e, hne e.symm]

/-- An end whose constituent is the node is one of the three. -/
theorem exists_eq_of_attach {i : Fin G.numEdges × Bool} (hi : (G.attach i).1 = v) :
    ∃ l, i = a l := by
  obtain ⟨l, rfl | rfl⟩ := h.cover i
  · exact ⟨l, rfl⟩
  · have := (h.kind_leaf l).symm.trans ((congrArg G.kind hi).trans h.kind_node)
    exact Constituent.noConfusion this

/-- A point of the box, in the coordinates of the edge, and the chart there. -/
theorem halfChart_eq (j : Fin 3) {p : V} (hp : p ∈ armBox) :
    edgeTurn (a j).2 (joinMap (G.reversal (a j)) p) ∈ G.armDomain (a j).1 ∧
      G.halfChart (a j) p =
        G.armChart (a j).1 (edgeTurn (a j).2 (joinMap (G.reversal (a j)) p)) := by
  have hne : G.kind (G.attach (a j)).1 ≠ .leaf := by
    rw [h.attach_fst, h.kind_node]; exact Constituent.noConfusion
  obtain ⟨h0, h0', h1, h2⟩ := hp
  unfold halfChart farChart
  generalize a j = i at hne ⊢
  obtain ⟨f, b⟩ := i
  set r := G.reversal (f, b) with hr
  set x := edgeTurn b (joinMap r p) with hx
  have ec : endCoord r b x = p := endCoord_edgeTurn_joinMap r b p
  have e0 : endCoord true b x 0 = p 0 := by rw [← (endCoord_coords r b x).1, ec]
  have hn : endCoord true (!b) x 0 = 20 - p 0 := by rw [endCoord_not true true b x, e0]
  have hd : x ∈ G.armDomain f := by
    refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
    · rw [abs_lt]; cases b <;> simp [hx, edgeTurn, joinMap] <;> constructor <;> linarith
    · cases b <;> rcases Bool.eq_false_or_eq_true r with hr' | hr' <;>
        simp [hx, edgeTurn, joinMap, hr', h1, h2]
    · cases b <;> rcases Bool.eq_false_or_eq_true r with hr' | hr' <;>
        simp [hx, edgeTurn, joinMap, hr', h1, h2]
    · obtain rfl : c = !b := by
        cases b <;> cases c <;> first | rfl | exact absurd hc hne
      rw [hn]
      nlinarith [sq_nonneg (endCoord true (!b) x 1)]
  refine ⟨hd, ?_⟩
  split_ifs with h5
  · rw [armChart_eq_near hd (b := b) (by linarith), ← hr, ec]
  · refine (armChart_eq_edge hd fun c => ?_).symm
    cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true] at hn <;> linarith

/-- The glued chart on the box is an open embedding. -/
theorem isOpenEmbedding_arm (j : Fin 3) :
    IsOpenEmbedding (armBox.domRestrict (G.halfChart (a j))) := by
  have hv := h.attach_ne j
  have hpush : IsOpenPush (standardOrientation 3) o (G.armDomain (a j).1) (G.armChart (a j).1) :=
    ⟨G.isOpen_armDomain _, armChart_injOn hv, fun x hx => isLocalDiffeomorphAt_armChart hv hx,
      fun x hx => (armChart_smooth hx).2⟩
  have hc : Continuous fun p : V => edgeTurn (a j).2 (joinMap (G.reversal (a j)) p) := by
    obtain ⟨L, hL, -⟩ := exists_edgeTurn_linear (a j).2
    exact hL ▸ L.continuous.comp (continuous_joinMap _)
  let Φ : V ≃ₜ V :=
    { toFun := fun p => edgeTurn (a j).2 (joinMap (G.reversal (a j)) p)
      invFun := endCoord (G.reversal (a j)) (a j).2
      left_inv := endCoord_edgeTurn_joinMap _ _
      right_inv := edgeTurn_joinMap_endCoord _ _
      continuous_toFun := hc
      continuous_invFun := by
        obtain ⟨L, -, hL, -⟩ := exists_endCoord_affine (G.reversal (a j)) (a j).2
        exact hL.continuous }
  let f : armBox → G.armDomain (a j).1 := fun p => ⟨Φ p, (h.halfChart_eq j p.2).1⟩
  have hf : IsOpenEmbedding f :=
    IsOpenEmbedding.of_comp _ (G.isOpen_armDomain _).isOpenEmbedding_subtypeVal
      (Φ.isOpenEmbedding.comp isOpen_armBox.isOpenEmbedding_subtypeVal)
  rw [show armBox.domRestrict (G.halfChart (a j)) =
    (G.armDomain (a j).1).domRestrict (G.armChart (a j).1) ∘ f from
      funext fun p => (h.halfChart_eq j p.2).2]
  exact hpush.isOpenEmbedding.comp hf

theorem injOn_arm (j : Fin 3) : InjOn (G.halfChart (a j)) armBox := fun p hp q hq e =>
  congrArg Subtype.val ((h.isOpenEmbedding_arm j).injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) e)

/-- The box meets the component of its own end in the oval. -/
theorem mem_component_iff_node (j : Fin 3) {p : V} (hp : p ∈ armBox) :
    G.halfChart (a j) p ∈ G.halfEdgeImage (a j) hairpin ↔ p 2 = 0 ∧ planeSide p = 0 := by
  obtain ⟨hd, he⟩ := h.halfChart_eq j hp
  have hv := h.attach_ne j
  revert hd he hv
  generalize a j = i
  obtain ⟨f, b⟩ := i
  intro hd he hv
  set r := G.reversal (f, b)
  set x := edgeTurn b (joinMap r p)
  have ec : endCoord r b x = p := endCoord_edgeTurn_joinMap r b p
  obtain ⟨e0, e1, -, e2⟩ := endCoord_coords r b x
  rw [ec] at e0 e1 e2
  rw [he, ← armChart_image_oval,
    (armChart_injOn hv).mem_image_iff (oval_subset_armDomain b) hd, oval,
    mem_ofPred_eq, show widen.symm (endCoord true b x) ∈ roundOval ↔
      endCoord true b x ∈ widen '' roundOval by
        rw [show widen '' roundOval = widen.symm ⁻¹' roundOval from
          widen.toEquiv.image_eq_preimage_symm _]; rfl,
    mem_oval_iff, planeSide, planeSide, ← e0, ← e1, ← e2]

/-- The box meets the component of the leaf in the oval through its middle. -/
theorem mem_component_iff_leaf (j : Fin 3) {p : V} (hp : p ∈ armBox) :
    G.halfChart (a j) p ∈ G.halfEdgeImage (G.farEnd (a j)) hairpin ↔
      p 1 = 0 ∧ ovalSq (20 - p 0) = p 2 ^ 2 := by
  obtain ⟨hd, he⟩ := h.halfChart_eq j hp
  have hv := h.attach_ne j
  revert hd he hv
  unfold farEnd
  generalize a j = i
  obtain ⟨f, b⟩ := i
  intro hd he hv
  set r := G.reversal (f, b)
  set x := edgeTurn b (joinMap r p) with hx
  have hc : endCoord true (!b) x 0 = 20 - p 0 ∧ endCoord true (!b) x 1 ^ 2 = p 2 ^ 2 ∧
      (endCoord true (!b) x 2 = 0 ↔ p 1 = 0) := by
    cases b <;> rcases Bool.eq_false_or_eq_true r with hr' | hr' <;>
      simp [hx, endCoord, edgeTurn, joinMap, hr'] <;> ring
  rw [he, ← armChart_image_oval,
    (armChart_injOn hv).mem_image_iff (oval_subset_armDomain _) hd, oval,
    mem_ofPred_eq, show widen.symm (endCoord true (!b) x) ∈ roundOval ↔
      endCoord true (!b) x ∈ widen '' roundOval by
        rw [show widen '' roundOval = widen.symm ⁻¹' roundOval from
          widen.toEquiv.image_eq_preimage_symm _]; rfl,
    mem_oval_iff, planeSide, hc.1, hc.2.1, hc.2.2, sub_eq_zero]

omit h in
theorem nodeTurn_coord {j l : Fin 3} {p q : V} (e : nodeTurn j p = nodeTurn l q) (i : Fin 3) :
    p (i - j) = q (i - l) := congrArg (fun x : V => x i) e

/-- A component of another edge meets the box only near the node. -/
theorem exists_of_mem_component {j : Fin 3} {i : Fin G.numEdges × Bool} (hne : i.1 ≠ (a j).1)
    {p : V} (hp : p ∈ armBox) (hi : G.halfChart (a j) p ∈ G.halfEdgeImage i hairpin) :
    ∃ l, l ≠ j ∧ i = a l ∧ ∃ q ∈ hairpin, nodeTurn j p = nodeTurn l q := by
  obtain ⟨hp0, hp0', hp1, hp2⟩ := hp
  rw [abs_lt] at hp1 hp2
  have hslab : ∀ q ∈ hairpin, q ∈ slab := fun q hq => (hairpin_subset_leafRegion hq).1
  -- a joint does not meet the box near the node
  have hjoint : ∀ {j l : Fin 3} {q r : V}, l ≠ j → r ∈ joint →
      |q 1| < 4 → |q 2| < 4 → nodeTurn j q ≠ nodeTurn l r := by
    intro j l q r hlj hr hq1 hq2 e
    have e' := nodeTurn_coord e l
    rw [sub_self] at e'
    rw [abs_lt] at hq1 hq2
    rcases (by decide : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2) (l - j) with hd | hd | hd <;>
      rw [hd] at e'
    · exact hlj (sub_eq_zero.1 hd)
    all_goals linarith [hr.1.1]
  have hturn : ∀ (l : Fin 3) {q : V}, G.constituentChart (G.attach (a l)).1
      ((G.kind (G.attach (a l)).1).turn (G.attach (a l)).2 q) =
        G.constituentChart v (nodeTurn l q) := fun l q => h.nearChart_eq l q
  have hcv : InjOn (G.constituentChart v) univ := by
    have := (G.constituentChart_isPositiveEmbeddingOn v).injOn
    rwa [h.kind_node] at this
  have hnode : ∀ (l : Fin 3) {q : V}, q ∈ slab →
      G.constituentChart v (nodeTurn l q) ∈ G.constituentChart v '' (G.kind v).region := by
    intro l q hq
    rw [h.kind_node]
    exact mem_image_of_mem _ (mem_iUnion.2 ⟨l, mem_image_of_mem _ hq⟩)
  rcases lt_or_ge (p 0) 5 with h5 | h5
  · have hps : p ∈ slab := ⟨⟨hp0.le, by linarith⟩, ⟨hp1.1.le, hp1.2.le⟩, hp2.1.le, hp2.2.le⟩
    rw [halfChart, if_pos h5, h.nearChart_eq] at hi
    rcases hi with ⟨_, ⟨q, hq, rfl⟩, e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩
    · have hw : (G.attach i).1 = v := by
        by_contra hw
        refine disjoint_left.1 (G.constituents_disjoint hw) ?_ (e ▸ hnode j hps)
        exact mem_image_of_mem _ (Constituent.turn_mem _ _ (hslab q hq)
          (hairpin_subset_leafRegion hq).2).1
      obtain ⟨l, rfl⟩ := h.exists_eq_of_attach hw
      refine ⟨l, fun hl => hne (hl ▸ rfl), rfl, q, hq, ?_⟩
      exact (hcv (mem_univ _) (mem_univ _) ((hturn l).symm.trans e)).symm
    · obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 (G.inter_subset v i.1 ⟨hnode j hps, e ▸ mem_image_of_mem _
        (mem_iUnion.2 ⟨i.2, mem_image_of_mem _ (hslab q hq)⟩)⟩)
      obtain ⟨_, ⟨r, hr, rfl⟩, er⟩ := hm
      obtain ⟨l, hl⟩ := h.exists_eq_of_attach
        (i := G.endEquiv ⟨v, k⟩) (by rw [attach_endEquiv])
      have hlj : l ≠ j := fun e' => hne (by rw [← hk, hl, e'])
      exfalso
      refine hjoint hlj hr (abs_lt.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (hcv (mem_univ _) (mem_univ _) ?_)
      rw [← er, ← hturn l, ← hl, attach_endEquiv]
  · have hfar : joinMap (G.reversal (a j)) p ∈ slab := by
      cases G.reversal (a j) <;> simp [slab, joinMap] <;> and_intros <;> linarith
    rw [halfChart, if_neg (not_lt.2 h5), farChart] at hi
    have hedge : G.edgeChart (a j).1 (edgeTurn (a j).2 (joinMap (G.reversal (a j)) p)) ∈
        G.edgeChart (a j).1 '' edgeRegion :=
      mem_image_of_mem _ (mem_iUnion.2 ⟨_, mem_image_of_mem _ hfar⟩)
    exfalso
    rcases hi with ⟨_, ⟨q, hq, rfl⟩, e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩
    · obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 (G.inter_subset (G.attach i).1 (a j).1
        ⟨e ▸ mem_image_of_mem _ (Constituent.turn_mem _ _ (hslab q hq)
          (hairpin_subset_leafRegion hq).2).1, hedge⟩)
      obtain ⟨l, hl | hl⟩ := h.cover i
      · subst hl
        obtain ⟨l', hl'⟩ := h.exists_eq_of_attach (i := G.endEquiv ⟨_, k⟩)
          (by rw [attach_endEquiv]; exact h.attach_fst l)
        obtain rfl : l' = j := h.edge_injective (show (a l').1 = (a j).1 by rw [← hl']; exact hk)
        obtain ⟨_, ⟨r, hr, rfl⟩, er⟩ := hm
        obtain ⟨-, h1, h2⟩ := hslab q hq
        refine hjoint (j := l) (q := q) (r := r) (fun e' => hne (e' ▸ rfl)) hr
            (abs_lt.2 ⟨by linarith [h1.1],
          by linarith [h1.2]⟩) (abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩)
          (hcv (mem_univ _) (mem_univ _) ?_)
        rw [← hturn l, ← hturn l', ← hl', attach_endEquiv]
        exact e.trans er.symm
      · subst hl
        have hkl := h.kind_leaf l
        have := eq_of_numEnds_one (G := G) (by rw [hkl]; exact Constituent.noConfusion) k
          (G.attach (G.farEnd (a l))).2
        subst this
        rw [endEquiv_attach] at hk
        exact hne hk
    · exact disjoint_left.1 (G.edges_disjoint hne)
        (mem_image_of_mem _ (mem_iUnion.2 ⟨i.2, mem_image_of_mem _ (hslab q hq)⟩)) (e ▸ hedge)

end IsThreeArmed

end GraphClasper

end Canon
