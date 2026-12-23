/-
Marked graphs without legs as marked open diagrams.
-/
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.SkeinStructure.Interface.LoopGraph
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Bare
import Canon.Lemmas.SkeinStructure.LoopExpansion.MarkedSpan

/-!
# Marked graphs without legs

When the marks of every edge of a trivalent graph are moved to one chosen half, the graph is a
marked open diagram, so its values are the terms of the series of a marked open diagram: they
vanish, or they form the series of a connected graph with the given number of loops.

## Main definitions

* `SkeinStructure.LoopExpansion.OneHalf`: a chosen half of every edge.
* `SkeinStructure.LoopExpansion.chosenOpenDiagram`: the marked open diagram.

## Main results

* `SkeinStructure.LoopExpansion.connected_attachGraph_iff`: beads keep connectedness.
* `SkeinStructure.LoopExpansion.closedValue_mem_loopGraphSpan`: values of graphs without legs.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

open Beads

section Connected

variable {V L : Type} (G : Diagram V L) (n : HalfEdge V L → ℕ)

/-- The place of the old graph at which a place of the graph with beads hangs. -/
def beadPlace : (V ⊕ Bead n) ⊕ (L ⊕ Bead n) → V ⊕ L
  | Sum.inl (Sum.inl v) => Sum.inl v
  | Sum.inl (Sum.inr β) => vertexOf β.1
  | Sum.inr (Sum.inl l) => Sum.inr l
  | Sum.inr (Sum.inr β) => vertexOf β.1

/-- The old places keep their place. -/
theorem beadPlace_oldHalf (h : HalfEdge V L) :
    beadPlace n (vertexOf (oldHalf n h)) = vertexOf h := by
  rcases h with ⟨v, i⟩ | l <;> rfl

/-- The edges of the graph with beads join places that are linked in the graph. -/
theorem linked_beadPlace_attachFun (x : BeadedHalfEdge n) :
    G.Linked (beadPlace n (vertexOf x)) (beadPlace n (vertexOf (attachFun G n x))) := by
  have hbeyond : ∀ h, G.Linked (vertexOf h) (beadPlace n (vertexOf (beyond G n h))) := fun h => by
    unfold beyond
    split_ifs
    · exact G.linked_pair h
    · rw [beadPlace_oldHalf]
      exact G.linked_pair h
  have henter : ∀ h, G.Linked (vertexOf h) (beadPlace n (vertexOf (enter G n h))) := fun h => by
    unfold enter
    split_ifs
    · exact Linked.refl _ _
    · exact G.linked_pair h
    · rw [beadPlace_oldHalf]
      exact G.linked_pair h
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | β
  · exact henter (Sum.inl (v, j))
  · fin_cases j
    · exact Linked.refl _ _
    · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false, if_true]
      split_ifs
      · exact Linked.refl _ _
      · exact hbeyond h
    · simp only [attachFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_false]
      split_ifs
      · exact Linked.refl _ _
      · rw [beadPlace_oldHalf]
        exact Linked.refl _ _
  · exact henter (Sum.inr l)
  · exact Linked.refl _ _

/-- Every place of the graph with beads is linked to the old place at which it hangs. -/
theorem linked_oldPlace (p : (V ⊕ Bead n) ⊕ (L ⊕ Bead n)) :
    (attachGraph G n).Linked (oldPlace n (beadPlace n p)) p := by
  have hbead : ∀ (h : HalfEdge V L) (i : ℕ) (hi : i < n h),
      (attachGraph G n).Linked (oldPlace n (vertexOf h))
        (Sum.inl (Sum.inr ⟨h, ⟨i, hi⟩⟩)) := by
    intro h i
    induction i with
    | zero =>
      intro hi
      have e := linked_pair (attachGraph G n) (oldHalf n h)
      rw [attachGraph_pair, attachFun_oldHalf, vertexOf_oldHalf, enter, dif_pos hi] at e
      exact e
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      have e := linked_pair (attachGraph G n)
        (Sum.inl (Sum.inr ⟨h, ⟨i, by omega⟩⟩, 1))
      rw [attachGraph_pair] at e
      simpa [attachFun, hi, vertexOf] using e
  rcases p with (v | β) | (l | β)
  · exact Linked.refl _ _
  · exact hbead β.1 β.2.1 β.2.2
  · exact Linked.refl _ _
  · exact (hbead β.1 β.2.1 β.2.2).trans (linked_bead G n β)

/-- **Beads keep connectedness.** -/
theorem connected_attachGraph_iff : (attachGraph G n).Connected ↔ G.Connected := by
  constructor
  · rintro ⟨⟨p⟩, h⟩
    refine ⟨⟨beadPlace n p⟩, fun a b => ?_⟩
    have key : ∀ {q r}, (attachGraph G n).Linked q r →
        G.Linked (beadPlace n q) (beadPlace n r) := fun {q r} hqr => by
      induction hqr with
      | refl => exact Linked.refl _ _
      | tail _ hrs ih =>
        obtain ⟨x, rfl, rfl⟩ := hrs
        exact ih.trans (linked_beadPlace_attachFun G n x)
    have hab := key (h (oldPlace n a) (oldPlace n b))
    rcases a with a | a <;> rcases b with b | b <;> exact hab
  · rintro ⟨⟨p⟩, h⟩
    refine ⟨⟨oldPlace n p⟩, fun q r => ?_⟩
    refine ((linked_oldPlace G n q).symm.trans ?_).trans (linked_oldPlace G n r)
    have key : ∀ {a b}, G.Linked a b → (attachGraph G n).Linked (oldPlace n a) (oldPlace n b) :=
      fun {a b} hab => by
      induction hab with
      | refl => exact Linked.refl _ _
      | tail _ hbc ih =>
        obtain ⟨x, rfl, rfl⟩ := hbc
        refine ih.trans ?_
        by_cases h1 : 0 < n x
        · have e := linked_pair (attachGraph G n)
            (Sum.inl (Sum.inr ⟨x, ⟨n x - 1, Nat.sub_lt h1 Nat.one_pos⟩⟩, 1))
          rw [attachGraph_pair, attachFun_last G n h1, beyond] at e
          refine ((linked_oldPlace G n _).trans e).trans ?_
          split_ifs with h2
          · exact (linked_oldPlace G n _).symm
          · exact Linked.of_eq (vertexOf_oldHalf n _)
        · have e := linked_pair (attachGraph G n) (oldHalf n x)
          rw [attachGraph_pair, attachFun_oldHalf, vertexOf_oldHalf, enter, dif_neg h1] at e
          refine e.trans ?_
          split_ifs with h2
          · exact (linked_oldPlace G n _).symm
          · exact Linked.of_eq (vertexOf_oldHalf n _)
    exact key (h _ _)

end Connected

variable {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- A chosen half of every edge. -/
def OneHalf (G : Diagram V L) (c : HalfEdge V L → Prop) : Prop :=
  ∀ h, c (G.pair h) ↔ ¬ c h

variable [IsEmpty L] {G : Diagram V L} {c : HalfEdge V L → Prop} [DecidablePred c]

/-- The slot of a half-edge of a graph without legs. -/
def slotOf : HalfEdge V L ≃ V × Fin 3 :=
  Equiv.sumEmpty _ _

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- A half-edge is at its slot. -/
theorem inl_slotOf (h : HalfEdge V L) : Sum.inl (slotOf h) = h := by
  rcases h with v | l
  · rfl
  · exact isEmptyElim l

/-- What sits where in the marked open diagram. -/
def chosenGlue (hc : OneHalf G c) :
    (V × Fin 3) ⊕ ({h // c h} × Fin 2) → (V × Fin 3) ⊕ ({h // c h} × Fin 2)
  | Sum.inl p =>
    if hp : c (Sum.inl p) then Sum.inr (⟨Sum.inl p, hp⟩, 0)
    else Sum.inr (⟨G.pair (Sum.inl p), (hc _).2 hp⟩, 1)
  | Sum.inr (e, i) => Sum.inl (slotOf (if i = 0 then e.1 else G.pair e.1))

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- What is glued to a place is glued back to it. -/
theorem chosenGlue_chosenGlue (hc : OneHalf G c)
    (x : (V × Fin 3) ⊕ ({h // c h} × Fin 2)) : chosenGlue hc (chosenGlue hc x) = x := by
  rcases x with p | ⟨⟨h, hh⟩, i⟩
  · by_cases hp : c (Sum.inl p)
    · simp only [chosenGlue, dif_pos hp, if_pos]
      rfl
    · simp only [chosenGlue, dif_neg hp, Fin.reduceEq, if_false, G.pair_pair]
      rfl
  · fin_cases i
    · simp only [chosenGlue, Fin.zero_eta, Fin.isValue, if_true]
      have e := inl_slotOf h
      rw [dif_pos (by rw [e]; exact hh)]
      simp [e]
    · simp only [chosenGlue, Fin.mk_one, Fin.isValue, Fin.reduceEq, if_false]
      have e := inl_slotOf (G.pair h)
      have hn : ¬ c (G.pair h) := fun h' => (hc h).1 h' hh
      rw [dif_neg (by rw [e]; exact hn)]
      simp [e, G.pair_pair]

variable {k : Type*} [CommRing k]

/-- The marked open diagram of a graph without legs whose marks are on the chosen halves. -/
abbrev chosenOpenDiagram (hc : OneHalf G c) (f : HalfEdge V L → PowerSeries k) :
    MarkedOpenDiagram k where
  V := V
  E := {h // c h}
  glue := chosenGlue hc
  glue_glue := chosenGlue_chosenGlue hc
  glue_slot := fun x y h => by
    rcases x with ⟨v, j⟩
    simp only [chosenGlue] at h
    split_ifs at h
  glue_end := fun e i g j h => by simp [chosenGlue] at h
  series := fun e => f e.1

variable (hc : OneHalf G c) (f : HalfEdge V L → PowerSeries k) (n : HalfEdge V L → ℕ)
  (hn : ∀ h, ¬ c h → n h = 0)

include hn in
/-- A bead of the marked open diagram as a bead of the graph. -/
def chosenBead : (Σ e : (chosenOpenDiagram hc f).E, Fin (n e.1)) ≃ Bead n :=
  Equiv.ofBijective (fun β => ⟨β.1.1, β.2⟩) <| by
    constructor
    · rintro ⟨⟨h, hh⟩, i⟩ ⟨⟨h', hh'⟩, i'⟩ e
      obtain ⟨rfl, e2⟩ := Sigma.mk.inj e
      obtain rfl := eq_of_heq e2
      rfl
    · rintro ⟨h, i⟩
      by_cases hh : c h
      · exact ⟨⟨⟨h, hh⟩, i⟩, rfl⟩
      · exact absurd i.2 (by
          have := hn h hh
          omega)

include hn in
/-- The names of the vertices and of the legs of the marked open diagram with legs attached. -/
def chosenHalf : HalfEdge ((chosenOpenDiagram hc f).V ⊕
      Σ e : (chosenOpenDiagram hc f).E, Fin (n e.1))
    (Σ e : (chosenOpenDiagram hc f).E, Fin (n e.1)) ≃ BeadedHalfEdge n :=
  isoEquiv ((Equiv.refl V).sumCongr (chosenBead hc f n hn))
    ((chosenBead hc f n hn).trans (Equiv.emptySum L (Bead n)).symm)

include hn in
/-- The marked open diagram with legs attached is the graph with beads. -/
theorem attachGraph_chosenOpenDiagram :
    ((chosenOpenDiagram hc f).attachGraph fun e => n e.1).map (chosenHalf hc f n hn) =
      attachGraph G n := by
  set M := chosenOpenDiagram hc f with hM
  set φ := chosenHalf hc f n hn with hφ
  have hbead : ∀ (h : HalfEdge V L) (hh : c h) (i : Fin (n h)) (j : Fin 3),
      φ (Sum.inl (Sum.inr ⟨⟨h, hh⟩, i⟩, j)) = Sum.inl (Sum.inr ⟨h, i⟩, j) :=
    fun h hh i j => rfl
  have hleg : ∀ (h : HalfEdge V L) (hh : c h) (i : Fin (n h)),
      φ (Sum.inr ⟨⟨h, hh⟩, i⟩) = Sum.inr (Sum.inr ⟨h, i⟩) := fun h hh i => rfl
  have hold : ∀ h : HalfEdge V L,
      φ (Sum.inl (Sum.inl (slotOf h).1, (slotOf h).2)) = oldHalf n h := by
    rintro (⟨v, j⟩ | l)
    · rfl
    · exact isEmptyElim l
  have hend : ∀ (h : HalfEdge V L) (hh : c h) (i : Fin 2) x,
      φ (MarkedOpenDiagram.across M.glue (fun e => n e.1) ⟨h, hh⟩ i x) =
        oldHalf n (if i = 0 then h else G.pair h) := fun h hh i x => by
    rw [MarkedOpenDiagram.across_of_slot (M := M) (v := (slotOf (if i = 0 then h else G.pair h)).1)
      (j := (slotOf (if i = 0 then h else G.pair h)).2) rfl]
    exact hold _
  have hpairM : ∀ y, (M.attachGraph fun e => n e.1).pair y =
      MarkedOpenDiagram.attachFun M.glue (fun e => n e.1) y := fun y => rfl
  have hoff : ∀ h, c h → n (G.pair h) = 0 := fun h hh => hn _ fun h' => (hc h).1 h' hh
  refine eq_attachGraph G n _ (fun β => ?_) (fun h i hi => ?_) (fun h => ?_) (fun h hh => ?_)
  · obtain ⟨⟨⟨h, hh⟩, i⟩, rfl⟩ := (chosenBead hc f n hn).surjective β
    exact (map_pair_apply φ _ (Sum.inl (Sum.inr ⟨⟨h, hh⟩, i⟩, 0))).trans (hleg h hh i)
  · have hh : c h := by_contra fun hh => absurd hi (by rw [hn h hh]; omega)
    rw [← hbead h hh ⟨i, by omega⟩ 1, map_pair_apply, ← hbead h hh ⟨i + 1, hi⟩ 2]
    refine congrArg φ ?_
    rw [hpairM]
    simp only [MarkedOpenDiagram.attachFun, Fin.reduceEq, if_false, if_true]
    exact dif_pos hi
  · rw [← hold h, map_pair_apply]
    rw [hpairM]
    by_cases hh : c h
    · have hg : M.glue (Sum.inl ((slotOf h).1, (slotOf h).2)) = Sum.inr (⟨h, hh⟩, 0) := by
        change chosenGlue hc (Sum.inl (slotOf h)) = _
        simp only [chosenGlue, inl_slotOf, dif_pos hh]
      rw [MarkedOpenDiagram.attachFun_slot hg, enter]
      by_cases h0 : 0 < n h
      · rw [dif_pos h0, if_pos rfl, dif_pos h0, hbead]
      · rw [dif_neg h0, dif_neg h0, dif_neg (by rw [hoff h hh]; omega), hend]
        rfl
    · have hp : c (G.pair h) := (hc h).2 hh
      have hg : M.glue (Sum.inl ((slotOf h).1, (slotOf h).2)) = Sum.inr (⟨G.pair h, hp⟩, 1) := by
        change chosenGlue hc (Sum.inl (slotOf h)) = _
        simp only [chosenGlue, inl_slotOf, dif_neg hh]
      rw [MarkedOpenDiagram.attachFun_slot hg, enter,
          dif_neg (c := 0 < n h) (by rw [hn h hh]; omega)]
      by_cases h0 : 0 < n (G.pair h)
      · rw [dif_pos h0, if_neg (by decide), dif_pos h0, hbead]
      · rw [dif_neg h0, dif_neg h0, hend]
        simp
  · have hch : c h := by_contra fun hch => absurd hh (by rw [hn h hch]; omega)
    rw [← hbead h hch _ 1, map_pair_apply, beyond, dif_neg (by rw [hoff h hch]; omega)]
    refine Eq.trans ?_ (hend h hch 1 (Sum.inl (Sum.inr ⟨⟨h, hch⟩, ⟨0, hh⟩⟩, 2)))
    exact congrArg φ ((hpairM _).trans
      (MarkedOpenDiagram.attachFun_last (M := M) (n := fun e => n e.1) ⟨h, hch⟩ hh))

include hn in
/-- The graph of the marked open diagram with legs is connected when the graph is. -/
theorem connected_chosenOpenDiagram_iff :
    ((chosenOpenDiagram hc f).attachGraph fun e => n e.1).Connected ↔ G.Connected := by
  rw [← connected_attachGraph_iff G n, ← attachGraph_chosenOpenDiagram hc f n hn]
  exact (connected_map_isoEquiv_iff _ _ _).symm

variable {ℓ : ℕ}

include hn in
/-- The terms of the graph are those of the marked open diagram, when this is a graph with the
given number of loops; otherwise they vanish. -/
theorem closedTerm_chosenOpenDiagram (p : LegPairs L) :
    closedTerm k ℓ G p n = open scoped Classical in
      if G.Connected ∧ Fintype.card V + 2 = 2 * ℓ then
        (chosenOpenDiagram hc f).term (fun e => n e.1) else 0 := by
  classical
  set M := chosenOpenDiagram hc f with hM
  let : DecidableEq (L ⊕ Bead n) := inferInstance
  let mm : L ⊕ Bead n → L ⊕ Bead n := Sum.map p.1 id
  have hmm : ∀ x, mm x = x := by
    rintro (l | β)
    · exact isEmptyElim l
    · rfl
  have hmm2 : ∀ x, mm (mm x) = x := fun x => by rw [hmm, hmm]
  have hfixed : ∀ y : BeadedHalfEdge n, legMap mm y = y := by
    rintro (y | y)
    · rfl
    · exact congrArg Sum.inr (hmm y)
  let β := chosenBead hc f n hn
  let e : (Σ e : M.E, Fin (n e.1)) ≃ {x // mm x = x} :=
    (β.trans (Equiv.emptySum L (Bead n)).symm).trans (Equiv.subtypeUnivEquiv hmm).symm
  have hcls : Space.contract k 0 mm hmm2 ((attachGraph G n).cls k) =
      Space.relabelLegs k e ((M.attachGraph fun e => n e.1).cls k) := by
    rw [contract_zero_of_glueProper _ hmm2 fun l => hfixed _, Space.relabelLegs_cls,
      ← Diagram.cls_relabel (Diagram.relabelLegs e _) ((Equiv.refl V).sumCongr β)]
    refine congrArg (Diagram.cls k) (Diagram.ext fun y => ?_)
    rw [Diagram.relabel, Diagram.relabelLegs, Diagram.map_map,
      show Equiv.trans (legEquiv _ e) (vertexEquiv _ ((Equiv.refl V).sumCongr β)) =
        isoEquiv ((Equiv.refl V).sumCongr β) e from
          Equiv.ext (by rintro (⟨v, j⟩ | y) <;> rfl)]
    obtain ⟨x, rfl⟩ := (isoEquiv ((Equiv.refl V).sumCongr β) e).surjective y
    refine glueIncl_injective mm ?_
    rw [glueIncl_glue_pair, glueEnd, chase_of_fixed _ _ _ (hfixed _), map_pair_apply]
    have hincl : ∀ y, glueIncl mm (isoEquiv ((Equiv.refl V).sumCongr β) e y) =
        chosenHalf hc f n hn y := by
      rintro (⟨v, j⟩ | y) <;> rfl
    rw [hincl, hincl, ← attachGraph_chosenOpenDiagram hc f n hn]
    exact map_pair_apply _ _ _
  unfold closedTerm
  rw [hcls]
  refine Eq.trans (congrArg (fun y => loopComponent k ℓ (colouredOpenAlgebra.toOpenLinear k y))
    (openClass_relabelLegs e (fun _ => (0 : Colour 1)) (fun _ => 0) (fun _ => rfl) _)) ?_
  have hdeg : ((M.attachGraph fun e => n e.1).Connected ∧
      Fintype.card (M.V ⊕ Σ e : M.E, Fin (n e.1)) + 2 =
        Fintype.card (Σ e : M.E, Fin (n e.1)) + 2 * ℓ) ↔
      G.Connected ∧ Fintype.card V + 2 = 2 * ℓ := by
    refine and_congr (connected_chosenOpenDiagram_iff hc f n hn) ?_
    rw [Fintype.card_sum, show Fintype.card M.V = Fintype.card V from rfl]
    omega
  by_cases hG : G.Connected ∧ Fintype.card V + 2 = 2 * ℓ
  · rw [if_pos hG, openClass_cls, MarkedOpenDiagram.term]
    by_cases hl : AllLinked (M.attachGraph fun e => n e.1)
    · have hleg : M.HasLegs fun e => n e.1 :=
        ⟨fun e he => absurd he Sum.inl_ne_inr, hl⟩
      rw [openValue_of_linked _ hl, colouredOpenAlgebra.toOpenLinear_of, loopComponent_of,
        dif_pos hleg]
      refine (if_pos (hdeg.2 hG)).trans ?_
      refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _) (Equiv.refl _)
        (fun x => ?_) fun s => ?_)
      · have eq : ∀ y : HalfEdge (M.V ⊕ Σ e : M.E, Fin (n e.1)) (Σ e : M.E, Fin (n e.1)),
            TangleDiagram.halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) y = y := by
          rintro (⟨v, i⟩ | y) <;> rfl
        exact (congrArg _ (eq x)).trans (eq _).symm
      change List.Perm _ _
      refine (List.perm_ext_iff_of_nodup (TangleDiagram.legs_nodup _ _)
        ((TangleDiagram.legs_nodup _ _).map (Equiv.injective _))).2 fun l => ?_
      simp only [TangleDiagram.embedSites, colouredTangle, MarkedOpenDiagram.attach]
      refine iff_of_true (Finset.mem_toList.2 ?_)
        (List.mem_map.2 ⟨l, Finset.mem_toList.2 ?_, rfl⟩) <;>
        first | exact Finset.mem_univ l | exact Finset.mem_filter.2 ⟨Finset.mem_univ l, rfl⟩
    · rw [openValue_of_not_linked _ hl, map_zero, map_zero, dif_neg fun h => hl h.2]
  · rw [if_neg hG]
    exact loopComponent_openClass_eq_zero _ (fun h => hG (hdeg.1 h))

omit [IsEmpty L] [DecidablePred c] in
/-- The marks moved to the chosen halves of the edges in a set. -/
theorem exists_merged (hc : OneHalf G c) (p : LegPairs L) (d : ℕ) (s : Finset (HalfEdge V L))
    (hs : ∀ h ∈ s, c h) :
    ∃ g : HalfEdge V L → PowerSeries k, closedValue k ℓ G p g d = closedValue k ℓ G p f d ∧
      (∀ h ∈ s, g h = f h * PowerSeries.rescale (-1) (f (G.pair h)) ∧ g (G.pair h) = 1) ∧
      ∀ h, h ∉ s → G.pair h ∉ s → g h = f h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, rfl, by simp, fun _ _ _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨g, hg, hin, hout⟩ := ih fun h hh => hs h (Finset.mem_insert_of_mem hh)
    have hca : c a := hs a (Finset.mem_insert_self a s)
    have hpa : G.pair a ∉ s := fun h => (hc a).1 (hs _ (Finset.mem_insert_of_mem h)) hca
    obtain ⟨hm0, hm1, hm2⟩ := mergeMark_values a G g
    refine ⟨mergeMark G g a, (closedValue_flip p g a d).trans hg, fun h hh => ?_, fun h h1 h2 => ?_⟩
    · obtain rfl | hh := Finset.mem_insert.1 hh
      · rw [hm0, hout _ ha hpa, hout _ hpa (by rwa [G.pair_pair])]
        exact ⟨rfl, hm1⟩
      · have hha : h ≠ a := fun e => ha (e ▸ hh)
        have hhp : h ≠ G.pair a := fun e => hpa (e ▸ hh)
        rw [hm2 h hha hhp, hm2 _ (fun e => hhp (by rw [← e, G.pair_pair]))
          (fun e => hha (G.pair_injective e))]
        exact hin h hh
    · have hha : h ≠ a := fun e => h1 (e ▸ Finset.mem_insert_self a s)
      have hhp : h ≠ G.pair a := fun e =>
          h2 (by rw [e, G.pair_pair]; exact Finset.mem_insert_self a s)
      rw [hm2 h hha hhp]
      exact hout h (fun e => h1 (Finset.mem_insert_of_mem e))
        fun e => h2 (Finset.mem_insert_of_mem e)

omit [DecidablePred c] [DecidableEq V] [DecidableEq L] [IsEmpty L] in
/-- A half of every edge can be chosen with a given property, which holds on one half at least. -/
theorem exists_oneHalf (G : Diagram V L) {P : HalfEdge V L → Prop}
    (hP : ∀ h, P h ∨ P (G.pair h)) : ∃ c, OneHalf G c ∧ ∀ h, c h → P h := by
  classical
  let e := Fintype.equivFin (HalfEdge V L)
  refine ⟨fun h => P h ∧ (P (G.pair h) → e h < e (G.pair h)), fun h => ?_, fun h hh => hh.1⟩
  simp only [G.pair_pair]
  have hne : e (G.pair h) ≠ e h := fun he => G.pair_ne h (e.injective he)
  rcases hP h with h1 | h1 <;> by_cases h2 : P h <;> by_cases h3 : P (G.pair h) <;>
    simp_all only [true_and, false_and, and_true, not_true, not_false_eq_true, forall_const,
      false_implies, iff_self, not_lt]
  all_goals exact ⟨fun hlt => hlt.le, fun hle => lt_of_le_of_ne hle hne⟩

/-- A count on the half-edges from one on the chosen halves. -/
def spreadCount (hc : OneHalf G c) (f : HalfEdge V L → PowerSeries k)
    (m : (chosenOpenDiagram hc f).E → ℕ) (h : HalfEdge V L) : ℕ :=
  if hh : c h then m ⟨h, hh⟩ else 0

include hc in
/-- With the marks on the chosen halves the values are the terms of the marked open diagram. -/
theorem closedValue_chosenOpenDiagram (p : LegPairs L) (hf : ∀ h, ¬ c h → f h = 1) (d : ℕ) :
    closedValue k ℓ G p f d = open scoped Classical in
      if G.Connected ∧ Fintype.card V + 2 = 2 * ℓ then
        ((chosenOpenDiagram hc f).expand.1 (Fintype.card V / 2 + d) : OpenSpace k) else 0 := by
  classical
  set M := chosenOpenDiagram hc f with hM
  have hkeep : ∀ n : HalfEdge V L → ℕ,
      (∏ h, PowerSeries.coeff (n h) (f h)) ≠ 0 → ∀ h, ¬ c h → n h = 0 := fun n hn h hh => by
    by_contra h0
    exact hn (Finset.prod_eq_zero (Finset.mem_univ h)
      (by rw [hf h hh, PowerSeries.coeff_one, if_neg h0]))
  have hprod : ∀ n : HalfEdge V L → ℕ, (∀ h, ¬ c h → n h = 0) →
      ∏ h, PowerSeries.coeff (n h) (f h) = ∏ e : M.E, PowerSeries.coeff (n e.1) (f e.1) := by
    intro n hn
    rw [← Finset.prod_subtype (Finset.univ.filter c) (by simp)
      fun h => PowerSeries.coeff (n h) (f h)]
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun h _ hh => ?_).symm
    have hch : ¬ c h := fun hc' => hh (Finset.mem_filter.2 ⟨Finset.mem_univ h, hc'⟩)
    rw [hn h hch, hf h hch, PowerSeries.coeff_one, if_pos rfl]
  by_cases hG : G.Connected ∧ Fintype.card V + 2 = 2 * ℓ
  swap
  · rw [if_neg hG]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hz : ∏ h, PowerSeries.coeff (n h) (f h) = 0
    · rw [hz, zero_smul]
    · rw [closedTerm_chosenOpenDiagram hc f n (hkeep n hz), if_neg hG, smul_zero]
  rw [if_pos hG]
  change closedValue k ℓ G p f d =
    ∑ m ∈ (Fintype.piFinset fun _ : M.E => Finset.range (Fintype.card V / 2 + d + 1)) with
      Fintype.card V / 2 + ∑ e, m e = Fintype.card V / 2 + d,
      (∏ e, PowerSeries.coeff (m e) (f e.1)) • M.term m
  rw [closedValue, ← Finset.sum_filter_of_ne (p := fun n : HalfEdge V L → ℕ => ∀ h, ¬ c h → n h = 0)
    fun n _ hn => hkeep n fun hz => hn (by rw [hz, zero_smul])]
  have hsum : ∀ n : HalfEdge V L → ℕ, (∀ h, ¬ c h → n h = 0) →
      ∑ h, n h = ∑ e : M.E, n e.1 := by
    intro n hn
    rw [← Finset.sum_subtype (Finset.univ.filter c) (by simp) n]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun h _ hh =>
      hn h fun hc' => hh (Finset.mem_filter.2 ⟨Finset.mem_univ h, hc'⟩)).symm
  have hoff : ∀ m h, ¬ c h → spreadCount hc f m h = 0 := fun m h hh => dif_neg hh
  have hon : ∀ m (e : M.E), spreadCount hc f m e.1 = m e := fun m e => dif_pos e.2
  refine Finset.sum_bij' (fun n _ e => n e.1) (fun m _ => spreadCount hc f m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hn ⊢
    refine ⟨fun e => lt_of_lt_of_le (hn.1.1 e.1) (by omega), ?_⟩
    rw [← hsum n hn.2, hn.1.2]
  · intro m hm
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hm ⊢
    have hs : ∑ h, spreadCount hc f m h = d := by
      rw [hsum _ (hoff m), Finset.sum_congr rfl fun e _ => hon m e]
      exact Nat.add_left_cancel hm.2
    refine ⟨⟨fun h => ?_, hs⟩, hoff m⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (spreadCount hc f m i)) (Finset.mem_univ h)
    omega
  · intro n hn
    simp only [Finset.mem_filter] at hn
    funext h
    by_cases hh : c h
    · exact dif_pos hh
    · rw [hoff _ h hh, hn.2 h hh]
  · intro m _
    exact funext (hon m)
  · intro n hn
    simp only [Finset.mem_filter] at hn
    rw [closedTerm_chosenOpenDiagram hc f n hn.2, if_pos hG, hprod n hn.2]

omit [DecidablePred c] in
/-- **Graphs without legs.** When one half of every edge carries an allowed mark once the mark of
the other half is moved to it, the values lie in the span of the marked loop graphs. -/
theorem closedValue_mem_loopGraphSpan {F : Type*} [Field F] [CharZero F]
    {S : Submodule ℚ (PowerSeries F)} (G : Diagram V L) (g : HalfEdge V L → PowerSeries F)
    (p : LegPairs L)
    (hS : ∀ h, g h * PowerSeries.rescale (-1) (g (G.pair h)) ∈ S ∨
      g (G.pair h) * PowerSeries.rescale (-1) (g h) ∈ S) :
    (fun D => if Fintype.card V / 2 ≤ D then
      closedValue F ℓ G p g (D - Fintype.card V / 2) else 0) ∈ loopGraphSpan ℓ S := by
  classical
  obtain ⟨c, hc, hgood⟩ := exists_oneHalf G
    (P := fun h => g h * PowerSeries.rescale (-1) (g (G.pair h)) ∈ S)
    fun h => by rw [G.pair_pair]; exact hS h
  let g' : HalfEdge V L → PowerSeries F := fun h =>
    if c h then g h * PowerSeries.rescale (-1) (g (G.pair h)) else 1
  have hval : ∀ d, closedValue F ℓ G p g d = closedValue F ℓ G p g' d := fun d => by
    obtain ⟨g₁, h1, hin, -⟩ := exists_merged g hc p d (Finset.univ.filter c)
      fun h hh => (Finset.mem_filter.1 hh).2
    rw [← h1]
    refine congrArg (fun F' => closedValue F ℓ G p F' d) (funext fun h => ?_)
    by_cases hh : c h
    · rw [(hin h (Finset.mem_filter.2 ⟨Finset.mem_univ h, hh⟩)).1]
      exact (if_pos hh).symm
    · have h' := (hin (G.pair h) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hc h).2 hh⟩)).2
      rw [G.pair_pair] at h'
      rw [h']
      exact (if_neg hh).symm
  simp only [hval, closedValue_chosenOpenDiagram hc g' p fun h hh => if_neg hh]
  by_cases hG : G.Connected ∧ Fintype.card V + 2 = 2 * ℓ
  swap
  · simp only [if_neg hG, ite_self]
    exact zero_mem _
  simp only [if_pos hG]
  set M := chosenOpenDiagram hc g' with hM
  have hloop : M.IsLoopGraph ℓ := by
    refine isLoopGraph_of_connected ?_ hG.2
    have h := (connected_chosenOpenDiagram_iff hc g' (fun h => if c h then 1 else 0)
      fun h hh => if_neg hh).2 hG.1
    have he : (fun e : M.E => if c e.1 then 1 else 0) = fun _ => 1 :=
      funext fun e => if_pos e.2
    exact (congrArg (fun n => (M.attachGraph n).Connected) he).mp h
  convert expand_mem_loopGraphSpan hloop (fun e => (show g' e.1 ∈ S by
    simp only [g', if_pos e.2]; exact hgood e.1 e.2)) using 1
  funext D
  by_cases hD : Fintype.card V / 2 ≤ D
  · rw [if_pos hD, Nat.add_sub_cancel' hD]
  · rw [if_neg hD]
    refine (Finset.sum_eq_zero fun m hm => ?_).symm
    have := (Finset.mem_filter.1 hm).2
    change Fintype.card V / 2 + _ = D at this
    omega

end SkeinStructure.LoopExpansion

end
