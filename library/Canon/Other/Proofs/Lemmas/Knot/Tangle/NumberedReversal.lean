import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reversal
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Numbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceBound

/-!
# Numberings of sliced diagrams, and their reversals

Every closed sliced diagram that draws a framed link becomes a numbered diagram of it when its
strands are given the numbers of their components. Reversing the strands with chosen numbers in a
numbered diagram gives a numbered diagram of the link with these components reversed.

## Main results

* `Canon.SlicedTangle.exists_isNumberedDiagram`
* `Canon.SlicedTangle.IsNumberedDiagram.redirect`
-/

noncomputable section

namespace Canon

namespace SlicedTangle

universe u

variable {κ : Type u}

theorem StrandTrace.pos_addWord {s : List (TangleEnd κ)} :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      (p : StrandTrace s t), 0 < p.numPieces → 0 < (StrandTrace.addWord w h p).numPieces
  | _, _, [], h, _, hp => by cases h; exact hp
  | _, _, ⟨l, x, r⟩ :: w, h, p, hp => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    refine pos_addWord w h₂ _ ?_
    cases x with
    | crossing a b o => exact hp
    | cup a => exact Nat.succ_pos _
    | cap a =>
      obtain ⟨_ | n, top, bottom⟩ := p
      · exact absurd hp (lt_irrefl 0)
      simp only [StrandTrace.addSlice, StrandTrace.addCap]
      split_ifs with h
      · exact Nat.succ_pos n
      · rcases n with _ | n
        · exact absurd (Subsingleton.elim (α := Fin 1) _ _) h
        · exact Nat.succ_pos n
    | coupon box => exact nomatch box

/-- A closed diagram with a slice has a piece of strand. -/
theorem numComponents_pos (d : SlicedTangle κ (NoCoupon κ) [] []) (h : d.slices ≠ []) :
    0 < d.numComponents := by
  obtain ⟨w, hw⟩ := d
  match w, hw, h with
  | [], _, h => exact absurd rfl h
  | ⟨l, x, r⟩ :: w, ⟨h₁, h₂⟩, _ =>
    have hsrc : l = [] ∧ x.src = [] ∧ r = [] := by simpa [Slice.src] using h₁
    cases x with
    | crossing a b o => simp [Generator.src] at hsrc
    | cap a => simp [Generator.src] at hsrc
    | coupon box => exact nomatch box
    | cup a =>
      obtain ⟨rfl, -, rfl⟩ := hsrc
      exact StrandTrace.pos_addWord w h₂ _ Nat.one_pos

theorem exists_end_of_mem_crossingLabels (d : SlicedTangle κ (NoCoupon κ) [] []) {u w : κ}
    (h : (u, w) ∈ d.crossingLabels) (v : κ) (hv : v = u ∨ v = w) :
    ∃ x ∈ d.slices, ∃ e ∈ x.src ++ x.tgt, e.1 = v := by
  obtain ⟨⟨l, g, r⟩, hx, hg⟩ := List.mem_filterMap.1 h
  refine ⟨_, hx, ?_⟩
  cases g with
  | crossing a b o =>
    cases o <;> simp [Slice.crossingLabels, Prod.ext_iff] at hg <;>
      obtain ⟨rfl, rfl⟩ := hg <;> rcases hv with rfl | rfl <;>
      first
      | exact ⟨a, by simp [Slice.src, Generator.src], rfl⟩
      | exact ⟨b, by simp [Slice.src, Generator.src], rfl⟩
  | cup a => simp [Slice.crossingLabels] at hg
  | cap a => simp [Slice.crossingLabels] at hg
  | coupon box => exact nomatch box

/-- Labels of the slots and free circles of a code are those of some diagram, also when there are
no labels at all. -/
theorem exists_lift {n : ℕ} (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hn : d.linkDiagram.numComponents = n)
    (f : Fin d.linkDiagram.numCrossings × Fin 4 → Fin n)
    (g : Fin d.linkDiagram.numFreeCircles → Fin n) (hedge : ∀ x, f (d.linkDiagram.edge x) = f x)
    (hopp : ∀ c q, f (c, q + 2) = f (c, q)) :
    ∃ d₁ : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] [],
      d₁.redirect (fun _ => ()) (fun _ => false) = d ∧
      (∀ c, d₁.crossingLabels[c.1]? = some (f (c, 1), f (c, 0))) ∧
      ∀ j, ∃ x ∈ d₁.slices, ∃ e ∈ x.src ++ x.tgt, e.1 = g j := by
  rcases n with _ | n
  · have hs : d.slices = [] := by
      by_contra h
      have := (d.numComponents_pos h).trans_le d.numComponents_le
      rw [show d.linkDiagram.toUnorientedDiagram.numComponents = 0 from hn] at this
      exact lt_irrefl 0 this
    exact ⟨⟨[], rfl⟩, SlicedTangle.ext hs.symm, fun c => (f (c, 0)).elim0, fun j => (g j).elim0⟩
  · exact exists_redirect_eq d f g hedge hopp

/-- A closed sliced diagram that draws a framed link has a numbering: a numbered diagram of the
link that becomes the diagram when the numbers are forgotten. -/
theorem exists_isNumberedDiagram {F : SpatialFramedLink}
    {d : SlicedTangle Unit (NoCoupon Unit) [] []} (h : d.linkDiagram.RepresentsFramed F) :
    ∃ d₁ : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
      d₁.IsNumberedDiagram ∧ d₁.colourStrands (fun _ => ()) = d := by
  classical
  obtain ⟨L, hL, e, hiso⟩ := h
  obtain ⟨hgen, strand, hvia⟩ := hL
  have hn : d.linkDiagram.numComponents = F.numComponents :=
    (LinkDiagram.IsProjectionOf.numComponents_eq ⟨hgen, strand, hvia⟩).trans
      (Fin.equiv_iff_eq.1 ⟨e⟩)
  have hcard : Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i} =
      d.linkDiagram.numFreeCircles := hvia.2.2.2.2.symm
  let ι := (Finite.equivFinOfCardEq hcard).symm
  let f : Fin d.linkDiagram.numCrossings × Fin 4 → Fin F.numComponents := fun x =>
    e (strand (x.1, LinkDiagram.isUpper x)).1
  have hedge : ∀ x, f (d.linkDiagram.edge x) = f x := fun x => by
    have key : ∀ z : Fin d.linkDiagram.numCrossings × Bool,
        f (d.linkDiagram.edge (z.1, d.linkDiagram.outSlot z.1 z.2)) =
          f (z.1, d.linkDiagram.outSlot z.1 z.2) := fun z => by
      obtain ⟨c', b', he, hc, -⟩ := hvia.2.2.2.1 z.1 z.2
      rw [he]
      simp only [f, LinkDiagram.isUpper_inSlot, LinkDiagram.isUpper_outSlot]
      exact congrArg e hc
    obtain ⟨z, rfl | rfl⟩ := LinkDiagram.exists_outgoing x
    · exact key z
    · rw [d.linkDiagram.edge_edge]
      exact (key z).symm
  have hopp : ∀ c q, f (c, q + 2) = f (c, q) := fun c q => by
    fin_cases q <;> rfl
  obtain ⟨d₁, hd, hlab, hocc⟩ := exists_lift d hn f (fun j => e (ι j).1) hedge hopp
  refine ⟨d₁, ?_, (colourStrands_eq_redirect _ d₁).trans hd⟩
  subst hd
  have hlen : ∀ c : Fin d₁.linkDiagram.numCrossings, c.1 < d₁.crossingLabels.length := fun c => by
    rw [d₁.length_crossingLabels]
    exact c.2
  obtain ⟨E, hE, hfree, hsign, hEedge⟩ := linkDiagram_redirect (fun _ => ()) (fun _ => false) d₁
    (fun c => (d₁.crossingLabels[c.1]'(hlen c)).1) (fun c => (d₁.crossingLabels[c.1]'(hlen c)).2)
    fun c => List.getElem?_eq_getElem (hlen c)
  have hsign' : ∀ c, (d₁.redirect (fun _ => ()) fun _ => false).linkDiagram.isPositive (E c) =
      d₁.linkDiagram.isPositive c := fun c => by simpa using hsign c
  have hedge' : ∀ x, Prod.map E _root_.id (d₁.linkDiagram.edge x) =
      (d₁.redirect (fun _ => ()) fun _ => false).linkDiagram.edge (Prod.map E _root_.id x) :=
    fun x => by simpa [Prod.map] using (hEedge x).symm
  let V := (hvia.visits hgen).renumber E.symm hfree.symm
    (fun c => by simpa using (hsign' (E.symm c)).symm) fun x => by
      obtain ⟨y, rfl⟩ : ∃ y, Prod.map E _root_.id y = x :=
        ⟨(E.symm x.1, x.2), by simp⟩
      rw [← hedge']
      simp [Prod.map]
  refine ⟨L, hgen, V.strand, e, V.isProjectionVia, hiso, fun c => ?_, fun i => ?_⟩
  · have := hlab (E c)
    rw [hE] at this
    refine this.trans ?_
    simp [V, LinkDiagram.Visits.renumber, LinkDiagram.IsProjectionVia.visits, f,
      LinkDiagram.isUpper]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    by_cases hi : ∀ x, (strand x).1 ≠ i
    · obtain ⟨x, hx, a, ha, hai⟩ := hocc (ι.symm ⟨i, hi⟩)
      exact ⟨x, hx, a, ha, by simpa using hai⟩
    · push Not at hi
      obtain ⟨⟨c, b⟩, rfl⟩ := hi
      refine d₁.exists_end_of_mem_crossingLabels (List.mem_of_getElem? (hlab c)) _ ?_
      cases b
      exacts [Or.inr rfl, Or.inl rfl]

/-- Reversing the strands with chosen numbers in a numbered diagram gives a numbered diagram of the
link with these components reversed. -/
theorem IsNumberedDiagram.redirect {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h : d.IsNumberedDiagram) (s : Fin F.numComponents → Bool) :
    IsNumberedDiagram (F := F.reverseComponents s) (d.redirect _root_.id s) := by
  obtain ⟨L, hgen, strand, e, hvia, hiso, hlab, hocc⟩ := h
  let r : Fin L.numComponents → Bool := s ∘ e
  have hlist := hvia.isCrossingList hgen
  obtain ⟨D', E, e₂, hD', he₂, hv', hs', hfree', hsign, hedge⟩ :=
    LinkDiagram.IsProjectionOf.exists_reverseComponents_crossingList ⟨hgen, strand, hvia⟩ hlist
      (e₁ := Equiv.refl _) hvia.followsOrder hvia.2.2.2.2 (fun c => (hvia.2.2.1 c).2.2) r
  obtain ⟨hgen', w, hw⟩ := hD'
  obtain ⟨e₃, hv₃, -, hs₃, hsame⟩ := LinkDiagram.exists_equiv_of_visits hw.followsOrder
    (hw.isCrossingList hgen') hw.2.2.2.2 (fun c => (hw.2.2.1 c).2.2)
    (hlist.reverseComponents r)
  -- the two listings of the crossings of the reversed link differ by a symmetry of its code
  let φ : Fin D'.numCrossings ≃ Fin D'.numCrossings := e₃.trans e₂.symm
  have hφE : ∀ c, φ c = E (e₃ c) := fun c => e₂.injective (by simp [φ, he₂])
  have hφpos : ∀ c, D'.isPositive (φ c) = D'.isPositive c := fun c => by
    rw [Bool.eq_iff_iff, hs', hs₃]
    simp [φ]
  have hk : LinkDiagram.KeepsOrder ((fun y => Link.reverseParam r (strand y)) ∘ Prod.map e₃ _root_.id)
      ((fun y => Link.reverseParam r (strand y)) ∘ Prod.map e₂ _root_.id) (Prod.map φ _root_.id) :=
    ⟨fun x y => by simp [φ, Prod.map], fun x y z _ _ h => by simpa [φ, Prod.map] using h⟩
  have hout : ∀ x : Fin D'.numCrossings × Bool,
      Prod.map φ _root_.id (D'.edge (x.1, D'.outSlot x.1 x.2)) =
        D'.edge (φ x.1, D'.outSlot x.1 x.2) := fun x => by
    obtain ⟨y, hy, -⟩ := hv₃.2 x
    have := hk.edge_eq hv₃ hv' (fun z => ⟨(φ.symm z.1, z.2), by simp⟩) hy
    rw [hy]
    simp only [Prod.map, id_eq] at this ⊢
    simp only [LinkDiagram.outSlot, LinkDiagram.inSlot, hφpos] at this ⊢
    exact this.symm
  have hφedge : ∀ x, Prod.map φ _root_.id (D'.edge x) = D'.edge (Prod.map φ _root_.id x) := fun x => by
    obtain ⟨z, rfl | rfl⟩ := LinkDiagram.exists_outgoing x
    · exact hout z
    · rw [D'.edge_edge, hout, D'.edge_edge]
      rfl
  -- the code of the reversed diagram
  obtain ⟨e₀, he₀, hfree₀, hsign₀, hedge₀⟩ := linkDiagram_redirect _root_.id s d
    (fun c => e (strand (c, true)).1) (fun c => e (strand (c, false)).1) hlab
  let V := (hw.visits hgen').renumber (D' := (d.redirect _root_.id s).linkDiagram) (e₃.trans e₀)
    (hfree'.symm.trans hfree₀) (fun c => by
      rw [← hφpos c, hφE, Equiv.trans_apply, hsign₀, hsign]
      simp only [r, Function.comp_apply, Equiv.refl_apply]
      cases d.linkDiagram.isPositive (e₃ c) <;> cases s (e (strand (e₃ c, true)).1) <;>
        cases s (e (strand (e₃ c, false)).1) <;> rfl)
    fun x => by
      -- carry the slot over to the code of `d`, whose edges are known
      obtain ⟨y, hy⟩ : ∃ y, UnorientedDiagram.slotEquiv E (fun c => r (strand (c, false)).1) y =
          Prod.map φ _root_.id x := Equiv.surjective _ _
      have hye : UnorientedDiagram.slotEquiv E (fun c => r (strand (c, false)).1)
          (d.linkDiagram.edge y) = Prod.map φ _root_.id (D'.edge x) := by
        rw [hφedge, ← hy]
        exact hedge y
      have hcomp : ∀ (z : Fin d.linkDiagram.numCrossings × Fin 4)
          (z' : Fin D'.numCrossings × Fin 4),
          UnorientedDiagram.slotEquiv E (fun c => r (strand (c, false)).1) z = Prod.map φ _root_.id z' →
          Prod.map (e₃.trans e₀) _root_.id z' =
            (e₀ z.1, z.2 + if s (e (strand (z.1, false)).1) then 2 else 0) := fun z z' hz => by
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
        have h₁' : z.1 = e₃ z'.1 := E.injective (h₁.trans (hφE _))
        exact Prod.ext (congrArg e₀ h₁'.symm) h₂.symm
      rw [hcomp y x hy, hcomp _ _ hye]
      exact (hedge₀ y).symm
  refine ⟨L.reverseComponents r, hgen', V.strand, e, V.isProjectionVia,
    (L.blackboard_reverseComponents_isIsotopicVia r hgen.immersed hgen'.immersed).trans
      (hiso.reverseComponents s), fun c => ?_, fun i => ?_⟩
  · obtain ⟨c₀, rfl⟩ := e₀.surjective c
    have hcomp : ∀ b, (w (e₃.symm c₀, b)).1 = (strand (c₀, b)).1 := fun b => by
      have := (hsame (e₃.symm c₀, b)).1
      simpa [Prod.map, Link.reverseParam] using this
    have hlab₀ : (d.redirect _root_.id s).crossingLabels[(e₀ c₀).1]? =
        some (e (strand (c₀, true)).1, e (strand (c₀, false)).1) := by
      rw [crossingLabels_redirect, List.getElem?_map, he₀, hlab]
      rfl
    refine hlab₀.trans ?_
    simp [V, LinkDiagram.Visits.renumber, LinkDiagram.IsProjectionVia.visits, hcomp]
    rfl
  · obtain ⟨x, hx, a, ha, rfl⟩ := hocc i
    have := List.mem_map_of_mem (f := redirectEnd _root_.id s) ha
    rw [List.map_append, ← Slice.src_redirect, ← Slice.tgt_redirect] at this
    exact ⟨x.redirect _root_.id s, List.mem_map.2 ⟨x, hx, rfl⟩, _, this, rfl⟩

end SlicedTangle

/-- A sliced diagram drawing an unoriented framed link draws, with its own directions, the link
with some components reversed. -/
theorem SlicedTangle.exists_representsFramed_reverseComponents
    {d : SlicedTangle Unit (NoCoupon Unit) [] []} {L : SpatialFramedLink}
    (h : d.linkDiagram.toUnorientedDiagram.RepresentsFramed L) :
    ∃ r : Fin L.numComponents → Bool, d.linkDiagram.RepresentsFramed (L.reverseComponents r) := by
  obtain ⟨D, hiso, r, M, hM, e, he⟩ := h
  obtain ⟨r', hr'⟩ := hM.exists_isProjectionOf_of_isIso hiso
  let s : Fin L.numComponents → Bool := r' ∘ e.symm
  have hs : s ∘ e = r' := funext fun i => congrArg r' (e.symm_apply_apply i)
  have hflip : ((M.blackboard hM.1.immersed).reverseComponents r').IsIsotopic
      (L.reverseComponents fun i => r i ^^ s i) := by
    rw [← SpatialFramedLink.reverseComponents_reverseComponents L r s, ← hs]
    exact ⟨_, SpatialFramedLink.IsIsotopicVia.reverseComponents he s⟩
  exact ⟨_, _, hr', (M.blackboard_reverseComponents_isIsotopic r' hM.1.immersed
    hr'.1.immersed).trans hflip⟩

end Canon
