import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.TwistedUnknotDiagram
import Canon.Other.Proofs.QuantumInvariant.RTInvariant

/-!
# Numbered diagrams of framed links

A numbered diagram presents its framed link with the components labelled apart, has one pair of
labels at every crossing, and its crossings of a label with itself give the framing numbers. The
one circle and the kinked circle are numbered diagrams of the flat and the twisted unknot, and
the closure of two half twists of two strands is one of the Hopf link, with either numbering.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- Being the projection of a link means being it by some placing of the strands. -/
theorem isProjectionOf_iff_exists_via :
    D.IsProjectionOf L ↔ L.IsGeneric ∧ ∃ strand, D.IsProjectionVia L strand :=
  Iff.rfl

/-- A placing of the strands, under the names of `Visits`. -/
def IsProjectionVia.visits {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hL : L.IsGeneric) (h : D.IsProjectionVia L strand) : D.Visits L where
  generic := hL
  strand := strand
  injective := h.1
  mem_range := h.2.1
  meets c := (h.2.2.1 c).1
  higher c := (h.2.2.1 c).2.1
  positive c := (h.2.2.1 c).2.2
  next := h.2.2.2.1
  free := h.2.2.2.2

theorem Visits.isProjectionVia (V : D.Visits L) : D.IsProjectionVia L V.strand :=
  ⟨V.injective, V.mem_range, fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩

end LinkDiagram

namespace SlicedTangle

variable {κ : Type*}

theorem PartialCode.fst_addSlice {s : List (TangleEnd κ)} (x : Slice κ (NoCoupon κ))
    (p : PartialCode s x.src) :
    (addSlice x p).1 = p.1 + ([x].filterMap Slice.crossingLabels).length := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | _ => rfl

theorem PartialCode.fst_addWord {s : List (TangleEnd κ)} :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      (p : PartialCode s t), (addWord w h p).1 = p.1 + (w.filterMap Slice.crossingLabels).length
  | t, u, [], h, p => by cases h; rfl
  | t, u, x :: w, h, p => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    show (addWord w h₂ (addSlice x p)).1 = _
    rw [fst_addWord w h₂, fst_addSlice, add_assoc, ← List.length_append,
      ← List.filterMap_append, List.singleton_append]

/-- There is one pair of labels for each crossing of the code. -/
theorem length_crossingLabels (d : SlicedTangle κ (NoCoupon κ) [] []) :
    d.crossingLabels.length = d.linkDiagram.numCrossings := by
  show _ = ((PartialCode.initial []).addWord d.slices d.isPath).1
  rw [PartialCode.fst_addWord]
  exact (Nat.zero_add _).symm

end SlicedTangle

namespace SpatialFramedLink

theorem IsIsotopicVia.isIsotopic {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e) :
    F.IsIsotopic G :=
  let ⟨ψ, g, H, K⟩ := h
  ⟨e, ψ, g, H, K⟩

theorem isIsotopicVia_refl (F : SpatialFramedLink) : F.IsIsotopicVia F (Equiv.refl _) :=
  ⟨.refl, fun _ => .id, fun _ _ => rfl, fun i => by
    simpa [AmbientIsotopy.refl, CircleReparam.id] using (F.isFraming i).homotopic_refl⟩

theorem IsIsotopicVia.framingNumber_eq {F G : SpatialFramedLink}
    {e : Fin F.numComponents ≃ Fin G.numComponents} (h : F.IsIsotopicVia G e)
    (i : Fin F.numComponents) : G.framingNumber (e i) = F.framingNumber i :=
  let ⟨ψ, g, H, K⟩ := h
  framingNumber_eq_of_isotopy e ψ g H K i

end SpatialFramedLink

namespace SlicedTangle

variable {F : SpatialFramedLink}
  {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}

theorem IsNumberedDiagram.representsFramed (h : d.IsNumberedDiagram) :
    d.linkDiagram.RepresentsFramed F :=
  let ⟨L, hL, strand, _, hP, hiso, _⟩ := h
  ⟨L, ⟨hL, strand, hP⟩, hiso.isIsotopic⟩

/-- The labels of a numbered diagram are those of the components of the link that it draws. -/
theorem IsNumberedDiagram.isComponentLabelled (h : d.IsNumberedDiagram) :
    d.IsComponentLabelled := by
  obtain ⟨L, hL, e, -⟩ := h.representsFramed
  obtain ⟨_, _, _, _, _, _, _, hocc⟩ := h
  have he : F.numComponents = L.numComponents := (Fin.equiv_iff_eq.1 ⟨e⟩).symm
  exact ⟨hL.numComponents_eq.trans he.symm,
    hocc⟩

/-- The framing number of the `i`-th component is the signed number of crossings at which both
strands carry the label `i`. -/
theorem IsNumberedDiagram.framingNumber_eq (h : d.IsNumberedDiagram) (i : Fin F.numComponents) :
    F.framingNumber i =
      ∑ c, if d.crossingLabels[c.1]? = some (i, i) then d.linkDiagram.sign c else 0 := by
  obtain ⟨L, hL, strand, e, hP, hiso, hlab, -⟩ := h
  let V := hP.visits hL
  obtain ⟨j, rfl⟩ := e.surjective i
  refine (hiso.framingNumber_eq j).trans ((V.framingNumber_blackboard j).trans ?_)
  exact Finset.sum_congr rfl fun c _ => if_congr (by simp [hlab c, V, LinkDiagram.IsProjectionVia.visits]) rfl rfl

/-- For a knot a diagram is numbered as soon as it draws the framed knot and has a strand. -/
theorem isNumberedDiagram_of_isKnot (hF : F.IsKnot)
    (hd : d.linkDiagram.RepresentsFramed F) (hne : ∃ x ∈ d.slices, x.src ++ x.tgt ≠ []) :
    d.IsNumberedDiagram := by
  have : Subsingleton (Fin F.numComponents) := by
    rw [show F.numComponents = 1 from hF]; infer_instance
  obtain ⟨L, hL, e, ψ, g, H, K⟩ := hd
  obtain ⟨V⟩ := hL.nonempty_visits
  refine ⟨L, V.generic, V.strand, e, V.isProjectionVia, ⟨ψ, g, H, K⟩, fun c => ?_, fun i => ?_⟩
  · rw [List.getElem?_eq_getElem (by rw [length_crossingLabels]; exact c.2)]
    exact congrArg some (Subsingleton.elim _ _)
  · obtain ⟨x, hx, hne⟩ := hne
    exact ⟨x, hx, _, List.head_mem hne, Subsingleton.elim _ _⟩

end SlicedTangle

namespace LinkDiagram.Visits

variable {D D' : LinkDiagram} {L : Link}

/-- The visits of a diagram with renumbered crossings. -/
def renumber (V : D.Visits L) (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (hfree : D.numFreeCircles = D'.numFreeCircles)
    (hpos : ∀ c, D'.isPositive (e c) = D.isPositive c)
    (he : ∀ x, Prod.map e id (D.edge x) = D'.edge (Prod.map e id x)) : D'.Visits L where
  generic := V.generic
  strand x := V.strand (e.symm x.1, x.2)
  injective x y h := by
    have := V.injective h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  mem_range p := by
    rw [← V.mem_range p]
    exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩,
      fun ⟨x, hx⟩ => ⟨(e x.1, x.2), by simpa using hx⟩⟩
  meets c := V.meets _
  higher c := V.higher _
  positive c := by
    have := hpos (e.symm c)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    exact V.positive _
  next c b := by
    obtain ⟨c', b', h₁, h₂⟩ := V.next (e.symm c) b
    refine ⟨e c', b', ?_, by simpa using h₂⟩
    have hout : D'.outSlot c b = D.outSlot (e.symm c) b := by
      simp only [LinkDiagram.outSlot, ← hpos (e.symm c), Equiv.apply_symm_apply]
    have hin : D'.inSlot (e c') b' = D.inSlot c' b' := by
      simp only [LinkDiagram.inSlot, hpos c']
    have := he (e.symm c, D.outSlot (e.symm c) b)
    rw [h₁] at this
    simpa [hout, hin] using this.symm
  free := by
    rw [← hfree, V.free]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun H x => H (e.symm x.1, x.2), fun H x => by simpa using H (e x.1, x.2)⟩

end LinkDiagram.Visits

namespace KnotExample

open SlicedTangle BottomTangleExamples CircleFraming

/-- The circle with its one label is a numbered diagram of the flat unknot. -/
theorem circle_isNumberedDiagram (up : Bool) :
    IsNumberedDiagram (F := flatUnknot)
      ((circle up).colourStrands fun _ => (0 : Fin 1)) := by
  refine isNumberedDiagram_of_isKnot rfl ?_ ⟨_, List.mem_cons_self ..,
    by revert up; decide⟩
  refine LinkDiagram.RepresentsFramed.of_isIso (D := LinkDiagram.circles 1) ?_
    ⟨by revert up; decide +kernel, finCongr (by revert up; decide +kernel),
      fun c => c.elim0, fun x => x.1.elim0⟩
  refine ⟨Link.unlink 1, circles_isProjectionOf_unlink 1, ?_⟩
  refine (SpatialFramedLink.isIsotopic_blackboard_of_framingNumber_eq (F := flatUnknot)
    (L := Link.unlink 1) _ (Link.isIsotopic_refl _) (fun i => ⟨0, fun s hs => ?_⟩)
    (fun i j => ?_)).symm
  · have h₁ := congrArg Prod.fst hs
    have h₂ := congrArg Prod.snd hs
    simp [Link.shadow, Link.unlink, Link.unitCircleAt] at h₁ h₂
    exact exists_int_of_cos_sin (by simpa using h₁.symm) (by simpa using h₂.symm)
  · rw [framingNumber_flatUnknot,
      (circles_isProjectionOf_unlink 1).framingNumber_blackboard_eq_writhe rfl j]
    rfl

/-- The circle with one negative kink is a numbered diagram of the unknot framed `-1`. -/
theorem kink_isNumberedDiagram :
    IsNumberedDiagram (F := twistedUnknot)
      ((kink false).colourStrands fun _ => (0 : Fin 1)) :=
  isNumberedDiagram_of_isKnot rfl
    (curlMirror_representsFramed_twistedUnknot.of_isIso
      ⟨by decide +kernel, finCongr (by decide +kernel), by decide +kernel, by decide +kernel⟩)
    ⟨_, List.mem_cons_self .., by decide⟩

/-- The closure of two half twists of two upward strands labelled `a` and `b`, the first label
on top at the lower crossing. -/
def numberedHopf {κ : Type*} (a b : κ) : SlicedTangle κ (NoCoupon κ) [] [] :=
  ⟨[⟨[], .cup (a, true), []⟩, ⟨[(a, true)], .cup (b, true), [(a, false)]⟩,
    ⟨[], .crossing (a, true) (b, true) true, [(b, false), (a, false)]⟩,
    ⟨[], .crossing (b, true) (a, true) true, [(b, false), (a, false)]⟩,
    ⟨[(a, true)], .cap (b, true), [(a, false)]⟩, ⟨[], .cap (a, true), []⟩],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem numberedHopf_code : ∀ (a b : Fin 2) (q : Bool),
    (LinkDiagram.hopfLink.numFreeCircles = (numberedHopf a b).linkDiagram.numFreeCircles) ∧
    let σ : Fin LinkDiagram.hopfLink.numCrossings ≃
        Fin (numberedHopf a b).linkDiagram.numCrossings :=
      if q then (Equiv.refl (Fin 2) : _) else (Equiv.swap 0 1 : Fin 2 ≃ Fin 2)
    (∀ c, (numberedHopf a b).linkDiagram.isPositive (σ c) =
        LinkDiagram.hopfLink.isPositive c) ∧
      ∀ x, Prod.map σ id (LinkDiagram.hopfLink.edge x) =
        (numberedHopf a b).linkDiagram.edge (Prod.map σ id x) := by
  decide +kernel

private theorem hopfLink_next : ∀ (c c' : Fin LinkDiagram.hopfLink.numCrossings) (o o' : Bool),
    LinkDiagram.hopfLink.edge (c, LinkDiagram.hopfLink.outSlot c o) =
      (c', LinkDiagram.hopfLink.inSlot c' o') → c'.1 = (c.1 + 1) % 2 ∧ o' = !o := by
  decide +kernel

/-- Numbered either way, the closure of two half twists is a numbered diagram of the Hopf link
with its blackboard framing. -/
theorem numberedHopf_isNumberedDiagram (a b : Fin 2) (hab : a ≠ b) :
    IsNumberedDiagram (F := hopfLink.blackboard hopfLink_isGeneric.immersed)
      (numberedHopf a b) := by
  obtain ⟨V⟩ := hopfDiagram_isProjectionOf_hopfLink.nonempty_visits
  let comp : Fin 2 → Bool → Fin 2 := fun c o => (V.strand (c, o)).1
  have hnext : ∀ c o, comp (c + 1) (!o) = comp c o := fun c o => by
    obtain ⟨c', o', h₁, h₂, -⟩ := V.next c o
    obtain ⟨hc, rfl⟩ := hopfLink_next c c' o o' h₁
    obtain rfl : c' = (c + 1 : Fin 2) := Fin.ext (hc.trans (Fin.val_add c (1 : Fin 2)).symm)
    exact h₂
  have hfree : ∀ i : Fin 2, ∃ x, (V.strand x).1 = i := fun i => by
    by_contra h
    push Not at h
    have h0 : Nat.card {i : Fin hopfLink.numComponents // ∀ x, (V.strand x).1 ≠ i} = 0 :=
      V.free.symm
    exact (Nat.card_pos_iff.2 ⟨⟨⟨i, h⟩⟩, inferInstance⟩).ne' h0
  have h10 : comp 1 true = comp 0 false := hnext 0 false
  have h11 : comp 1 false = comp 0 true := hnext 0 true
  have hne : comp 0 true ≠ comp 0 false := fun h => by
    have all : ∀ c o, comp c o = comp 0 true := fun c o => by
      fin_cases c <;> cases o <;> simp [h, h10, h11]
    have hall : ∀ i : Fin 2, i = comp 0 true := fun i => by
      obtain ⟨⟨c, o⟩, rfl⟩ := hfree i
      exact all c o
    exact absurd ((hall 0).trans (hall 1).symm) (by decide)
  obtain ⟨hf, hs, he⟩ := numberedHopf_code a b (decide (comp 0 true = a))
  let V' := V.renumber _ hf hs he
  refine ⟨hopfLink, V'.generic, V'.strand, Equiv.refl _, V'.isProjectionVia,
    SpatialFramedLink.isIsotopicVia_refl _, fun c => ?_, fun i => ?_⟩
  · have key : ∀ c : Fin 2, [(a, b), (b, a)][c.1]? = some
        (comp (Equiv.symm (if decide (comp 0 true = a) then Equiv.refl (Fin 2)
          else Equiv.swap 0 1) c) true,
        comp (Equiv.symm (if decide (comp 0 true = a) then Equiv.refl (Fin 2)
          else Equiv.swap 0 1) c) false) := by
      have cases2 : ∀ a b u v : Fin 2, a ≠ b → u ≠ v →
          if u = a then v = b else u = b ∧ v = a := by decide
      have := cases2 a b _ _ hab hne
      by_cases hu : comp 0 true = a
      · rw [if_pos hu] at this
        simp only [hu, decide_true, if_true, Fin.forall_fin_two]
        simp [hu, this, h10, h11]
      · rw [if_neg hu] at this
        simp only [hu, decide_false, Bool.false_eq_true, if_false, Fin.forall_fin_two]
        simp [this, h10, h11]
    exact key c
  · have two : ∀ a b i : Fin 2, a ≠ b → i = a ∨ i = b := by decide
    have := two a b i hab
    rcases this with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., (i, true), by simp [Slice.src, Slice.tgt,
        Generator.src, Generator.tgt], rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), (i, true), by simp [Slice.src,
        Slice.tgt, Generator.src, Generator.tgt], rfl⟩

end KnotExample

end Canon
