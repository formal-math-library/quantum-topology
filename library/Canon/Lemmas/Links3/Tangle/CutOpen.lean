/-
Tangle diagrams cut open along arcs.
-/
import Canon.Lemmas.Links3.Tangle.JoinedEnds

/-!
# Tangle diagrams cut open

A tangle diagram is recovered from the diagram obtained by cutting it open along some of its arcs,
by joining the new end points again.  On raw codes a diagram that has been cut open is recognised by
a label on each end of an arc: a place in the uncut diagram.

## Main definition

* `Published3.Links.TangleMoves.IsPiece`: a part of a code, cut open.

## Main result

* `Published3.Links.TangleMoves.IsPiece.exists_joinsVia`: a code is recovered by joining end points.
-/

open TangleB RawPD Diagram

namespace Published3.Links.TangleMoves

variable {a b c d : ℕ}

/-- The code `D` is **a part of the code `E`, cut open** along some of the arcs of `E`.  The
crossing `k` of `D` is the crossing `f k` of `E`, with its ends turned by `r k`.  Each end `u` of an
arc of `D` has a label `F u`, an end of an arc of `E`: the arc of `D` at `u` is the arc of `E` at
`F u` or a part of it.  So an end point of `D` at which an arc of `E` has been cut is labelled by
the end that this arc has beyond the cut.  Different end points have different labels, and an arc
between two end points of `D` is an arc between two end points of `E`. -/
structure IsPiece (E : RawPD a b) (D : RawPD c d) (f : D.Crossing → E.Crossing)
    (r : D.Crossing → ZMod 4) (F : D.Dart → E.Dart) : Prop where
  /-- Different crossings of the part are different crossings. -/
  injective : Function.Injective f
  /-- The label of an end at a crossing is this end. -/
  apply_inl : ∀ x, F (Sum.inl x) = Sum.inl (f x.1, x.2 + r x.1)
  /-- The labels follow the arcs. -/
  apply_edge : ∀ u, F (D.edge u) = E.edge (F u)
  /-- Different end points have different labels. -/
  inr_injective : ∀ q q', F (Sum.inr q) = F (Sum.inr q') → q = q'
  /-- An arc between two end points is an arc between end points. -/
  apply_inr : ∀ q q', D.edge (Sum.inr q) = Sum.inr q' → ∃ p, F (Sum.inr q) = Sum.inr p
  /-- The same strands are in front. -/
  isOver : ∀ x : D.Crossing × ZMod 4, D.isOver x = E.isOver (f x.1, x.2 + r x.1)

/-- A finite set with a pairing, as a list of pairs. -/
theorem exists_pairPoints {α : Type*} [DecidableEq α] {f : α → α} (s : Finset α)
    (h₁ : ∀ x ∈ s, f x ∈ s) (h₂ : ∀ x ∈ s, f (f x) = x) (h₃ : ∀ x ∈ s, f x ≠ x) :
    ∃ L : List (α × α), (pairPoints L).Nodup ∧ (∀ x, x ∈ pairPoints L ↔ x ∈ s) ∧
      ∀ p ∈ L, p.2 = f p.1 := by
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨[], List.nodup_nil, by simp [pairPoints], by simp⟩
    have hmem (y : α) : y ∈ (s.erase x).erase (f x) ↔ y ≠ f x ∧ y ≠ x ∧ y ∈ s := by
      simp
    obtain ⟨L, hL, hL', hL''⟩ := ih ((s.erase x).erase (f x))
      ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx))
      (fun y hy => by
        rw [hmem] at hy ⊢
        refine ⟨fun h => hy.2.1 ?_, fun h => hy.1 ?_, h₁ y hy.2.2⟩
        · rw [← h₂ y hy.2.2, h, h₂ x hx]
        · rw [← h, h₂ y hy.2.2])
      (fun y hy => h₂ y ((hmem y).1 hy).2.2) fun y hy => h₃ y ((hmem y).1 hy).2.2
    refine ⟨(x, f x) :: L, ?_, fun y => ?_, ?_⟩
    · have h : pairPoints ((x, f x) :: L) = x :: f x :: pairPoints L := rfl
      rw [h, List.nodup_cons, List.nodup_cons, List.mem_cons, hL', hL', hmem, hmem]
      exact ⟨fun h => h.elim (h₃ x hx).symm fun h => h.2.1 rfl, fun h => h.1 rfl, hL⟩
    · have h : pairPoints ((x, f x) :: L) = x :: f x :: pairPoints L := rfl
      rw [h, List.mem_cons, List.mem_cons, hL', hmem]
      constructor
      · rintro (rfl | rfl | h)
        exacts [hx, h₁ x hx, h.2.2]
      · intro hy
        by_cases h : y = x
        · exact Or.inl h
        · by_cases h' : y = f x
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨h', h, hy⟩)
    · rintro p (_ | ⟨_, hp⟩)
      · rfl
      · exact hL'' p hp

/-- The points of the pairs of a list after a map. -/
theorem pairPoints_map {α β : Type*} (φ : α → β) (l : List (α × α)) :
    pairPoints (l.map (Prod.map φ φ)) = (pairPoints l).map φ := by
  rw [pairPoints, List.flatMap_map, pairPoints, List.map_flatMap]
  rfl

section CutPairs

variable {α β : Type*} [DecidableEq α] {f : α → α}

/-- A pairing with pairs cut out is a pairing. -/
theorem cutPairs_cutPairs (h₂ : ∀ x, f (f x) = x) :
    ∀ (l : List (α × α)) (x : α), cutPairs f l (cutPairs f l x) = x := by
  intro l
  induction l generalizing f with
  | nil => exact h₂
  | cons p l ih => exact ih (detach_detach h₂ p.1 p.2)

/-- The points that have been cut out are partners of one another. -/
theorem cutPairs_notMem (h₂ : ∀ x, f (f x) = x) (h : ∀ x, f x ≠ x) {l : List (α × α)}
    (hl : (pairPoints l).Nodup) {x : α} (hx : x ∉ pairPoints l) :
    cutPairs f l x ∉ pairPoints l := by
  induction l generalizing f with
  | nil => exact List.not_mem_nil
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    have h' : pairPoints ((y, z) :: l) = y :: z :: pairPoints l := rfl
    rw [h', List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hl
    rw [h', List.mem_cons, List.mem_cons, not_or, not_or] at hx ⊢
    have h₃ := detach_detach h₂ y z
    have hy : cutPairs f ((y, z) :: l) y = z :=
      (cutPairs_of_notMem h₃ hl.1.2 ((detach_left h₂ h hl.1.1).symm ▸ hl.2.1)).trans
        (detach_left h₂ h hl.1.1)
    have h₄ := cutPairs_cutPairs h₂ ((y, z) :: l)
    exact ⟨fun h => hx.2.1 ((h₄ x).symm.trans ((congrArg _ h).trans hy)),
      fun h => hx.1 ((h₄ x).symm.trans ((congrArg _ (h.trans hy.symm)).trans (h₄ y))),
      ih h₃ (detach_ne h y z) hl.2.2 hx.2.2⟩

/-- If no arc joins two of the points that are cut out, then no closed curve appears. -/
theorem cutCount_eq_zero (h₂ : ∀ x, f (f x) = x) {l : List (α × α)} (hl : (pairPoints l).Nodup)
    (h : ∀ x ∈ pairPoints l, f x ∉ pairPoints l) : cutCount f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    have h' : pairPoints ((y, z) :: l) = y :: z :: pairPoints l := rfl
    rw [h', List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at hl
    simp only [h', List.mem_cons, not_or, forall_eq_or_imp] at h
    rw [cutCount, if_neg h.1.2.1, Nat.zero_add]
    refine ih (detach_detach h₂ y z) hl.2.2 fun x hx => ?_
    have hx' := h.2.2 x hx
    rw [detach_of_pair h₂ rfl (fun h : x = y => hl.1.2 (h ▸ hx)) hx'.1
      (fun h : x = z => hl.2.1 (h ▸ hx)) hx'.2.1]
    exact hx'.2.2

/-- Labels that follow the arcs of a pairing and the pairs that are cut out follow the arcs
afterwards. -/
theorem label_cutPairs (h₂ : ∀ x, f (f x) = x) (h : ∀ x, f x ≠ x) {σ : β → β}
    (hσ : ∀ y, σ (σ y) = y) (hσ' : ∀ y, σ y ≠ y) {F : α → β} (hF : ∀ x, F (f x) = σ (F x))
    {l : List (α × α)} (hl : ∀ p ∈ l, F p.2 = σ (F p.1)) (x : α) :
    F (cutPairs f l x) = σ (F x) := by
  induction l generalizing f with
  | nil => exact hF x
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    have hyz : F z = σ (F y) := hl _ List.mem_cons_self
    have hyz' : F y = σ (F z) := by rw [hyz, hσ]
    have hne : y ≠ z := fun h => hσ' (F y) (hyz.symm.trans (congrArg F h.symm))
    refine ih (detach_detach h₂ y z) (detach_ne h y z) (fun x => ?_)
      fun p hp => hl p (List.mem_cons_of_mem _ hp)
    rw [detach_eq_ite h₂ h hne]
    split_ifs with h₁ h₃ h₄ h₅
    · rw [h₁, hyz]
    · rw [h₃, hyz']
    · rw [h₄, hF, hF, hσ, hyz']
    · rw [h₅, hF, hF, hσ, hyz]
    · exact hF x

end CutPairs

/-- **A diagram is recovered from the diagram cut open** by joining end points.  Here the part `D`
has all crossings of the code `E`, all its closed components without crossings, and all its arcs
between end points. -/
theorem IsPiece.exists_joinsVia {E : RawPD a b} {D : RawPD c d} {e : D.Crossing ≃ E.Crossing}
    {r : D.Crossing → ZMod 4} {F : D.Dart → E.Dart} (h : IsPiece E D e r F)
    (hF : ∀ p, ∃ q, F (Sum.inr q) = Sum.inr p) (hl : E.loops = D.loops) :
    ∃ (L : List ((Fin c ⊕ Fin d) × (Fin c ⊕ Fin d))) (g : Fin a ⊕ Fin b → Fin c ⊕ Fin d),
      (pairPoints L).Nodup ∧ Function.Injective g ∧ (∀ q, q ∈ pairPoints L ↔ ∀ p, g p ≠ q) ∧
        JoinsVia D L g E e.symm (fun k => -r (e.symm k)) ∧
        ∀ u, F (placeDart e.symm (fun k => -r (e.symm k)) g u) = u := by
  choose g hg using hF
  -- the end at a crossing with a given label
  have hinl (x : E.Crossing × ZMod 4) :
      F (Sum.inl (e.symm x.1, x.2 + -r (e.symm x.1))) = Sum.inl x := by
    rw [h.apply_inl]
    exact congrArg Sum.inl (Prod.ext (e.apply_symm_apply x.1) (neg_add_cancel_right x.2 _))
  have hinj {x y : D.Crossing × ZMod 4} (hxy : F (Sum.inl x) = F (Sum.inl y)) : x = y := by
    rw [h.apply_inl, h.apply_inl] at hxy
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inl_injective hxy)
    obtain ⟨k, i⟩ := x
    obtain rfl : k = y.1 := e.injective h₁
    exact Prod.ext rfl (add_right_cancel (G := ZMod 4) h₂)
  have hend (q : Fin c ⊕ Fin d) {x : E.Crossing × ZMod 4} (hq : F (Sum.inr q) = Sum.inl x) :
      ∃ y, D.edge (Sum.inr q) = Sum.inl y := by
    rcases hy : D.edge (Sum.inr q) with y | q'
    · exact ⟨y, rfl⟩
    · obtain ⟨p, hp⟩ := h.apply_inr q q' hy
      exact absurd (hq.symm.trans hp) Sum.inl_ne_inr
  -- the other end point at a cut
  have hcut (q : Fin c ⊕ Fin d) {x : E.Crossing × ZMod 4} (hq : F (Sum.inr q) = Sum.inl x) :
      ∃ q', F (Sum.inr q') = E.edge (F (Sum.inr q)) ∧ ∃ y, F (Sum.inr q') = Sum.inl y := by
    obtain ⟨y, hy⟩ := hend q hq
    have hy' := h.apply_edge (Sum.inr q)
    rw [hy, h.apply_inl] at hy'
    have hx := h.apply_edge (Sum.inl (e.symm x.1, x.2 + -r (e.symm x.1)))
    rw [hinl, ← hq, ← hy'] at hx
    rcases hz : D.edge (Sum.inl (e.symm x.1, x.2 + -r (e.symm x.1))) with z | q'
    · rw [hz, ← h.apply_inl] at hx
      have hz' := congrArg D.edge (hz.trans ((congrArg Sum.inl (hinj hx)).trans hy.symm))
      rw [D.edge_edge, D.edge_edge] at hz'
      exact absurd hz' Sum.inl_ne_inr
    · rw [hz] at hx
      exact ⟨q', hx.trans hy', _, hx⟩
  have hcut' (q : Fin c ⊕ Fin d) : ∃ q', (∃ x, F (Sum.inr q) = Sum.inl x) →
      F (Sum.inr q') = E.edge (F (Sum.inr q)) ∧ ∃ y, F (Sum.inr q') = Sum.inl y := by
    by_cases hq : ∃ x, F (Sum.inr q) = Sum.inl x
    · obtain ⟨x, hx⟩ := hq
      obtain ⟨q', hq'⟩ := hcut q hx
      exact ⟨q', fun _ => hq'⟩
    · exact ⟨q, fun h => absurd h hq⟩
  choose f hf using hcut'
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := exists_pairPoints
    (Finset.univ.filter fun q => ∃ x, F (Sum.inr q) = Sum.inl x) (f := f)
    (fun q hq => by
      rw [Finset.mem_filter_univ] at hq ⊢
      exact (hf q hq).2)
    (fun q hq => by
      rw [Finset.mem_filter_univ] at hq
      refine h.inr_injective _ _ ?_
      rw [(hf _ (hf q hq).2).1, (hf q hq).1, E.edge_edge])
    fun q hq hq' => by
      rw [Finset.mem_filter_univ] at hq
      have h' := (hf q hq).1
      rw [hq'] at h'
      exact E.edge_ne _ h'.symm
  have hL₂' (q : Fin c ⊕ Fin d) : q ∈ pairPoints L ↔ ∃ x, F (Sum.inr q) = Sum.inl x := by
    rw [hL₂, Finset.mem_filter_univ]
  have hpts : pairPoints (endPairs D L) = (pairPoints L).map Sum.inr := pairPoints_map _ L
  have hnodup : (pairPoints (endPairs D L)).Nodup := hpts ▸ hL₁.map Sum.inr_injective
  have hmem (u : D.Dart) : u ∈ pairPoints (endPairs D L) ↔ ∃ q, u = Sum.inr q ∧
      ∃ x, F (Sum.inr q) = Sum.inl x := by
    rw [hpts, List.mem_map]
    exact ⟨fun ⟨q, hq, h⟩ => ⟨q, h.symm, (hL₂' q).1 hq⟩,
      fun ⟨q, h, hq⟩ => ⟨q, (hL₂' q).2 hq, h.symm⟩⟩
  -- the ends of arcs that are not joined are those of the code `E`
  set φ : E.Dart → D.Dart := placeDart e.symm (fun k => -r (e.symm k)) g with hφ
  have hFφ (u : E.Dart) : F (φ u) = u := by
    rcases u with x | p
    exacts [hinl x, hg p]
  have hφF (u : D.Dart) (hu : u ∉ pairPoints (endPairs D L)) : φ (F u) = u := by
    rcases u with x | q
    · rw [h.apply_inl]
      refine congrArg Sum.inl (Prod.ext (e.symm_apply_apply x.1) ?_)
      change x.2 + r x.1 + -r (e.symm (e x.1)) = x.2
      rw [e.symm_apply_apply, add_neg_cancel_right]
    · rcases hq : F (Sum.inr q) with x | p
      · exact absurd ((hmem _).2 ⟨q, rfl, x, hq⟩) hu
      · exact congrArg Sum.inr (h.inr_injective _ _ ((hg p).trans hq.symm))
  have hφL (u : E.Dart) : φ u ∉ pairPoints (endPairs D L) := by
    rw [hmem]
    rintro ⟨q, hq, x, hx⟩
    rw [← hq, hFφ] at hx
    rw [hx] at hq
    exact Sum.inl_ne_inr hq
  refine ⟨L, g, hL₁, fun p p' hp => ?_, fun q => ?_, ⟨?_, fun u => ?_, fun x => ?_⟩, hFφ⟩
  · exact Sum.inr_injective
      ((hg p).symm.trans ((congrArg (fun q => F (Sum.inr q)) hp).trans (hg p')))
  · rw [hL₂']
    constructor
    · rintro ⟨x, hx⟩ p rfl
      exact Sum.inl_ne_inr (hx.symm.trans (hg p))
    · intro hq
      rcases hx : F (Sum.inr q) with x | p
      · exact ⟨x, rfl⟩
      · exact absurd (h.inr_injective _ _ ((hg p).trans hx.symm)) (hq p)
  · rw [hl, cutCount_eq_zero D.edge_edge hnodup, Nat.add_zero]
    intro u hu
    obtain ⟨q, rfl, x, hx⟩ := (hmem u).1 hu
    obtain ⟨y, hy⟩ := hend q hx
    rw [hy, hmem]
    rintro ⟨q, hq, -⟩
    exact Sum.inl_ne_inr hq
  · rw [← hφF _ (cutPairs_notMem D.edge_edge D.edge_ne hnodup (hφL u)),
      label_cutPairs D.edge_edge D.edge_ne E.edge_edge E.edge_ne h.apply_edge ?_, hFφ]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hq' : ∃ x, F (Sum.inr q.1) = Sum.inl x :=
      (hL₂' _).1 (List.mem_flatMap.2 ⟨q, hq, List.mem_cons_self⟩)
    exact (congrArg (fun q => F (Sum.inr q)) (hL₃ q hq)).trans (hf _ hq').1
  · rw [h.isOver]
    exact congrArg E.isOver (Sum.inl_injective ((h.apply_inl _).symm.trans (hinl x)))

end Published3.Links.TangleMoves
