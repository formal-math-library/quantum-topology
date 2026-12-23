import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode

/-!
# A numbered diagram of a labelled closed braid

A labelled closure gives a numbered diagram of the framed link: a word of the braid, read from the
other side, coloured by the labels and closed up on its right.

## Main results

* `Canon.BraidGroup.IsLabelledClosure.exists_isNumberedDiagram`
-/

noncomputable section

namespace Canon.BraidWord

open SlicedTangle BraidGroup

universe u

variable {κ : Type u} {n : ℕ}

private theorem crossingLabels_cupsWord (s l r : List (TangleEnd κ)) :
    ((cupsWord s).map (Slice.whisker · l r)).filterMap Slice.crossingLabels = [] := by
  induction s generalizing l r with
  | nil => rfl
  | cons a s ih =>
    simpa [cupsWord, List.map_map, Function.comp_def, Slice.whisker, Slice.crossingLabels] using
      ih (l ++ [a]) (a.flip :: r)

private theorem crossingLabels_capsWord (s l r : List (TangleEnd κ)) :
    ((capsWord s).map (Slice.whisker · l r)).filterMap Slice.crossingLabels = [] := by
  induction s generalizing l r with
  | nil => rfl
  | cons a s ih =>
    simpa [capsWord, List.map_map, Function.comp_def, Slice.whisker, Slice.crossingLabels] using
      ih (l ++ [a]) (a.flip :: r)

/-- The colours above a letter read from the other side, by positions read from there. -/
theorem coloursAbove_rev (c : Fin (n + 1) → κ) (e : Fin (n + 1 - 1)) (q : Fin (n + 1)) :
    coloursAbove c e.rev q.rev = c (Equiv.swap (left e) (right e) q).rev := by
  refine congrArg c (Fin.ext ?_)
  have := e.isLt
  have := q.isLt
  simp only [left, right, Equiv.swap_apply_def, apply_ite Fin.rev, Fin.ext_iff,
    apply_ite Fin.val, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
  simp
  split_ifs <;> omega

private theorem toPerm_cons (l : Fin (n + 1 - 1) × Bool) (w : BraidWord (n + 1))
    (q : Fin (n + 1)) :
    toPerm (ofWord (l :: w : BraidWord (n + 1))) q =
      Equiv.swap (left l.1) (right l.1) (toPerm (ofWord w) q) := by
  refine (congrArg (fun β => toPerm β q) (ofWord_cons l w)).trans ?_
  cases l.2 <;> simp

/-- The colour at the top of a word read from the other side is that at the bottom in the position
to which the permutation of the braid takes it. -/
theorem topColours_map_rev : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ) (q : Fin (n + 1)),
    topColours c (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) q.rev =
      c (toPerm (ofWord w) q).rev
  | [], c, q => by
    rw [show ofWord ([] : BraidWord (n + 1)) = 1 from ofWord_nil, map_one]
    rfl
  | (e, b) :: w, c, q => by
    rw [List.map_cons, topColours_cons, topColours_map_rev w]
    refine (coloursAbove_rev c e _).trans ?_
    exact congrArg (fun x => c x.rev) (toPerm_cons (e, b) w q).symm

/-- The position at the top of a longer word. -/
theorem topOf_cons (l : Fin (n + 1 - 1) × Bool) (w : BraidWord (n + 1)) (k : ℕ) (p : Fin (n + 1)) :
    topOf (l :: w) (k + 1) p = Equiv.swap (left l.1) (right l.1) (topOf w k p) := by
  exact toPerm_cons l (w.take k) p

/-- The labels at the crossing number `k` of a word read from the other side: those of the strands
that come from the positions of its two slots, the upper one first. -/
theorem crossingLabels_wordSlices : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (k : Fin w.length),
    ((wordSlices c (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))).filterMap
      Slice.crossingLabels)[(k : ℕ)]? =
      some (c (topOf w k (w.slotPos (k, w.closureDiagram.inSlot k true))).rev,
        c (topOf w k (w.slotPos (k, w.closureDiagram.inSlot k false))).rev)
  | [], _, k => k.elim0
  | (e, b) :: w, c, ⟨0, _⟩ => by
    rw [List.map_cons, wordSlices_cons]
    cases b <;> simp [letterSlice, Slice.crossingLabels, topOf_zero, slotPos,
      slotIsRight, LinkDiagram.inSlot, closureDiagram, left, right] <;>
      constructor <;> congr 1 <;> ext <;> simp <;> omega
  | (e, b) :: w, c, ⟨k + 1, hk⟩ => by
    have ih := crossingLabels_wordSlices w (coloursAbove c (Fin.rev e)) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    show (_ :: (wordSlices (coloursAbove c e.rev)
      (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1))).filterMap
      Slice.crossingLabels)[k + 1]? = _
    rw [List.getElem?_cons_succ]
    refine ih.trans ?_
    rw [topOf_cons, topOf_cons, coloursAbove_rev, coloursAbove_rev]
    rfl

private theorem exists_mem_cupsWord (a : TangleEnd κ) : ∀ (s l r : List (TangleEnd κ)), a ∈ s →
    ∃ x ∈ (cupsWord (Coupon := NoCoupon κ) s).map (Slice.whisker · l r), a ∈ x.tgt
  | b :: s, l, r, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, by simp [Slice.tgt, Slice.whisker, Generator.tgt]⟩
    · obtain ⟨x, hx, ha⟩ := exists_mem_cupsWord a s (l ++ [b]) (b.flip :: r) h
      refine ⟨x, ?_, ha⟩
      simp only [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [cupsWord, List.map_cons, List.map_map, List.mem_cons, List.mem_map]
      exact Or.inr ⟨y, hy, by simp [Slice.whisker]⟩

/-- A colour of a closed-up braid word occurs on a line of the diagram. -/
theorem exists_mem_closeUp_cutClosure (c : Fin (n + 1) → κ) (w : BraidWord (n + 1))
    (h : topColours c w = c) (p : Fin (n + 1)) :
    ∃ x ∈ (closeUp (cutClosure (Coupon := NoCoupon κ) c w h)).slices,
      (c p, true) ∈ x.src ++ x.tgt := by
  obtain ⟨x, hx, ha⟩ := exists_mem_cupsWord (c p, true) (upEnds c) [] []
    (by rw [upEnds_eq_ofFn, List.mem_ofFn]; exact ⟨p, rfl⟩)
  exact ⟨x, slices_closeUp_cutClosure c w h ▸ List.mem_append_left _ hx,
    List.mem_append_right _ ha⟩

/-- The labels at the crossings of a word read from the other side and closed up on its right. -/
theorem crossingLabels_closeUp_cutClosure (c : Fin (n + 1) → κ) (w : BraidWord (n + 1))
    (h : topColours c (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) = c)
    (k : Fin w.length) :
    (closeUp (cutClosure (Coupon := NoCoupon κ) c
      (w.map (Prod.map Fin.rev _root_.id)) h)).crossingLabels[(k : ℕ)]? =
      some (c (topOf w k (w.slotPos (k, w.closureDiagram.inSlot k true))).rev,
        c (topOf w k (w.slotPos (k, w.closureDiagram.inSlot k false))).rev) := by
  rw [SlicedTangle.crossingLabels, slices_closeUp_cutClosure, List.filterMap_append,
    List.filterMap_append, crossingLabels_cupsWord, crossingLabels_capsWord, List.nil_append,
    List.append_nil, List.filterMap_map]
  exact crossingLabels_wordSlices w c k

end Canon.BraidWord

namespace Canon.BraidGroup

open BraidWord SlicedTangle

/-- The colours come back on top of a word of a labelled closure, read from the other side. -/
theorem IsLabelledClosure.topColours_rev {n : ℕ} {w : BraidWord (n + 1)}
    {F : SpatialFramedLink} {f : Fin (n + 1) → Fin F.numComponents}
    (h : IsLabelledClosure (ofWord w) F f) :
    topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      f ∘ Fin.rev :=
  funext fun q => by
    rw [← Fin.rev_rev q, topColours_map_rev]
    simp only [Function.comp_apply, Fin.rev_rev]
    exact (h.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left

/-- The word that is drawn, read from the other side and closed up on its right, is a numbered
diagram of the framed link. -/
theorem isNumberedDiagram_closeUp_of_drawn {n : ℕ} {w : BraidWord (n + 1)}
    {F : SpatialFramedLink} {f : Fin (n + 1) → Fin F.numComponents} {L : Link} (hg : L.IsGeneric)
    {strand : Fin w.closureDiagram.numCrossings × Bool → Fin L.numComponents × ℝ}
    {e : Fin L.numComponents ≃ Fin F.numComponents}
    (hs : w.closureDiagram.IsProjectionVia L strand) (hf : w.LabelsPositions L strand (e.symm ∘ f))
    (he : (L.blackboard hg.immersed).IsIsotopicVia F e)
    (hc : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      f ∘ Fin.rev) :
    (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) (f ∘ Fin.rev)
      (w.map (Prod.map Fin.rev _root_.id)) hc)).IsNumberedDiagram := by
  have hsurj := IsLabelledClosure.surjective (β := ofWord w) ⟨w, rfl, L, hg, strand, e, hs, hf, he⟩
  have hlab : ∀ c b, e (strand (c, b)).1 =
      f (topOf w c (w.slotPos (c, w.closureDiagram.inSlot c b))) := fun c b => by
    refine e.eq_symm_apply.1 ?_
    exact ((component_inSlot c b).symm.trans
      (hf.component_eq_slotTop hs (c, w.closureDiagram.inSlot c b))).trans
        (congrArg (fun p => e.symm (f p)) (slotTop_inSlot c b))
  have key := crossingLabels_closeUp_cutClosure (f ∘ Fin.rev) w hc
  unfold IsNumberedDiagram
  rw [linkDiagram_closeUp_cutClosure]
  refine ⟨L, hg, strand, e, hs, he, fun c => ?_, fun i => ?_⟩
  · rw [hlab, hlab]
    simpa only [Function.comp_apply, Fin.rev_rev] using key c
  · obtain ⟨p, rfl⟩ := hsurj i
    obtain ⟨x, hx, ha⟩ := exists_mem_closeUp_cutClosure (f ∘ Fin.rev) _ _ p.rev
    exact ⟨x, hx, _, ha, by simp⟩

/-- **A numbered diagram of a labelled closed braid.** -/
theorem IsLabelledClosure.exists_isNumberedDiagram {n : ℕ} {β : BraidGroup (n + 1)}
    {F : SpatialFramedLink} {f : Fin (n + 1) → Fin F.numComponents}
    (h : IsLabelledClosure β F f) :
    ∃ (w : BraidWord (n + 1)) (_ : ofWord w = β)
      (hc : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
        f ∘ Fin.rev),
      (closeUp (cutClosure (Coupon := NoCoupon (Fin F.numComponents)) (f ∘ Fin.rev)
        (w.map (Prod.map Fin.rev _root_.id)) hc)).IsNumberedDiagram := by
  obtain ⟨w, rfl, L, hg, strand, e, hs, hf, he⟩ := h
  exact ⟨w, rfl, IsLabelledClosure.topColours_rev ⟨w, rfl, L, hg, strand, e, hs, hf, he⟩,
    isNumberedDiagram_closeUp_of_drawn hg hs hf he _⟩

end Canon.BraidGroup
