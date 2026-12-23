import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColourCylinder

/-!
# What the cap of a pair of marks joins

The cap keeps the label of each circle and mark, and gives the pair that of the joined intervals.
It is coloured by colours that are constant along intervals, and is spanned.

## Main definitions

* `ClarkMorrisonWalker.MarkPair.removedCell`: the circle or mark after the removal that carries
  the label of one before.

## Main results

* `ClarkMorrisonWalker.MarkPair.isLabelledBy_capPair_iff`,
  `ClarkMorrisonWalker.MarkPair.isColouredBy_capPair`, `ClarkMorrisonWalker.MarkPair.spans_capPair`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.MarkPair

open BarNatan Sum DisorientedSurface

variable {S : DisorientedSmoothing} (p : MarkPair S)

/-- The mark at the far end of the outer interval of the pair is not of it unless they close up. -/
theorem outer_ne (h : ¬p.IsLoop) (w : Bool) :
    (S.interval (p.mark true, !p.side)).1 ≠ p.mark w := fun e =>
  h (isLoop_of_interval_outer e).1

/-- The circle or mark after the removal that carries the label of one before: itself, and for a
mark of the pair that of the joined intervals. -/
def removedCell : S.Circle ⊕ S.Mark → p.removed.Circle ⊕ p.Rest :=
  Sum.elim (fun c => inl (inl c)) fun x =>
    if h : ∀ w, x ≠ p.mark w then inr ⟨x, h⟩
    else if hl : p.IsLoop then inl (inr ⟨(), hl⟩) else inr ⟨_, p.outer_ne hl⟩

theorem removedCell_rest (x : p.Rest) : p.removedCell (inr x.1) = inr x :=
  dif_pos x.2

theorem removedCell_mark (w : Bool) : p.removedCell (inr (p.mark w)) =
    if hl : p.IsLoop then inl (inr ⟨(), hl⟩) else inr ⟨_, p.outer_ne hl⟩ :=
  dif_neg fun h => h w rfl

theorem removedCell_surjective : Function.Surjective p.removedCell := by
  rintro ((c | u) | x)
  · exact ⟨inl c, rfl⟩
  · exact ⟨inr (p.mark true), by rw [removedCell_mark, dif_pos u.2]⟩
  · exact ⟨inr x.1, p.removedCell_rest x⟩

/-- Labels constant along the joined intervals are so along the intervals before. -/
theorem label_interval_of_removed {d : p.removed.Circle ⊕ p.Rest → Bool}
    (hd : ∀ y, d (inr (p.removed.interval y).1) = d (inr y.1)) (y : S.Mark × Bool) :
    d (p.removedCell (inr (S.interval y).1)) = d (p.removedCell (inr y.1)) := by
  have outer : ∀ {y : S.Mark × Bool} (hy : ∀ w, y.1 ≠ p.mark w) {w : Bool},
      (S.interval y).1 = p.mark w →
      d (p.removedCell (inr (S.interval y).1)) = d (p.removedCell (inr y.1)) := by
    intro y hy w h
    have e := interval_eq_outer hy h
    have hl : ¬p.IsLoop := fun hl => by
      have : y = S.interval (p.mark w, !p.side) := by rw [← e, S.interval_interval]
      rw [interval_outer_of_isLoop hl] at this
      exact hy _ (congrArg Prod.fst this)
    rw [h, removedCell_mark, dif_neg hl, p.removedCell_rest ⟨y.1, hy⟩]
    cases w
    · refine Eq.trans ?_ (hd (⟨y.1, hy⟩, y.2))
      refine congrArg (fun z => d (inr z)) (Subtype.ext ?_)
      show _ = (p.next y).1
      rw [next, if_neg (fun h' => by simpa using p.mark_injective (h.symm.trans h')), if_pos h]
    · refine congrArg (fun z => d (inr z)) (Subtype.ext ?_)
      show (S.interval (p.mark true, !p.side)).1 = y.1
      rw [← e, S.interval_interval]
  by_cases hy : ∀ w, y.1 ≠ p.mark w
  · by_cases h : ∀ w, (S.interval y).1 ≠ p.mark w
    · rw [p.removedCell_rest ⟨_, h⟩, p.removedCell_rest ⟨_, hy⟩]
      refine Eq.trans (congrArg (fun z => d (inr z)) (Subtype.ext ?_)) (hd (⟨y.1, hy⟩, y.2))
      show _ = (p.next y).1
      rw [next, if_neg (h true), if_neg (h false)]
    · obtain ⟨w, hw⟩ := not_forall_not.1 h
      exact outer hy hw
  · obtain ⟨w, hw⟩ := not_forall_not.1 hy
    by_cases h : ∀ v, (S.interval y).1 ≠ p.mark v
    · have := outer (y := S.interval y) h (w := w) (by rw [S.interval_interval]; exact hw)
      rw [S.interval_interval] at this
      exact this.symm
    · obtain ⟨v, hv⟩ := not_forall_not.1 h
      rw [hw, hv, removedCell_mark, removedCell_mark]

/-- The labels of the cap are those constant along intervals, passed on to the joined ones. -/
theorem isLabelledBy_capPair_iff {d : S.Circle ⊕ S.Mark → Bool}
    {b : p.removed.Circle ⊕ p.Rest → Bool} :
    p.capPair.IsLabelledBy d b ↔
      (∀ y : S.Mark × Bool, d (inr (S.interval y).1) = d (inr y.1)) ∧
        ∀ x, b (p.removedCell x) = d x := by
  constructor
  · rintro ⟨l, hl, hlS, hlT⟩
    have same : ∀ {u v}, p.capPiece u = p.capPiece v →
        atomLabel d b l u = atomLabel d b l v := fun h => by
      obtain ⟨R, hR, hu, hv⟩ := exists_mem_regions_ofPieces (card_ends_of_pairs p.cap_pairs).1
        (card_ends_of_pairs p.cap_pairs).2 p.capPiece_interval h
      exact hl R hR _ hu _ hv
    have hd : ∀ y : S.Mark × Bool, d (inr (S.interval y).1) = d (inr y.1) := fun y => by
      rw [← hlS, ← hlS]
      exact same (u := inr (inr (p.capSeamOf (inl (S.interval y).1), (S.interval y).2)))
        (v := inr (inr (p.capSeamOf (inl y.1), y.2)))
        ((p.capPiece_eq_iff _ _).2 (strip_interval y))
    have hrest : ∀ x : p.Rest, b (inr x) = d (inr x.1) := fun x => by
      rw [← hlS, ← hlT]
      exact congrArg l (p.capSeamOf_rest x).symm
    refine ⟨hd, fun x => ?_⟩
    rcases x with c | x
    · exact same (u := inr (inl (inl c))) (v := inl c) rfl
    by_cases hx : ∀ w, x ≠ p.mark w
    · rw [p.removedCell_rest ⟨x, hx⟩, hrest]
    obtain ⟨w, rfl⟩ := not_forall_not.1 hx
    have hmark : d (inr (p.mark w)) = d (inr (p.mark true)) := by
      cases w
      · have := hd (p.mark true, p.side)
        rwa [p.interval_mark] at this
      · rfl
    rw [removedCell_mark, hmark]
    split_ifs with hl'
    · rw [← hlS]
      show _ = l (p.capSeamOf (inl (p.mark true)))
      rw [p.capSeamOf_mark]
      refine same (u := inr (inl (inr ⟨(), hl'⟩))) (v := inr (inr (none, !p.side))) ?_
      exact congrArg inr (strip_of_mem (outer_mem_joined true)).symm
    · rw [hrest]
      exact hd (p.mark true, !p.side)
  · rintro ⟨hd, hb⟩
    refine ⟨fun z => d (inr (p.capEnd z)), fun R hR u hu v hv => ?_, fun m => ?_, fun m => ?_⟩
    · let F : S.Circle ⊕ Finset (S.Mark × Bool) → Bool := Sum.elim (fun c => d (inl c))
        fun q => decide (∃ x ∈ q, d (inr x.1) = true)
      have hmark : ∀ w, d (inr (p.mark w)) = d (inr (p.mark true)) := fun w => by
        cases w
        · have := hd (p.mark true, p.side)
          rwa [p.interval_mark] at this
        · rfl
      have hstrip : ∀ x, F (inr (p.strip x)) = d (inr x.1) := fun x => by
        have hx : x ∈ p.strip x := by
          unfold strip
          split_ifs with h
          exacts [h, Finset.mem_insert_self _ _]
        refine Bool.eq_iff_iff.2 ⟨fun hF => ?_, fun hF => decide_eq_true ⟨x, hx, hF⟩⟩
        obtain ⟨x', hmem, hF⟩ := of_decide_eq_true hF
        rw [← hF]
        unfold strip at hmem
        split_ifs at hmem with h
        · have key : ∀ z ∈ p.joined, d (inr z.1) = d (inr (p.mark true)) := fun z hz => by
            simp only [joined, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
            rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
            · exact hmark w
            · exact (hd _).trans (hmark w)
          rw [key x h, key x' hmem]
        · rcases Finset.mem_insert.1 hmem with rfl | hmem
          · rfl
          · rw [Finset.mem_singleton.1 hmem, hd]
      have key : ∀ u, atomLabel d b (fun z => d (inr (p.capEnd z))) u = F (p.capPiece u) := by
        rintro (c | (c | a) | z)
        · rfl
        · exact hb (inl c)
        · have h := hb (inr (p.mark true))
          rw [removedCell_mark, dif_pos a.2] at h
          refine h.trans ?_
          show _ = F (inr p.joined)
          rw [← strip_of_mem (outer_mem_joined (p := p) true), hstrip]
        · exact (hstrip (p.capEnd z.1, z.2)).symm
      exact (key u).trans (
        (congrArg F (piece_eq_of_mem_regions (piece := p.capPiece) hR hu hv)).trans
        (key v).symm)
    · show d (inr (p.capEnd (p.capSeamOf (inl m)))) = d (inr m)
      by_cases hm : ∀ w, m ≠ p.mark w
      · rw [show p.capSeamOf (inl m) = some ⟨m, hm⟩ from dif_pos hm]
        rfl
      · obtain ⟨w, rfl⟩ := not_forall_not.1 hm
        rw [p.capSeamOf_mark]
        cases w
        · have := hd (p.mark false, p.side)
          rwa [p.interval_mark] at this
        · rfl
    · exact ((congrArg b (p.removedCell_rest m)).symm.trans (hb (inr m.1))).symm

/-- The cap is coloured by colours constant along intervals, the pair having those of the joined
intervals. -/
theorem isColouredBy_capPair {c : S.Circle ⊕ S.Mark × Bool → Bool}
    (hint : ∀ y, c (inr (S.interval y)) = c (inr y))
    (hmark : ∀ m, c (inr (m, false)) = !c (inr (m, true))) :
    p.capPair.IsColouredBy c (Sum.elim (Sum.elim (fun k => c (inl k))
      fun _ => c (inr (p.mark true, !p.side))) fun y => c (inr (y.1.1, y.2))) := by
  set c' : p.removed.Circle ⊕ p.Rest × Bool → Bool := Sum.elim (Sum.elim (fun k => c (inl k))
    fun _ => c (inr (p.mark true, !p.side))) fun y => c (inr (y.1.1, y.2))
  let col : Option p.Rest → Bool := fun z => c (inr (p.capEnd z, true))
  have hcol : ∀ z s, atomColour c c' col (inr (inr (z, s))) = c (inr (p.capEnd z, s)) := by
    intro z s
    cases s
    · exact (hmark _).symm
    · rfl
  have hside : ∀ w s, c (inr (p.mark w, s)) = c (inr (p.mark true, s)) := fun w s => by
    cases w
    · have h₁ := hint (p.mark true, p.side)
      rw [p.interval_mark] at h₁
      rcases Bool.eq_or_eq_not s p.side with rfl | rfl
      · exact h₁
      · have hnot : ∀ m, c (inr (m, !p.side)) = !c (inr (m, p.side)) := fun m => by
          cases p.side <;> simp [hmark]
        rw [hnot, hnot]
        exact congrArg (fun x => !x) h₁
    · rfl
  refine ⟨col, fun R hR u hu v hv => ?_, fun m s => ?_, fun m s => ?_⟩
  · let F : S.Circle ⊕ Finset (S.Mark × Bool) → Bool := Sum.elim (fun k => c (inl k))
      fun q => decide (∃ x ∈ q, c (inr x) = true)
    have hstrip : ∀ x, F (inr (p.strip x)) = c (inr x) := fun x => by
      have hx : x ∈ p.strip x := by
        unfold strip
        split_ifs with h
        exacts [h, Finset.mem_insert_self _ _]
      refine Bool.eq_iff_iff.2 ⟨fun hF => ?_, fun hF => decide_eq_true ⟨x, hx, hF⟩⟩
      obtain ⟨x', hmem, hF⟩ := of_decide_eq_true hF
      rw [← hF]
      unfold strip at hmem
      split_ifs at hmem with h
      · have key : ∀ z ∈ p.joined, c (inr z) = c (inr (p.mark true, !p.side)) := fun z hz => by
          simp only [joined, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
          rcases hz with ⟨w, rfl⟩ | ⟨w, rfl⟩
          · exact hside w _
          · exact (hint _).trans (hside w _)
        rw [key x h, key x' hmem]
      · rcases Finset.mem_insert.1 hmem with rfl | hmem
        · rfl
        · rw [Finset.mem_singleton.1 hmem, hint]
    have key : ∀ u, atomColour c c' col u = F (p.capPiece u) := by
      rintro (k | (k | a) | ⟨z, s⟩)
      · rfl
      · rfl
      · refine (hstrip (p.mark true, !p.side)).symm.trans (congrArg (fun q => F (inr q)) ?_)
        exact strip_of_mem (outer_mem_joined true)
      · exact (hcol z s).trans (hstrip _).symm
    exact (key u).trans ((congrArg F (piece_eq_of_mem_regions (piece := p.capPiece) hR hu hv)).trans
      (key v).symm)
  · refine (hcol _ s).trans ?_
    show c (inr (p.capEnd (p.capSeamOf (inl m)), s)) = c (inr (m, s))
    by_cases hm : ∀ w, m ≠ p.mark w
    · rw [show p.capSeamOf (inl m) = some ⟨m, hm⟩ from dif_pos hm]
      rfl
    · obtain ⟨w, rfl⟩ := not_forall_not.1 hm
      rw [p.capSeamOf_mark]
      exact (hside w s).symm
  · exact hcol (some m) s

/-- The cap is spanned. -/
theorem spans_capPair : p.capPair.Spans := by
  refine ⟨nonempty_boundary_ofPieces _ _ _, fun l _ hl z => ?_⟩
  rw [← p.capSeamOf_capEnd z]
  exact hl (inl (p.capEnd z))

end Canon.ClarkMorrisonWalker.MarkPair

end
