import Canon.Lemmas.WFoam.Numbering.SplitMove

/-!
# The relations of foams and of skeleta as relations of moves

The relations of orientable w-tangled foams, those of w-tangled foams, and either of them with
the forgetting of the crossings, which presents the skeleta, are symmetric under renumberings
and kept beside blank diagrams (`WFoamB.IsMoves`), and they stay congruent when a cap is split
(`WFoamB.SplitSteps`).
-/

namespace WFoamB

open Diagram

/-- The forgetting of the crossings commutes with a renumbering. -/
theorem Forget.renumber {d d' : Diagram Bool} {g h : ℕ → ℕ} (hg : ∀ k, g (g k) = k)
    (hlt : ∀ k < d.vertices.length, g k < d.vertices.length) (hh : ∀ k, h (h k) = k)
    (hlt' : ∀ k < d.caps, h k < d.caps) (hr : Forget d d') :
    Forget (d.renumber g h) (d'.renumber g h) := by
  obtain ⟨hd, rfl⟩ := hr
  refine ⟨hd.renumber hg hlt hh hlt', eq_of_parts rfl rfl rfl ?_ rfl rfl⟩
  change List.map _ (List.map _ d.strands) = List.map _ (List.map _ d.strands)
  rw [List.map_map, List.map_map]
  rfl

/-- The relations of orientable w-tangled foams are relations of moves. -/
theorem isMoves_oRel : IsMoves ORel where
  ofORel _ _ h := h
  valid _ _ h := ⟨h.1, h.2.1, WRel.parityEq (Or.inl h)⟩
  renumber _ _ _ _ hg hlt hh hlt' h := h.renumber hg hlt hh hlt'
  blank _ hf _ _ h := h.juxt_blank hf

/-- The relations of w-tangled foams are relations of moves. -/
theorem isMoves_wRel : IsMoves WRel where
  ofORel _ _ h := Or.inl h
  valid _ _ h := by
    rcases id h with h' | h'
    · exact ⟨h'.1, h'.2.1, h.parityEq⟩
    · exact ⟨h'.1, h'.2.1, h.parityEq⟩
  renumber _ _ _ _ hg hlt hh hlt' h := h.renumber hg hlt hh hlt'
  blank _ hf _ _ h := h.juxt_blank hf

/-- A relation of moves with the forgetting of the crossings is a relation of moves. -/
theorem IsMoves.forget {M : Diagram Bool → Diagram Bool → Prop} (hM : IsMoves M) :
    IsMoves fun a b => M a b ∨ Forget a b where
  ofORel a b h := Or.inl (hM.ofORel a b h)
  valid a b := by
    rintro (h | h)
    · exact hM.valid a b h
    · exact ⟨h.1, h.2 ▸ kept_empty a ▸ h.1.kept ∅, h.parityEq⟩
  renumber a b g h hg hlt hh hlt' := by
    rintro (hab | hab)
    · exact Or.inl (hM.renumber a b g h hg hlt hh hlt' hab)
    · exact Or.inr (hab.renumber hg hlt hh hlt')
  blank f hf a b := by
    rintro (h | h)
    · exact Or.inl (hM.blank f hf a b h)
    · exact Or.inr (h.juxt_blank hf)

section Steps

variable {M : Diagram Bool → Diagram Bool → Prop} {o : Bool} {a b : Diagram Bool} {c : ℕ}

/-- A mark next to a vertex of a diagram beside the piece of a split is next to a vertex of the
diagram: the piece is bare. -/
theorem lt_of_nextTo_splitPiece (ha : a.Valid) {x : Mark} {v : ℕ} {l : Leg} {t : Bool}
    (h : NextTo x (End.leg v l) (juxt a (splitPiece [] t))) : v < a.vertices.length := by
  obtain ⟨s, hs, h⟩ := (nextTo_juxt_blank (isBlank_splitPiece t) _ _ a).1 h
  rcases h with ⟨e, -⟩ | ⟨e, -⟩
  · exact lt_of_leg_mem_skeletonEnds (e ▸ (ha.ends_mem hs).1)
  · exact lt_of_leg_mem_skeletonEnds (e ▸ (ha.ends_mem hs).2)

/-- A mark next to a cap of a diagram beside the piece of a split is next to a cap of the
diagram. -/
theorem lt_of_nextTo_splitPiece_cap (ha : a.Valid) {x : Mark} {k : ℕ} {t : Bool}
    (h : NextTo x (End.cap k) (juxt a (splitPiece [] t))) : k < a.caps := by
  obtain ⟨s, hs, h⟩ := (nextTo_juxt_blank (isBlank_splitPiece t) _ _ a).1 h
  rcases h with ⟨e, -⟩ | ⟨e, -⟩
  · exact cap_mem_skeletonEnds.1 (e ▸ (ha.ends_mem hs).1)
  · exact cap_mem_skeletonEnds.1 (e ▸ (ha.ends_mem hs).2)

/-- The fourth move at a vertex commutes with the exchange of a cap and the stem of another
vertex. -/
theorem moveR4_capStemSwap {X : Diagram Bool} (up : Bool) {N v : ℕ} (hv : v ≠ N) (c c₀ : ℕ) :
    moveR4 up v c₀ (X.mapEnds (capStemSwap N c)) =
      (moveR4 up v c₀ X).mapEnds (capStemSwap N c) := by
  have hl : ∀ l, capStemSwap N c (End.leg v l) = End.leg v l := fun l =>
    capStemSwap_leg N c fun h => hv h.1
  have hA : ∀ l, ((X.mapEnds (capStemSwap N c)).strandFrom (End.leg v l)).isSome =
      (X.strandFrom (End.leg v l)).isSome := fun l => by
    conv_lhs => rw [← hl l, strandFrom_mapEnds (Equiv.injective _), Option.isSome_map]
  have hI : ∀ (l : Leg) (x : Mark) (y : Diagram Bool),
      insertAt (End.leg v l) x (y.mapEnds (capStemSwap N c)) =
        (insertAt (End.leg v l) x y).mapEnds (capStemSwap N c) := fun l x y => by
    conv_lhs => rw [← hl l, insertAt_mapEnds (Equiv.injective _)]
  have hV : (X.mapEnds (capStemSwap N c)).vertices = X.vertices := rfl
  have hS : sgn (X.mapEnds (capStemSwap N c)) c₀ = sgn X c₀ := rfl
  unfold moveR4
  simp only [hA, hV, hS, chords_mapEnds, bindMarks_mapEnds, hI]
  rfl

/-- Every relation of orientable w-tangled foams stays congruent when a cap is split. -/
theorem cong_capSplit_oRel (hM : ∀ a b, ORel a b → M a b) (h : ORel a b) (hc : c < a.caps)
    (t : Bool) : EdgeCong M o (a.capSplit t c) (b.capSplit t c) := by
  obtain ⟨hv, hk⟩ := h.counts_eq.2
  obtain ⟨ha, hb, -⟩ := id h
  have va := ha.capSplit t hc
  have vb := hb.capSplit t (hk.symm ▸ hc)
  obtain ⟨hA, -, hm⟩ := h.juxt_blank (isBlank_splitPiece t)
  obtain ⟨A, eA⟩ : ∃ A, A = juxt a (splitPiece [] t) := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = juxt b (splitPiece [] t) := ⟨_, rfl⟩
  rw [← eA] at hA
  rw [← eA, ← eB] at hm
  have sa : a.capSplit t c = A.mapEnds (capStemSwap a.vertices.length c) := by rw [eA]; rfl
  have sb : b.capSplit t c = B.mapEnds (capStemSwap a.vertices.length c) := by
    rw [eB, ← hv]; rfl
  rw [sa] at va ⊢
  rw [sb] at vb ⊢
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm
  · exact Cong.of _ _ (hM _ _ ⟨va, vb, Or.inl (hm.mapEnds _)⟩)
  · exact Cong.of _ _ (hM _ _ ⟨va, vb, Or.inr (Or.inl (hm.mapEnds _))⟩)
  · exact Cong.of _ _ (hM _ _ ⟨va, vb, Or.inr (Or.inr (Or.inl (hm.mapEnds _)))⟩)
  · exact Cong.of _ _ (hM _ _ ⟨va, vb, Or.inr (Or.inr (Or.inr (Or.inl (hm.mapEnds _))))⟩)
  · exact Cong.of _ _ (hM _ _ ⟨va, vb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hm.mapEnds _)))))⟩)
  · obtain ⟨up, v, hvA, c₀, hc₀, hn, e⟩ := hm
    have hlt : v < a.vertices.length := lt_of_nextTo_splitPiece ha (eA ▸ hn)
    refine Cong.of _ _ (hM _ _ ⟨va, vb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨up, v, hvA, c₀, hc₀, ?_, ?_⟩)))))⟩)
    · have hl : capStemSwap a.vertices.length c (End.leg v 0) = End.leg v 0 :=
        capStemSwap_leg _ _ fun h => Nat.ne_of_lt hlt h.1
      exact hl ▸ (nextTo_mapEnds (Equiv.injective _) _ _ A).2 hn
    · rw [e]
      exact (moveR4_capStemSwap up (Nat.ne_of_lt hlt) c c₀).symm
  · exact Cong.of _ _ (hM _ _ ⟨va, vb,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hm.mapEnds _)))))))⟩)
  · obtain ⟨c₀, hc₀, k, hkA, hn, e⟩ := hm
    have hka : k < a.caps := lt_of_nextTo_splitPiece_cap ha (eA ▸ hn)
    have eR : B.mapEnds (capStemSwap a.vertices.length c) =
        removeChords [c₀] (A.mapEnds (capStemSwap a.vertices.length c)) := by
      rw [e, removeChords_mapEnds]
    by_cases hkc : k = c
    · subst hkc
      rw [eR]
      have hn' := (nextTo_mapEnds (capStemSwap a.vertices.length k).injective _ _ A).2 hn
      rw [capStemSwap_left] at hn'
      have hS : (a.capSplit t k).strands = _ := strands_capSplitWith (u := []) (fun _ => rfl) t hc
      rw [sa] at hS
      refine cong_removeChords_split hM va ?_ (by rw [eA]; exact Nat.lt_add_right _ hc) (C := a.caps) ?_
        (hS ▸ List.mem_append_right _ (List.mem_cons_self ..))
        (hS ▸ List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (List.mem_range.1 hc₀) hn'
      · rw [eA]
        change a.vertices.length < (a.vertices ++ [t]).length
        simp
      · rw [eA]
        change a.caps < a.caps + 1
        omega
    · refine Cong.of _ _ (hM _ _ ⟨va, vb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c₀, hc₀, k, hkA, ?_, eR⟩))))))⟩)
      exact capStemSwap_cap a.vertices.length c hkc ▸
        (nextTo_mapEnds (Equiv.injective _) _ _ A).2 hn

/-- Every relation of w-tangled foams stays congruent when a cap is split, for one change of
the type of the new vertex. -/
theorem cong_capSplit_wRel (hM : ∀ a b, WRel a b → M a b) (h : WRel a b) (hc : c < a.caps) :
    ∃ δ : Bool, ∀ t, EdgeCong M o (a.capSplit t c) (b.capSplit (t != δ) c) := by
  rcases id h with hO | ⟨ha, hb, hm⟩
  · exact ⟨false, fun t => (Bool.bne_false t).symm ▸
      cong_capSplit_oRel (fun x y hxy => hM x y (Or.inl hxy)) hO hc t⟩
  by_cases hcw : NextTo Mark.wen (End.cap c) a ∧ b = dropAt (End.cap c) a
  · obtain ⟨hn, rfl⟩ := hcw
    exact ⟨true, fun t => Bool.bne_true t ▸ cong_dropAt_split hM ha hb hc hn t⟩
  refine ⟨false, fun t => ?_⟩
  rw [Bool.bne_false]
  have hk : b.caps = a.caps := h.counts_eq.2.2
  have hv : b.vertices.length = a.vertices.length := h.counts_eq.2.1
  have va := ha.capSplit t hc
  have vb := hb.capSplit t (hk.symm ▸ hc)
  obtain ⟨A, eA⟩ : ∃ A, A = juxt a (splitPiece [] t) := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = juxt b (splitPiece [] t) := ⟨_, rfl⟩
  have sa : a.capSplit t c = A.mapEnds (capStemSwap a.vertices.length c) := by rw [eA]; rfl
  have sb : b.capSplit t c = B.mapEnds (capStemSwap a.vertices.length c) := by
    rw [eB, ← hv]; rfl
  have hf : (splitPiece [] t : Diagram Bool).IsBlank := isBlank_splitPiece t
  rw [sa] at va ⊢
  rw [sb] at vb ⊢
  rcases hm with hm | hm | hm | hm
  · obtain ⟨c₀, hc₀, rfl | ⟨hbe, rfl⟩⟩ := hm
    · refine Cong.of _ _ (hM _ _ (Or.inr ⟨va, vb, Or.inl (MoveFR.mapEnds _ ?_)⟩))
      rw [eA, eB]
      exact ⟨c₀, by rwa [crossings, chords_juxt_blank hf], Or.inl (juxt_mapWords_blank hf rfl a)⟩
    · refine Cong.of _ _ (hM _ _ (Or.inr ⟨va, vb, Or.inl (MoveFR.mapEnds _ ?_)⟩))
      rw [eA, eB]
      refine ⟨c₀, by rwa [crossings, chords_juxt_blank hf],
        Or.inr ⟨(before_juxt_blank hf _ _ a).2 hbe, ?_⟩⟩
      rw [juxt_modifyChord_blank hf, juxt_mapWords_blank hf rfl]
  · obtain rfl := hm
    refine Cong.of _ _ (hM _ _ (Or.inr ⟨va, vb, Or.inr (Or.inl (MoveW2.mapEnds _ ?_))⟩))
    rw [eA, eB]
    exact juxt_mapWords_blank hf rfl a
  · obtain ⟨k, hka, hn, rfl⟩ := hm
    have hka := List.mem_range.1 hka
    have hkc : k ≠ c := fun e => hcw ⟨e ▸ hn, e ▸ rfl⟩
    refine Cong.of _ _ (hM _ _ (Or.inr ⟨va, vb, Or.inr (Or.inr (Or.inl
      ⟨k, List.mem_range.2 ?_, ?_, ?_⟩))⟩))
    · rw [eA]
      exact Nat.lt_add_right _ hka
    · refine capStemSwap_cap a.vertices.length c hkc ▸
        (nextTo_mapEnds (Equiv.injective _) _ _ A).2 ?_
      rw [eA]
      exact (nextTo_juxt_blank hf _ _ a).2 hn
    · conv_rhs => rw [← capStemSwap_cap a.vertices.length c hkc,
        dropAt_mapEnds (Equiv.injective _), eA,
        ← juxt_dropAt_blank hf (cap_mem_skeletonEnds.2 hka)]
      rw [eB]
  · obtain ⟨v, hva, h0, h1, h2, rfl⟩ := hm
    have hva := List.mem_range.1 hva
    have hl : ∀ l, capStemSwap a.vertices.length c (End.leg v l) = End.leg v l := fun l =>
      capStemSwap_leg _ _ fun h => Nat.ne_of_lt hva h.1
    have hL : ∀ (l : Leg) (x : Diagram Bool), x.vertices = a.vertices →
        End.leg v l ∈ x.skeletonEnds := fun l x hx => leg_mem_skeletonEnds (hx.symm ▸ hva) l
    have e0 := juxt_dropAt_blank hf (hL 0 a rfl)
    have e1 := juxt_dropAt_blank hf (hL 1 (dropAt (End.leg v 0) a) rfl)
    have e2 := juxt_dropAt_blank hf (hL 2 (dropAt (End.leg v 1) (dropAt (End.leg v 0) a)) rfl)
    have d : ∀ (l : Leg) (X : Diagram Bool),
        dropAt (End.leg v l) (X.mapEnds (capStemSwap a.vertices.length c)) =
          (dropAt (End.leg v l) X).mapEnds (capStemSwap a.vertices.length c) := fun l X => by
      conv_lhs => rw [← hl l, dropAt_mapEnds (Equiv.injective _)]
    have n : ∀ (l : Leg) (X : Diagram Bool), NextTo Mark.wen (End.leg v l) X →
        NextTo Mark.wen (End.leg v l) (juxt X (splitPiece [] t)) →
        NextTo Mark.wen (End.leg v l)
          ((juxt X (splitPiece [] t)).mapEnds (capStemSwap a.vertices.length c)) :=
      fun l X _ hX => hl l ▸ (nextTo_mapEnds (Equiv.injective _) _ _ _).2 hX
    refine Cong.of _ _ (hM _ _ (Or.inr ⟨va, vb, Or.inr (Or.inr (Or.inr
      ⟨v, List.mem_range.2 ?_, ?_, ?_, ?_, ?_⟩))⟩))
    · rw [eA]
      change v < (a.vertices ++ [t]).length
      simp
      omega
    · rw [eA]
      exact n 0 a h0 ((nextTo_juxt_blank hf _ _ _).2 h0)
    · rw [eA, d, ← e0]
      exact n 1 _ h1 ((nextTo_juxt_blank hf _ _ _).2 h1)
    · rw [eA, d, d, ← e0, ← e1]
      exact n 2 _ h2 ((nextTo_juxt_blank hf _ _ _).2 h2)
    · rw [eA, d, d, d, ← e0, ← e1, ← e2, eB]
      refine congrArg (mapEnds _) (juxt_setVertices_blank hf _ (by simp [dropAt, setStrands,
        vertices_mk])) |>.trans ?_
      refine congrArg (fun V => ((juxt (dropAt (End.leg v 2) (dropAt (End.leg v 1)
        (dropAt (End.leg v 0) a))) (splitPiece [] t)).setVertices V).mapEnds
        (capStemSwap a.vertices.length c)) ?_ |>.trans rfl
      change a.vertices.modify v not ++ [t] = (a.vertices ++ [t]).modify v not
      rw [modify_append_of_lt not [t] a.vertices v hva]

/-- The forgetting of the crossings stays congruent when a cap is split. -/
theorem cong_capSplit_forget (hM : ∀ a b, Forget a b → M a b) (h : Forget a b) (hc : c < a.caps)
    (t : Bool) : EdgeCong M o (a.capSplit t c) (b.capSplit t c) := by
  refine Cong.of _ _ (hM _ _ ⟨h.1.capSplit t hc, ?_⟩)
  obtain ⟨-, e⟩ := h.juxt_blank (isBlank_splitPiece t)
  have hv : b.vertices = a.vertices := by rw [h.2]; rfl
  change (juxt b (splitPiece [] t)).mapEnds (capStemSwap b.vertices.length c) = _
  rw [e, hv]
  refine eq_of_parts rfl rfl rfl ?_ rfl rfl
  change List.map _ (List.map _ _) = List.map _ (List.map _ _)
  rw [List.map_map, List.map_map]
  rfl

end Steps

variable {o : Bool}

/-- The relations of orientable w-tangled foams stay congruent when a cap is split. -/
theorem splitSteps_oRel : SplitSteps ORel o := fun _ _ h _ hc =>
  ⟨false, fun t => (Bool.bne_false t).symm ▸ cong_capSplit_oRel (fun _ _ h => h) h hc t⟩

/-- The relations of w-tangled foams stay congruent when a cap is split. -/
theorem splitSteps_wRel : SplitSteps WRel o := fun _ _ h _ hc =>
  cong_capSplit_wRel (fun _ _ h => h) h hc

/-- The relations of orientable w-tangled foams with the forgetting of the crossings stay
congruent when a cap is split. -/
theorem splitSteps_oRel_forget : SplitSteps (fun a b => ORel a b ∨ Forget a b) o := by
  rintro a b (h | h) c hc
  · exact ⟨false, fun t => (Bool.bne_false t).symm ▸
      cong_capSplit_oRel (fun _ _ h => Or.inl h) h hc t⟩
  · exact ⟨false, fun t => (Bool.bne_false t).symm ▸
      cong_capSplit_forget (fun _ _ h => Or.inr h) h hc t⟩

/-- The relations of w-tangled foams with the forgetting of the crossings stay congruent when a
cap is split. -/
theorem splitSteps_wRel_forget : SplitSteps (fun a b => WRel a b ∨ Forget a b) o := by
  rintro a b (h | h) c hc
  · exact cong_capSplit_wRel (fun _ _ h => Or.inl h) h hc
  · exact ⟨false, fun t => (Bool.bne_false t).symm ▸
      cong_capSplit_forget (fun _ _ h => Or.inr h) h hc t⟩

end WFoamB
