import Canon.Lemmas.WFoam.SKTG.Sliced.Coupon

/-!
# The fourth move comes from an isotopy of sliced diagrams

## Main results

* `WFoamB.SKTG.Sliced.moved_of_slide`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*} {bot : ℕ → List (TangleEnd I)} {B C : List (SimpleTangle I ℕ × ℕ)}
  {P Q t : List (TangleEnd I)} {l : Leg} {y : Leg → TangleEnd I} {z : TangleEnd I} {o : Bool}
  {v i c₁ c₂ k m : ℕ} {D : Diagram Bool} {n : ℕ} {vs : List Bool} {c : List I} {σ σ' : ℕ → Bool}

/-- The pieces below, next to and above a coupon. -/
theorem rest_onLeg (hbot : ∀ v, (bot v).length = 3) (hv : bot v = [y 0, y 1, y 2])
    (hW : IsPath TangleEnd.flip bot (fun _ => []) []
      ((B ++ whisk P Q (onLeg l y z o v i k m) ++ C).map Prod.fst) t) (c₁ c₂ : ℕ) :
    ∃ f p p' Γ, p.2 = z.2 ∧ ∀ N ∈ [onLeg l y z o v i k m, offLeg l y z o v c₁ c₂ k m],
      (pieces [] (B ++ whisk P Q N ++ C) ++ finish 0 (row [] (B ++ whisk P Q N ++ C))).Perm
        (pieces (legsBefore l f ++ p :: f l :: (p', !p.2) :: legsAfter l f) N ++ Γ) := by
  have hE := wordEquivalent_offLeg l z o i c₁ c₂ k m hv
  obtain ⟨hB, hC⟩ := isPath_context hW (by simp [onLeg]) hE.1
  obtain ⟨-, hr⟩ := fits_of_isPath hbot (fun _ => rfl) hB (L := []) rfl
  rw [List.append_assoc, List.map_append] at hr
  obtain ⟨P', R, hB', hP, hR⟩ := List.map_eq_append_iff.1 hr
  rw [List.map_append] at hR
  obtain ⟨R, Q', rfl, hR, -⟩ := List.map_eq_append_iff.1 hR
  have hP' : P'.length = P.length := by simpa using congrArg List.length hP
  obtain ⟨f, p, p', hp, rfl⟩ := exists_feet hR
  refine ⟨f, p, p', pieces [] B ++ (pieces (P' ++ Q') C ++ finish 0 (row (P' ++ Q') C)), hp,
    fun N hN => ?_⟩
  have hN' : IsPath TangleEnd.flip bot (fun _ => [])
      (legsBefore l y ++ z :: y l :: z.flip :: legsAfter l y) (N.map Prod.fst) [] := by
    rcases List.mem_pair.1 hN with rfl | rfl
    exacts [hE.1, hE.2.1]
  obtain ⟨h₁, h₂⟩ := fits_of_isPath hbot (fun _ => rfl) hN' hR
  obtain ⟨h₃, h₄⟩ := h₁.row_whisk (q := Q) (Q := Q') hP'
  rw [List.map_eq_nil_iff.1 h₂, List.nil_append] at h₃
  simp only [pieces_append, row_append]
  rw [hB', h₃, h₄, List.append_assoc, List.append_assoc]
  exact List.perm_append_comm_assoc ..

theorem coloured_onLeg : (onLeg l y z o v i k m).flatMap coloured =
    [(pieceMark o i, z.1), (legMark o i, (y l).1)] := by
  cases o <;> simp [onLeg, coloured, Piece.cross, Piece.cap, Piece.node, pieceMark, legMark]

theorem mem_coloured_offLeg :
    (pieceMark o c₁, z.1) ∈ (offLeg l y z o v c₁ c₂ k m).flatMap coloured := by
  fin_cases l <;> simp [offLeg, coloured, Piece.cross, TangleEnd.flip]

/-- The sign of the crossing with a leg changes when the strand turns around the coupon, unless that
leg and the leg `l` run in opposite directions. -/
theorem signs_offLeg {u : ℕ × Bool} (hu : u ∈ signs (offLeg l y z o v c₁ c₂ k m)) :
    u ∈ [(c₁, ((y l).2 == (y (l + 1)).2) != (o == (z.2 == (y l).2))),
      (c₂, ((y l).2 == (y (l + 2)).2) != (o == (z.2 == (y l).2)))] := by
  have key : ∀ o a b c : Bool, (o == ((!a) == c)) = ((b == c) != (o == (a == b))) := by decide
  have key' : ∀ o a b c : Bool, ((!o) == (c == a)) = ((b == c) != (o == (a == b))) := by decide
  fin_cases l <;> simp [signs, offLeg, Piece.cross, Piece.cap, Piece.node, TangleEnd.flip] at hu ⊢
  · exact hu.imp (·.trans (by rw [key _ _ (y 0).2])) (·.trans (by rw [key _ _ (y 0).2]))
  · exact hu.symm.imp (·.trans (by rw [key _ _ (y 1).2])) (·.trans (by rw [key' _ _ (y 1).2]))
  · exact hu.symm.imp (·.trans (by rw [key' _ _ (y 2).2])) (·.trans (by rw [key' _ _ (y 2).2]))

/-- The Gauss diagram changes by the fourth move when a strand that crosses a leg of a coupon
crosses the two others instead. -/
theorem Marked.slid_offLeg (h : Marked n vs c [] σ (B ++ whisk P Q (onLeg l y z o v i k m) ++ C) D)
    (hbot : ∀ v, (bot v).length = 3) (hv : bot v = [y 0, y 1, y 2])
    (hW : IsPath TangleEnd.flip bot (fun _ => []) []
      ((B ++ whisk P Q (onLeg l y z o v i k m) ++ C).map Prod.fst) t) (hD : D.HasSkeleton)
    (h₁ : c₁ ∉ (B ++ whisk P Q (onLeg l y z o v i k m) ++ C).map Prod.snd)
    (h₂ : c₂ ∉ (B ++ whisk P Q (onLeg l y z o v i k m) ++ C).map Prod.snd) (h₁₂ : c₁ ≠ c₂)
    (hσ : ∀ a ∈ signs (B ++ whisk P Q (offLeg l y z o v c₁ c₂ k m) ++ C), σ' a.1 = a.2) :
    Marked n vs c [] σ' (B ++ whisk P Q (offLeg l y z o v c₁ c₂ k m) ++ C)
      (slid o v l i c₁ c₂ (!z.2) D) := by
  obtain ⟨f, p, p', Γ, hp, hN⟩ := rest_onLeg hbot hv hW c₁ c₂
  have hF := fits_of_isPath hbot (fun _ => rfl) hW (L := []) rfl
  have hn := (h.links.flatMap_right _).nodup_iff.2
    (nodup_places hF.1 h.nodup (h.nodes_perm hF.1 hD))
  have hL := h.links.trans ((hN _ List.mem_cons_self).trans ((pieces_onLeg ..).append_right Γ))
  refine ⟨h.ends, h.vertices, h.caps, ?_, ?_, ?_, hσ⟩
  · rw [← hp]
    exact (links_slid hn hL).trans (((pieces_offLeg ..).append_right Γ).symm.trans
      (hN _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm)
  · obtain ⟨h₃, h₄⟩ := (List.forall₂_and_left _ _).1 (h.forall_mem hbot (fun _ => rfl) hW)
    have h₅ : ∀ w ∈ D.loops, ∃ x ∈ w, x ≠ legMark o i := fun w hw => by
      by_contra! h₅
      have h₆ := (List.nodup_flatten.1 (nodup_marks_of_places hn)).1 w (List.mem_append_right _ hw)
      rcases w with - | ⟨x, - | ⟨x', w⟩⟩
      · exact h₃ _ hw rfl
      · refine singleton_notMem hn (List.perm_cons_erase (hL.symm.subset (a := piece
          (.inr (.leg v l), !(f l).2) (.inl (legMark o i, !!(f l).2))) (by simp [piece_not])))
          (by simp) (h₅ x List.mem_cons_self ▸ hw)
      · exact (List.nodup_cons.1 h₆).1
          ((h₅ x (by simp)).trans (h₅ x' (by simp)).symm ▸ List.mem_cons_self)
    refine List.forall₂_map_left_iff.2 (((List.forall₂_and_left _ _).2 ⟨h₅, h₄⟩).imp ?_)
    rintro w j ⟨⟨x, hx, hx'⟩, hw⟩
    by_cases hx₀ : x = pieceMark o i
    · refine ⟨pieceMark o c₁, List.mem_flatMap.2 ⟨x, hx, ?_⟩, ?_⟩
      · rw [slidMark, if_neg hx', if_pos hx₀, pair]
        split_ifs <;> simp
      · have h₆ := List.inj_on_of_nodup_map (nodup_coloured h.nodup) (hw x hx) (y := (x, z.1)) (by
          simp [coloured_whisk, coloured_onLeg, hx₀]) rfl
        cases h₆
        rw [List.flatMap_append, List.flatMap_append, coloured_whisk]
        exact List.mem_append_left _ (List.mem_append_right _ mem_coloured_offLeg)
    · refine ⟨x, List.mem_flatMap.2 ⟨x, hx, ?_⟩, ?_⟩
      · rw [slidMark, if_neg hx', if_neg hx₀, List.mem_singleton]
      · have h₆ := hw x hx
        simp only [List.flatMap_append, coloured_whisk, coloured_onLeg, List.mem_append,
          List.mem_cons, Prod.mk.injEq, hx', hx₀, false_and, List.not_mem_nil, or_false] at h₆ ⊢
        exact h₆.imp_left .inl
  · have h₃ : ∀ {M : List (SimpleTangle I ℕ × ℕ)}, ((B ++ whisk P Q M ++ C).map Prod.snd).Perm
        (M.map Prod.snd ++ (B ++ C).map Prod.snd) := fun {M} => by
      simp only [List.map_append, map_snd_whisk, List.append_assoc]
      exact List.perm_append_comm_assoc ..
    rw [h₃.mem_iff] at h₁ h₂
    refine h₃.nodup_iff.2 ?_
    have h₄ := h₃.nodup_iff.1 h.nodup
    generalize (B ++ C).map Prod.snd = R at h₁ h₂ h₄ ⊢
    simp only [onLeg, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, not_or, List.nodup_cons] at h₁ h₂ h₄
    fin_cases l <;> simp [offLeg, h₁, h₂, h₄, h₁₂, h₁₂.symm, Ne.symm h₄.2.1.1]

variable {e : Port → TangleEnd I} {d d' : Diagram Bool}

/-- An edge that starts at an end runs downwards there. -/
theorem Labels.isSome_strandFrom (he : Labels e d) (hp : IsPlain d) {ε : End}
    (hε : .inr ε ∈ ports d) : (d.strandFrom ε).isSome = !(e (.inr ε)).2 := by
  have key : (∃ s ∈ d.strands, s.1 = ε) → (e (.inr ε)).2 = false := by
    rintro ⟨s, hs, rfl⟩
    obtain ⟨q, hq⟩ := exists_mem_wordLinks (.inr s.1) (.inr s.2.2) s.2.1
    obtain ⟨h₁, h₂⟩ := he.link _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, hq⟩))
    rw [h₂, TangleEnd.flip, h₁]
    rfl
  have h₀ : (d.strandFrom ε).isSome ↔ ∃ s ∈ d.strands, s.1 = ε :=
    List.find?_isSome.trans (by simp only [decide_eq_true_eq])
  obtain ⟨l, hl, h₁ | h₁⟩ := exists_mem_links hp.valid hp.wen hε
  · have h₂ : ∃ s ∈ d.strands, s.1 = ε := by
      rcases exists_of_mem_links hl with ⟨s, hs, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
        cases h₁.trans h
      exact ⟨s, hs, rfl⟩
    rw [key h₂, h₀.2 h₂]
    rfl
  · have h₂ := (he.link l hl).1
    rw [← h₁] at h₂
    rw [h₂]
    exact Bool.eq_false_iff.2 fun h => Bool.noConfusion (h₂.symm.trans (key (h₀.1 h)))

/-- **The fourth move** comes from an isotopy of sliced diagrams. -/
theorem moved_of_slide (h : IsDiagram d) (he : Labels e d)
    (hbot : ∀ v, bot v = (aroundVertex v).map e)
    (hc : List.Forall₂ (fun w i => ∀ x ∈ w, (e (.inl (x, true))).1 = i) d.loops c)
    (hm : Slide d d') : Moved bot ((tangleEnds d).map e) c d d' := by
  have hp := h.isPlain
  have hd' := h.slide hm
  obtain ⟨o, v, hv, l, i, hi, hn, rfl⟩ := hm
  have hi := List.mem_range.1 hi
  have hv := List.mem_range.1 hv
  rw [← legMark_def] at hn
  set y : Leg → TangleEnd I := fun k => e (.inr (.leg v k)) with hy
  obtain ⟨b, hb⟩ : ∃ b, piece (.inl (legMark o i, b), b) (.inr (.leg v l)) ∈ links d := by
    obtain ⟨s, hs, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hn
    · obtain ⟨w, hw⟩ := List.head?_eq_some_iff.1 h₂
      refine ⟨false, List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, ?_⟩)⟩
      rw [hw, h₁]
      exact List.mem_cons_self
    · obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.1 h₂
      refine ⟨true, List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, ?_⟩)⟩
      rw [hw, h₁, wordLinks_append]
      exact List.mem_append_right _ List.mem_cons_self
  have hl := (legMark_eq o i).symm
  have hX := fun b => he.inl hp hi o b
  have hY := fun b => he.inl hp hi (!o) b
  rw [hl] at hY
  have hyl : e (.inl (legMark o i, !b)) = y l ∧ (y l).2 = b := by
    obtain ⟨h₁, h₂⟩ := he.link _ hb
    have h₃ := hY false
    cases b
    · have h₄ : y l = (e (.inl (legMark o i, false))).flip := h₂
      rw [h₃] at h₄
      exact ⟨(hY true).trans h₄.symm, congrArg Prod.snd h₄⟩
    · have h₄ : e (.inl (legMark o i, true)) = (y l).flip := h₂
      rw [h₄] at h₃
      exact ⟨h₃.trans (Prod.ext rfl h₁.symm), h₁⟩
  obtain ⟨a, ha⟩ : ∃ a, sgn d i = (o == (a == b)) :=
    ⟨(sgn d i == o) == b, by cases sgn d i <;> cases o <;> cases b <;> rfl⟩
  generalize hx : (e (.inl (pieceMark o i, true))).1 = x at hX
  have hbv : bot v = [y 0, y 1, y 2] := hbot v
  have hdr := drawable_onLeg (e := e) (s := sgn d) (z := (x, a)) (o := o) (c := i) hbv
    (fun _ => rfl) (by rw [ha, hyl.2]) (by simp [hX]) (by rw [hyl.2, hyl.1])
    (by simp [hX, TangleEnd.flip])
  have r₁ : aroundCrossing (sgn d i) i ~r corners o a b i := ha ▸ isRotated_corners o a b i
  have r₂ : aroundVertex v ~r [.inr (.leg v l), .inr (.leg v (l + 1)), .inr (.leg v (l + 2))] := by
    fin_cases l
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hac : across d (.inl (pieceMark (!o) i, b)) = .inr (.leg v l) := by
    obtain ⟨h₁, h₂, -⟩ := across_of_mem_links hp.valid hp.wen hb
    rw [hl]
    cases b
    exacts [h₂, h₁]
  obtain ⟨W, D, hW, h₄, h₅, B, N, C', p, q, ⟨k, m, rfl⟩, rfl⟩ := exists_contains h he hbot hc
    (cs := [i]) (ws := [v]) (by simp) (by simp) (by simp [hi]) (by simp [hv])
    (.cons r₁ (.cons r₂ .nil))
    (by
      rw [hyl.2, corners, hl]
      refine List.perm_iff_count.2 fun y => ?_
      have h₁ : (places ([] : List (Port × Port))).count y = 0 := rfl
      fin_cases l <;>
        simp [legsBefore, legsAfter, count_places_piece, List.count_cons, h₁] <;> omega)
    (List.cons_subset.2 ⟨by rw [hyl.2]; exact hb, List.nil_subset _⟩)
    (fun C h => (Drawn.contract (p := [_, _, _]) (q := []) h hac).rotate (by
      rw [hyl.2, hl]
      fin_cases l
      exacts [⟨0, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩])) hdr (by
      rintro N ⟨k, m, rfl⟩ j hj z hz
      rw [coloured_onLeg]
      obtain rfl := List.mem_singleton.1 hj
      rcases eq_pieceMark_or hz o with rfl | rfl
      · rw [hx]
        exact List.mem_cons_self
      · rw [hl, ← hyl.1, hY]
        exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hb' : ∀ v, (bot v).length = 3 := fun v => by simp [hbot, aroundVertex]
  have hD : D.HasSkeleton := by
    have h₆ := hp.valid.1
    rw [← h₅, without, strandEnds_reword] at h₆
    exact h₆
  obtain ⟨K, hK, hK'⟩ := exists_lt d.chords.length
    ((B ++ whisk p q (onLeg l y (x, a) o v i k m) ++ C').map Prod.snd)
  have hK' : ∀ j, K ≤ j → j ∉ (B ++ whisk p q (onLeg l y (x, a) o v i k m) ++ C').map Prod.snd :=
    fun j hj h => absurd (hK' j h) hj.not_gt
  have hE := wordEquivalent_offLeg l (x, a) o i K (K + 1) k m hbv
  obtain ⟨hB, hC⟩ := isPath_context hW (by simp [onLeg]) hE.1
  obtain ⟨hW₁, hW₂, hI⟩ := hE.context (B.map Prod.fst) (C'.map Prod.fst) p q rfl rfl hB hC
  have hs : ∀ {W : List (SimpleTangle I ℕ × ℕ)} {a : ℕ × Bool},
      a ∈ signs W → a.1 ∈ W.map Prod.snd := fun ha => by
      obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 ha
      obtain ⟨⟨p, v | x | x | x, q⟩, i⟩ := l <;> cases h
      exact List.mem_map_of_mem hl
  have hσ : ∀ u u' : Bool, ∃ σ : ℕ → Bool, (∀ j < K, σ j = sgn d j) ∧ σ K = u ∧ σ (K + 1) = u' :=
    fun u u' => ⟨fun j => if j < K then sgn d j else if j = K then u else u', fun j hj => if_pos hj,
      by simp, by simp⟩
  obtain ⟨σ, h₆, h₇, h₈⟩ := hσ (((y l).2 == (y (l + 1)).2) != sgn d i)
    (((y l).2 == (y (l + 2)).2) != sgn d i)
  have hσ : ∀ b ∈ signs (B ++ whisk p q (offLeg l y (x, a) o v K (K + 1) k m) ++ C'),
      σ b.1 = b.2 := by
    intro u hu
    simp only [signs_append, signs_whisk, List.mem_append] at hu
    have h₉ : u ∈ signs B ∨ u ∈ signs C' → σ u.1 = u.2 := fun hu => by
      have h₁₀ : u ∈ signs (B ++ whisk p q (onLeg l y (x, a) o v i k m) ++ C') := by
        simp only [signs_append, List.mem_append]
        tauto
      rw [h₆ _ (not_le.1 fun h => hK' _ h (hs h₁₀))]
      exact h₄.sign u h₁₀
    rcases hu with (hu | hu) | hu
    · exact h₉ (.inl hu)
    · rcases List.mem_pair.1 (signs_offLeg hu) with rfl | rfl
      · rw [h₇, ha, hyl.2]
      · rw [h₈, ha, hyl.2]
    · exact h₉ (.inr hu)
  have h₉ := h₄.slid_offLeg hb' hbv hW hD (hK' K le_rfl) (hK' (K + 1) K.le_succ)
    K.lt_succ_self.ne hσ
  have hN := numbers_self hp.valid
  have hN' : Numbers id σ d d := ⟨hN.valid, hN.relabel_eq, hN.injOn, fun c hc =>
    (h₆ c ((hN.lt hc).trans_le hK)).symm⟩
  have hi' : i < K := hi.trans_le hK
  have hb₁ : ∀ p q s : Bool, ((p == q) != s) = if (!p) != !q then s else !s := by decide
  obtain ⟨f, hf⟩ := hN'.slide (up := o) (v := v) (l := l) (c := i) (c₁ := K) (c₂ := K + 1) (q := !a)
    (away := fun k => !(y k).2) (by simp [names, hp.valid.mem_marks hi])
    (fun h => (hN.lt h).not_ge hK) (fun h => (hN.lt h).not_ge (hK.trans K.le_succ))
    K.lt_succ_self.ne (fun k => (he.isSome_strandFrom hp
      ((mem_ports_iff_exists hp.caps).2 (.inr (.inl ⟨v, hv, k, rfl⟩)))).symm)
    (by rw [h₆ i hi', h₇]; exact hb₁ _ _ _) (by rw [h₆ i hi', h₈]; exact hb₁ _ _ _)
    (by rw [h₆ i hi', ha, hyl.2]; cases o <;> cases a <;> cases b <;> rfl) hd'.1
  have ht : (tangleEnds d).length = d.ends := by simp [tangleEnds]
  refine ⟨⟨_, hW₁⟩, ⟨_, hW₂⟩, ⟨B ++ whisk p q (onLeg l y (x, a) o v i k m) ++ C', sgn d, D, id, ?_,
      by simpa [ht] using h₄, ?_⟩,
    ⟨B ++ whisk p q (offLeg l y (x, a) o v K (K + 1) k m) ++ C', σ,
      slid o v l i K (K + 1) (!a) D, f, ?_, ?_, ?_⟩, hI⟩
  · simp [map_fst_whisk]
  · rw [h₅]
    exact hN
  · simp [map_fst_whisk]
  · have h : Marked d.ends (SKTG.slide o v l i d).vertices c [] σ _ _ := h₉
    simpa [ht] using h
  · have hm : minima (B ++ whisk p q (offLeg l y (x, a) o v K (K + 1) k m) ++ C') =
        minima (B ++ whisk p q (onLeg l y (x, a) o v i k m) ++ C') := by
      rw [minima_append, minima_append, minima_append, minima_append, minima_whisk, minima_whisk]
      fin_cases l <;> rfl
    have h₁₀ : ∀ {W : List (SimpleTangle I ℕ × ℕ)} {j},
        j ∈ minima W → j ∈ W.map Prod.snd := fun hj => by
      obtain ⟨l, hl, h⟩ := List.mem_filterMap.1 hj
      obtain ⟨⟨p, v | x | x | x, q⟩, i⟩ := l <;> cases h
      exact List.mem_map_of_mem hl
    rw [hm, without_slid (notMem_minima (a := (i, o == (a == (y l).2))) h₄.nodup ?_)
      (fun h => hK' K le_rfl (h₁₀ h)) (fun h => hK' (K + 1) K.le_succ (h₁₀ h)), h₅]
    · exact hf
    · simp only [signs_append, signs_whisk, List.mem_append]
      exact .inl (.inr List.mem_cons_self)

end WFoamB.SKTG.Sliced
