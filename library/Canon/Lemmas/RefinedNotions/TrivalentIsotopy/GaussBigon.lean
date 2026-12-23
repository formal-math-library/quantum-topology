import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussMoves
import Canon.Lemmas.WFoam.SKTG.Plane.Kept

/-!
# Crossings of a picture that cancel and its Gauss diagram

Two opposite crossings of the same two strands, one after the other, are removed from a picture. Its
Gauss diagram loses them.

## Main results

* `RefinedNotions.TrivalentIsotopy.isRewritten_bigon`: the second move of Reidemeister.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

variable {t : List (TangleEnd Label)} {w w' : Picture [] t}
  {B C : List (SimpleTangle Label Vertex)} {p q : List (TangleEnd Label)}

/-- The numbers below `N` other than `n` and `n + 1`. -/
def others (n N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun c => c ∉ [n, n + 1]

theorem mem_others {n N c : ℕ} : c ∈ others n N ↔ c < N ∧ c ≠ n ∧ c ≠ n + 1 := by
  simp [others]

theorem rank_others_of_le {n N c : ℕ} (hc : c ≤ n) (hn : n + 2 ≤ N) : rank (others n N) c = c :=
  rank_eq_self fun k hk => mem_others.2 ⟨by omega, by omega, by omega⟩

theorem rank_others_add {n N i : ℕ} (hn : n + 2 + i ≤ N) :
    rank (others n N) (n + 2 + i) = n + i := by
  induction i with
  | zero =>
    rw [Nat.add_zero, show n + 2 = n + 1 + 1 from rfl, rank_succ, rank_succ,
      rank_others_of_le le_rfl hn, if_neg (by simp [mem_others]), if_neg (by simp [mem_others])]
  | succ i ih =>
    rw [← Nat.add_assoc, rank_succ, ih (by omega), if_pos (mem_others.2 ⟨by omega, by omega,
      by omega⟩)]
    rfl

theorem keptAttrs_others {β : Type} {X Z : List β} {r s : β} :
    keptAttrs (others X.length (X ++ [r, s] ++ Z).length) (X ++ [r, s] ++ Z) = X ++ Z := by
  have hl : (X ++ [r, s] ++ Z).length = X.length + 2 + Z.length := by
    simp
    omega
  refine List.ext_getElem? fun i => ?_
  rcases lt_or_ge i X.length with h | h
  · conv_lhs => rw [← rank_others_of_le h.le (N := (X ++ [r, s] ++ Z).length) (by omega)]
    rw [getElem?_keptAttrs (mem_others.2 ⟨by omega, by omega, by omega⟩) (by omega),
      List.append_assoc, List.getElem?_append_left h, List.getElem?_append_left h]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rcases lt_or_ge j Z.length with h' | h'
  · conv_lhs => rw [← rank_others_add (N := (X ++ [r, s] ++ Z).length) (by omega)]
    rw [getElem?_keptAttrs (mem_others.2 ⟨by omega, by omega, by omega⟩) (by omega),
      List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_eq_none (by rw [length_keptAttrs, hl, rank_others_add le_rfl]; omega),
      List.getElem?_eq_none (by simpa using h')]

/-- Two crossings that cancel are removed. -/
theorem relisted_bigon (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x y : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([], Piece.cross x y o, []), ([], Piece.cross y x (!o), [])].map
      (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ C) :
    Relisted ((gauss w).removeChords [(crossed B).length, (crossed B).length + 1]) (gauss w') := by
  have h1 : crossed w.1 = crossed B ++ [(x, y, o), (y, x, !o)] ++ crossed C := by
    rw [e, crossed_append, crossed_append, crossed_whisker]
    rfl
  have h2 : crossed w'.1 = crossed B ++ crossed C := by
    rw [e', crossed_append]
  obtain ⟨S, hS⟩ : ∃ S, S = others (crossed B).length (crossed w.1).length := ⟨_, rfl⟩
  have h3 : keptAttrs S (crossed w.1) = crossed w'.1 := by
    rw [hS, h1, h2, keptAttrs_others]
  have h4 : (gauss w).removeChords [(crossed B).length, (crossed B).length + 1] =
      (gauss w).kept S := by
    rw [removeChords_eq_kept hw.valid, hS, length_chords_gauss]
    rfl
  rw [h4]
  have h5 : ((gauss w).kept S).chords = (gauss w').chords := by
    rw [chords_kept, chords_gauss, keptAttrs_map, h3, chords_gauss]
  have h6 : ∀ x ∈ (gauss w).marks, Mark.within S x = true →
      colour w'.1 (x.map (rank S)) = colour w.1 x := by
    intro z hz hS'
    obtain ⟨o, c, hc, rfl⟩ := exists_pieceMark_of_mem_marks hw.valid hw.wen_notMem hz
    rw [length_chords_gauss] at hc
    have h7 : c ∈ S := by cases o <;> simpa [pieceMark] using hS'
    have h8 : (crossed w'.1)[rank S c]? = (crossed w.1)[c]? := by
      rw [← h3, getElem?_keptAttrs h7 hc]
    cases o
    · change colour w'.1 (Mark.under (rank S c)) = colour w.1 (Mark.under c)
      simp only [colour, h8]
    · change colour w'.1 (Mark.over (rank S c)) = colour w.1 (Mark.over c)
      simp only [colour, h8]
  refine relisted_of_fits hw hw' ?_ hlen rfl rfl rfl h5 ?_ (fun b => ?_) (List.length_map _)
    (fun k hk z hz => ?_) fun α ι G E hι hG => ?_
  · rw [e, e', couponsOf_append, couponsOf_append, couponsOf_append, couponsOf_whisker]
    exact .of_eq (by simp [couponsOf, Piece.cross])
  · have h7 := (hw.valid.kept S).2
    rw [h5, List.filter_eq_self.2 fun z hz => ?_] at h7
    · exact h7.trans hw'.marks_perm.symm
    · rw [marks_kept] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      refine decide_eq_true fun h => hw.wen_notMem ?_
      rw [← (Mark.map_eq_wen _ _).1 h]
      exact (List.mem_filter.1 hy).1
  · simp [sides, strands_kept]
  · simp only [loops_kept, List.length_map] at hk
    simp only [loops_kept, List.getElem_map] at hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hy, hy'⟩ := List.mem_filter.1 hy
    rw [h6 y (mem_marks.2 (Or.inr ⟨_, List.getElem_mem hk, hy⟩)) hy', hw.colour_of_mem hk hy]
  · have : Nonempty α := ⟨E (End.cap 0)⟩
    obtain ⟨F, hF, hFG⟩ := hG.exists_of_kept hι (isOpen_of_valid hw.valid hw.wen_notMem).marks
    have h7 := (hw.follows_gauss_iff hι).1 hF
    have h8 : FitsWord ι F E 0 w.1 [] (topRow E t.length) := h7
    have hN : (crossed w.1).length = (crossed B).length + 2 + (crossed C).length := by
      rw [h1, List.length_append, List.length_append]
      rfl
    have key : ∀ c < (crossed w.1).length, c ≠ (crossed B).length → c ≠ (crossed B).length + 1 →
        ∀ o, F (pieceMark o c) = G (pieceMark o (rank S c)) := fun c h9 h10 h11 o => by
      have h12 : c ∈ S := hS ▸ mem_others.2 ⟨h9, h10, h11⟩
      have h13 := hFG (pieceMark o c)
      rwa [if_pos (by cases o <;> simpa [pieceMark] using h12), map_pieceMark] at h13
    rw [e] at h8
    rw [e', ← List.append_nil B, ← List.map_nil (f := Layer.whisker p q)]
    refine FitsWord.change (List.cons_ne_nil _ _) (fun i hi o => ?_) (fun i hi o => ?_)
      (fun _ _ _ => rfl) (fun u v h => ?_) h8
    · rw [key i (by omega) (by omega) (by omega), hS, rank_others_of_le hi.le (by omega)]
    · change G (pieceMark o ((crossed B).length + 0 + i)) =
        F (pieceMark o ((crossed B).length + 2 + i))
      rw [key _ (by omega) (by omega) (by omega), hS, rank_others_add (by omega), Nat.add_zero]
    · have h12 : ∀ i o b, i = 0 ∨ i = 1 → F (pieceMark o ((crossed B).length + i)) (!b) =
          ι (F (pieceMark o ((crossed B).length + i)) b) := fun i o b hi => by
        have h13 := hFG (pieceMark o ((crossed B).length + i))
        rw [if_neg (by cases o <;> simp [pieceMark, hS, mem_others] <;> omega)] at h13
        cases b
        · exact h13
        · exact (hι.eq_iff.2 h13).symm
      rw [fitsWord_bigon] at h
      obtain ⟨rfl, rfl, h13, h14⟩ := h
      simp only [legMark_eq] at h14 ⊢
      rw [fitsWord_nil, ← h12 1 _ _ (Or.inr rfl), ← h12 1 _ _ (Or.inr rfl), h13, h14]
      exact congrArg₂ (fun a b => [a, b]) (h12 0 _ _ (Or.inl rfl)) (h12 0 _ _ (Or.inl rfl))

/-- **The second move**: two opposite crossings of the same two strands are removed. -/
theorem isRewritten_bigon (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x y : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([], Piece.cross x y o, []), ([], Piece.cross y x (!o), [])].map
      (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ C) {n : ℕ} (hn : (crossed B).length = n) :
    IsRewritten ((gauss w).removeChords [n, n + 1]) (gauss w') := by
  subst hn
  exact .single (Or.inl (relisted_bigon hw hw' hlen e e'))

end RefinedNotions.TrivalentIsotopy
