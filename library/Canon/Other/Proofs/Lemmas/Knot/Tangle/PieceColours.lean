import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourTrace
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceBound

/-!
# Colours of a word and its pieces of strand

The colours that a trace carries along a word are constant on the pieces of strand, and every
colour of the pieces at the top of a word is carried by a trace.

## Main results

* `Canon.SlicedTangle.Traces.exists_pieceColours`: a trace colours the pieces.
* `Canon.SlicedTangle.exists_traces_pieces`: colouring by the final pieces is a trace, and each
  piece meets the bottom or a minimum.
* `Canon.SlicedTangle.Traces.exists_lift`: a trace comes from a coloured word.
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u} {α : Type*} {s : List (TangleEnd κ)}

/-- The colours on a line in three parts. -/
theorem ofFn_three_parts (l m r : List (TangleEnd κ)) (f : Fin (l ++ (m ++ r)).length → α) :
    List.ofFn f = List.ofFn (fun i : Fin l.length => f ⟨i, by simp; omega⟩) ++
      (List.ofFn (fun i : Fin m.length => f (StrandTrace.middle l m r i)) ++
        List.ofFn fun i : Fin r.length => f ⟨l.length + m.length + i, by simp; omega⟩) := by
  refine List.ext_getElem (by simp) fun j hj hj' => ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, StrandTrace.middle]
  split_ifs <;> exact congrArg f (Fin.ext (by simp <;> omega))

open StrandTrace in
/-- A trace whose colours on the bottom line are those of some colouring of the pieces there
colours the pieces at the top: every piece keeps its colour, and all colours at the minima are
colours of pieces. -/
theorem Traces.exists_pieceColours : ∀ {w : List (Slice κ (NoCoupon κ))} {t u : List (TangleEnd κ)}
    (h : IsPath t w u) (q : StrandTrace s t) (g : Fin q.numPieces → α) {T C : List α},
    Traces w (List.ofFn fun j => g (q.top j)) T C →
    ∃ g' : Fin (q.addWord w h).numPieces → α,
      T = List.ofFn (fun j => g' ((q.addWord w h).top j)) ∧
      (∀ i, g' ((q.addWord w h).bottom i) = g (q.bottom i)) ∧
      Set.range g ⊆ Set.range g' ∧ ∀ c ∈ C, c ∈ Set.range g'
  | [], _, _, h, q, g, T, C, hT => by
    cases h
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨g, rfl, fun _ => rfl, subset_rfl, fun c hc => by simp at hc⟩
  | ⟨l, x, r⟩ :: w, t, u, h, q, g, T, C, hT => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      obtain ⟨-, hT⟩ := hT
      refine exists_pieceColours h₂ (addSlice ⟨l, .crossing a b o, r⟩ q) g
        (C := C) (T := T) ?_
      convert hT using 1
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      rw [ofFn_three_parts l [b, a] r, ofFn_three_parts l [a, b] r]
      simp [List.drop_append, List.drop_of_length_le, addSlice, addCrossing, middle, top]
      refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_))
        (congrArg (g (q.top _) :: g (q.top _) :: ·) (congrArg List.ofFn (funext fun i => ?_)))
      · simp [i.isLt.ne, (Nat.lt_succ_of_lt i.isLt).ne]
      · simp [show l.length + 2 + i.1 ≠ l.length by omega,
          show l.length + 2 + i.1 ≠ l.length + 1 by omega]
    | cup a =>
      obtain ⟨-, c, C', rfl, hT⟩ := hT
      obtain ⟨g', hT', hb, hr, hC⟩ := exists_pieceColours h₂ (addSlice ⟨l, .cup a, r⟩ q)
        (Fin.snoc g c : Fin (q.numPieces + 1) → α) (C := C') (T := T) (by
          convert hT using 1
          simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
          rw [ofFn_three_parts l [a, a.flip] r, ofFn_three_parts l [] r]
          simp [addSlice, addCup, middle, beside, top]
          funext i
          simp [show ¬ l.length + 2 + i.1 < l.length by omega,
            show l.length + 2 + i.1 - 2 = l.length + i.1 by omega])
      refine ⟨g', hT', fun i => (hb i).trans (Fin.snoc_castSucc ..), ?_, fun z hz => ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hr ⟨i.castSucc, Fin.snoc_castSucc ..⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact hr ⟨Fin.last _, Fin.snoc_last ..⟩
        · exact hC z hz
    | cap a =>
      obtain ⟨hlen, c, hc, hT⟩ := hT
      obtain ⟨_ | n, top, bottom⟩ := q
      · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
      simp only [Slice.src, Generator.src] at hc hT
      rw [ofFn_three_parts l [a, a.flip] r] at hc hT
      simp [List.drop_append, List.drop_of_length_le] at hc hT
      have hcap : g (top (middle l [a, a.flip] r ⟨0, by simp⟩)) =
          g (top (middle l [a, a.flip] r ⟨1, by simp⟩)) := hc.1.trans hc.2.symm
      have hline : ∀ (n' : ℕ) (k : Fin (l ++ ([] ++ r)).length → Fin n') (g' : Fin n' → α),
          (∀ j, g' (k j) = g (top (beside l [] [a, a.flip] r j (by
            have := j.2; simp; omega)))) →
          Traces w (List.ofFn fun j => g' (k j)) T C := fun n' k g' hk => by
        convert hT using 1
        rw [ofFn_three_parts l [] r]
        simp [hk, beside]
        funext i
        congr 2
        ext
        simp
        omega
      let x := top (middle l [a, a.flip] r ⟨0, by simp⟩)
      let y := top (middle l [a, a.flip] r ⟨1, by simp⟩)
      simp only [StrandTrace.addWord, addSlice, addCap]
      by_cases hxy : x = y
      · rw [dif_pos hxy]
        exact exists_pieceColours h₂ ⟨n + 1, _, bottom⟩ g (hline _ _ g fun _ => rfl)
      · rw [dif_neg hxy]
        have hg : ∀ z, g (y.succAbove (absorb x y hxy z)) = g z := fun z => by
          rw [succAbove_absorb]
          split_ifs with hz
          · rw [hz]; exact hcap
          · rfl
        obtain ⟨g', hT', hb, hr, hC⟩ :=
          exists_pieceColours h₂ ⟨n, _, fun j => absorb x y hxy (bottom j)⟩
            (fun i => g (y.succAbove i)) (hline _ _ _ fun _ => hg _)
        refine ⟨g', hT', fun i => (hb i).trans (hg _), ?_, hC⟩
        rintro _ ⟨z, rfl⟩
        exact hr ⟨_, hg z⟩

open StrandTrace in
/-- Colours of the pieces at the top of a word are carried by a trace, and each of them is the
colour of a piece at the bottom or at a minimum. -/
theorem exists_traces_pieces : ∀ {w : List (Slice κ (NoCoupon κ))} {t u : List (TangleEnd κ)}
    (h : IsPath t w u) (q : StrandTrace s t) (g : Fin (q.addWord w h).numPieces → α),
    ∃ (f : Fin q.numPieces → α) (C : List α),
      Traces w (List.ofFn fun j => f (q.top j))
          (List.ofFn fun j => g ((q.addWord w h).top j)) C ∧
        (∀ i, g ((q.addWord w h).bottom i) = f (q.bottom i)) ∧
        ∀ z, g z ∈ Set.range f ∨ g z ∈ C
  | [], _, _, h, q, g => by
    cases h
    exact ⟨g, [], ⟨rfl, rfl⟩, fun _ => rfl, fun z => Or.inl ⟨z, rfl⟩⟩
  | ⟨l, x, r⟩ :: w, t, u, h, q, g => by
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      obtain ⟨f, C, hT, hb, hr⟩ := exists_traces_pieces h₂ (addSlice ⟨l, .crossing a b o, r⟩ q) g
      refine ⟨f, C, ⟨?_, (congrArg (fun S => Traces w S _ C) ?_).mpr hT⟩, hb, hr⟩
      · rw [List.length_ofFn]
        simp [Slice.src, Generator.src]
        omega
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      rw [ofFn_three_parts l [b, a] r, ofFn_three_parts l [a, b] r]
      simp [List.drop_append, List.drop_of_length_le, addSlice, addCrossing, middle, top]
      refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_))
        (congrArg (_ :: _ :: ·) (congrArg List.ofFn (funext fun i => ?_)))
      · simp [i.isLt.ne, (Nat.lt_succ_of_lt i.isLt).ne]
      · simp [show l.length + 2 + i.1 ≠ l.length by omega,
          show l.length + 2 + i.1 ≠ l.length + 1 by omega]
    | cup a =>
      obtain ⟨f, C, hT, hb, hr⟩ := exists_traces_pieces h₂ (addSlice ⟨l, .cup a, r⟩ q) g
      refine ⟨fun i => f i.castSucc, f (Fin.last q.numPieces) :: C,
        ⟨?_, _, C, rfl, (congrArg (fun S => Traces w S _ C) ?_).mpr hT⟩, hb, fun z => ?_⟩
      rotate_left 2
      · rcases hr z with ⟨i, hi⟩ | hz
        · refine i.lastCases (fun hi => Or.inr (hi ▸ List.mem_cons_self ..))
            (fun i hi => Or.inl ⟨i, hi⟩) hi
        · exact Or.inr (List.mem_cons_of_mem _ hz)
      · rw [List.length_ofFn]
        simp [Slice.src, Generator.src]
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      rw [ofFn_three_parts l [a, a.flip] r, ofFn_three_parts l [] r]
      simp [addSlice, addCup, middle, beside, top]
      funext i
      simp [show ¬ l.length + 2 + i.1 < l.length by omega,
        show l.length + 2 + i.1 - 2 = l.length + i.1 by omega]
    | cap a =>
      obtain ⟨_ | n, top, bottom⟩ := q
      · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
      let x := top (middle l [a, a.flip] r ⟨0, by simp⟩)
      let y := top (middle l [a, a.flip] r ⟨1, by simp⟩)
      let kept : Fin (l ++ ([] ++ r)).length → Fin (n + 1) := fun j =>
        top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega))
      revert g
      simp only [StrandTrace.addWord, addSlice, addCap]
      by_cases hxy : x = y
      · rw [dif_pos hxy]
        intro g
        obtain ⟨f, C, hT, hb, hr⟩ := exists_traces_pieces h₂ ⟨n + 1, kept, bottom⟩ g
        refine ⟨f, C, ⟨?_, f x, ?_, (congrArg (fun S => Traces w S _ C) ?_).mpr hT⟩, hb, hr⟩
        · rw [List.length_ofFn]
          simp [Slice.src, Generator.src]
          omega
        · simp only [Slice.src, Generator.src]
          rw [ofFn_three_parts l [a, a.flip] r]
          simp
          exact ⟨rfl, congrArg f hxy.symm⟩
        · simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
          rw [ofFn_three_parts l [a, a.flip] r, ofFn_three_parts l [] r]
          simp [List.drop_append, List.drop_of_length_le, beside, StrandTrace.top, kept]
          funext i
          congr 2
          ext
          simp
          omega
      · rw [dif_neg hxy]
        intro g
        obtain ⟨f, C, hT, hb, hr⟩ := exists_traces_pieces h₂
          ⟨n, fun j => absorb x y hxy (kept j), fun j => absorb x y hxy (bottom j)⟩ g
        refine ⟨fun i => f (absorb x y hxy i), C,
          ⟨?_, f (absorb x y hxy x), ?_, (congrArg (fun S => Traces w S _ C) ?_).mpr hT⟩, hb,
          fun z => (hr z).imp_left fun ⟨i, hi⟩ => ⟨y.succAbove i, ?_⟩⟩
        rotate_left 3
        · have : absorb x y hxy (y.succAbove i) = i := Fin.succAbove_right_injective (p := y)
            (by rw [succAbove_absorb, if_neg (y.succAbove_ne i)])
          exact (congrArg f this).trans hi
        · rw [List.length_ofFn]
          simp [Slice.src, Generator.src]
          omega
        · simp only [Slice.src, Generator.src]
          rw [ofFn_three_parts l [a, a.flip] r]
          simp
          exact ⟨rfl, congrArg f (absorb_self_left x y hxy)⟩
        · simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt]
          rw [ofFn_three_parts l [a, a.flip] r, ofFn_three_parts l [] r]
          simp [List.drop_append, List.drop_of_length_le, beside, StrandTrace.top, kept]
          funext i
          congr 3
          ext
          simp
          omega

/-- The colours `S` on the points of a line, with their directions. -/
def withColours (S : List α) (t : List (TangleEnd Unit)) : List (TangleEnd α) :=
  List.zipWith (fun c a => (c, a.2)) S t

theorem withColours_append {S S' : List α} {t t' : List (TangleEnd Unit)}
    (h : S.length = t.length) :
    withColours (S ++ S') (t ++ t') = withColours S t ++ withColours S' t' :=
  List.zipWith_append h

theorem map_withColours {S : List α} {t : List (TangleEnd Unit)} (h : S.length = t.length) :
    (withColours S t).map (Prod.map (fun _ => ()) _root_.id) = t :=
  List.ext_getElem (by simp [withColours, h]) fun j _ _ => by simp [withColours]

open StrandTrace in
/-- A trace comes from a coloured word. -/
theorem Traces.exists_lift : ∀ {w : List (Slice Unit (NoCoupon Unit))}
    {t u : List (TangleEnd Unit)}, IsPath t w u → ∀ {S T C : List α}, S.length = t.length →
    Traces w S T C →
    ∃ v : List (Slice α (NoCoupon α)), IsPath (withColours S t) v (withColours T u) ∧
      recolour (fun _ => ()) v = w
  | [], _, _, h, S, T, C, _, hT => by
    cases h
    obtain ⟨rfl, -⟩ := hT
    exact ⟨[], rfl, rfl⟩
  | ⟨l, x, r⟩ :: w, t, u, ⟨h₁, h₂⟩, S, T, C, hS, hT => by
    subst h₁
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      obtain ⟨hlen, hT⟩ := hT
      obtain ⟨A, c₁, c₂, B, rfl, hA, hB⟩ : ∃ A c₁ c₂ B, S = A ++ (c₁ :: c₂ :: B) ∧
          A.length = l.length ∧ B.length = r.length := by
        refine ⟨S.take l.length, S[l.length], S[l.length + 1], S.drop (l.length + 2), ?_, ?_, ?_⟩
        · rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]
        all_goals simp; omega
      simp [← hA, List.drop_append, List.drop_of_length_le] at hT
      obtain ⟨v, hv, hrec⟩ := exists_lift h₂
        (S := A ++ (c₂ :: c₁ :: B)) (by simp [Slice.tgt, Generator.tgt, hA, hB]) hT
      refine ⟨⟨withColours A l, .crossing (c₁, a.2) (c₂, b.2) o, withColours B r⟩ :: v,
        ⟨?_, ?_⟩, ?_⟩
      · simp [Slice.src, Generator.src, withColours_append hA]
        rfl
      · simpa [Slice.tgt, Generator.tgt, withColours, List.zipWith_append hA] using hv
      · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_withColours hA,
          map_withColours hB] at hrec ⊢
        exact hrec
    | cup a =>
      obtain ⟨hlen, c, C', rfl, hT⟩ := hT
      obtain ⟨A, B, rfl, hA, hB⟩ : ∃ A B, S = A ++ B ∧
          A.length = l.length ∧ B.length = r.length :=
        ⟨_, _, (List.take_append_drop l.length S).symm, by simp; omega, by simp; omega⟩
      simp [← hA] at hT
      obtain ⟨v, hv, hrec⟩ := exists_lift h₂
        (S := A ++ (c :: c :: B)) (by simp [Slice.tgt, Generator.tgt, hA, hB]) hT
      refine ⟨⟨withColours A l, .cup (c, a.2), withColours B r⟩ :: v, ⟨?_, ?_⟩, ?_⟩
      · simp [Slice.src, Generator.src, withColours_append hA]
      · simpa [Slice.tgt, Generator.tgt, TangleEnd.flip, withColours, List.zipWith_append hA]
          using hv
      · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_withColours hA,
          map_withColours hB] at hrec ⊢
        exact hrec
    | cap a =>
      obtain ⟨hlen, c, hc, hT⟩ := hT
      obtain ⟨A, B, rfl, hA, hB⟩ : ∃ A B, S = A ++ (c :: c :: B) ∧
          A.length = l.length ∧ B.length = r.length := by
        refine ⟨S.take l.length, (S.drop l.length).drop 2, ?_, by simp; omega, by simp; omega⟩
        have := List.take_append_drop 2 (S.drop l.length)
        rw [hc] at this
        exact (List.take_append_drop l.length S).symm.trans (congrArg _ this.symm)
      simp [← hA, List.drop_append, List.drop_of_length_le] at hT
      obtain ⟨v, hv, hrec⟩ := exists_lift h₂
        (S := A ++ B) (by simp [Slice.tgt, Generator.tgt, hA, hB]) hT
      refine ⟨⟨withColours A l, .cap (c, a.2), withColours B r⟩ :: v, ⟨?_, ?_⟩, ?_⟩
      · simp [Slice.src, Generator.src, TangleEnd.flip, withColours_append hA]
        rfl
      · simpa [Slice.tgt, Generator.tgt, withColours, List.zipWith_append hA] using hv
      · simp [recolour, Slice.colourStrands, Generator.colourStrands, map_withColours hA,
          map_withColours hB] at hrec ⊢
        exact hrec

end Canon.SlicedTangle
