import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceColours
import Canon.Published3.Tangle.Components

/-!
# The components of a sliced diagram without coupons

The proofs read a sliced diagram from the bottom to the top and number the pieces of strand seen so
far: a minimum starts a piece, a maximum joins two pieces or closes one up.  The official components
are classes of points on the lines of the diagram, joined by strands.  At the top of the diagram the
numbered pieces are the components, with the same ones at the end points.

Both are compared by colours: a colouring of the points on the lines that is constant on the strands
is a trace of colours in the sense of the proofs, and conversely.

## Main results

All in the namespace `Published3.Links.TangleComponents`.

* `exists_equiv_component`: the pieces and the components.
* `numComponents_slicedTangleEquiv`: their numbers.
-/

namespace Published3.Links.TangleComponents

open Canon.SlicedTangle (Slice NoCoupon Traces IsPath)
open Published3.SlicedTangle (line Joined)

universe u

variable {κ : Type u} {α : Type*}

/-- Two lists that agree in their first `a` and in their last `b` entries. -/
theorem exists_parts {S S' : List α} {a b m m' : ℕ} (hS : S.length = a + m + b)
    (hS' : S'.length = a + m' + b) (hl : ∀ i < a, S[i]? = S'[i]?)
    (hr : ∀ i < b, S[a + m + i]? = S'[a + m' + i]?) :
    ∃ A M M' B, A.length = a ∧ M.length = m ∧ M'.length = m' ∧ B.length = b ∧
      S = A ++ (M ++ B) ∧ S' = A ++ (M' ++ B) := by
  have h1 : S'.take a = S.take a := List.ext_getElem? fun i => by
    rcases lt_or_ge i a with h | h
    · rw [List.getElem?_take_of_lt h, List.getElem?_take_of_lt h, hl i h]
    · simp [h]
  have h2 : S'.drop (a + m') = S.drop (a + m) := List.ext_getElem? fun i => by
    rw [List.getElem?_drop, List.getElem?_drop]
    rcases lt_or_ge i b with h | h
    · exact (hr i h).symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  refine ⟨S.take a, (S.drop a).take m, (S'.drop a).take m', S.drop (a + m), by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, ?_, ?_⟩
  · rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  · rw [← h2, ← List.drop_drop, List.take_append_drop, ← h1, List.take_append_drop]

/-- The lists `c k` colour the points on the lines of a word of slices that starts with the ends
`t`, with one colour at both ends of a strand. -/
structure IsColouring (t : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ)))
    (c : ℕ → List α) : Prop where
  /-- There is one colour for each point. -/
  length_eq : ∀ k ≤ w.length,
    (c k).length = (line (fun b => b.2.1) t (w.map simpleEquiv) k).length
  /-- The ends of a strand have one colour. -/
  eq_of_joined : ∀ x y, Joined (fun b => b.1) (fun b => b.2.1) (w.map simpleEquiv) x y →
    (c x.1)[x.2]? = (c y.1)[y.2]?

/-- A colouring of the points of a word colours the points above its first slice. -/
theorem IsColouring.tail {t : List (TangleEnd κ)} {x : Slice κ (NoCoupon κ)}
    {w : List (Slice κ (NoCoupon κ))} {c : ℕ → List α} (h : IsColouring t (x :: w) c) :
    IsColouring x.tgt w fun k => c (k + 1) where
  length_eq k hk := by
    rw [h.length_eq (k + 1) (Nat.succ_le_succ hk)]
    cases k with
    | zero => exact congrArg List.length (top_simpleEquiv x)
    | succ k => rfl
  eq_of_joined := by
    rintro _ _ ⟨k, p, q, g, hk, hg⟩
    rcases hg with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl⟩ |
      ⟨a, b, o, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact h.eq_of_joined (k + 1, _) (k + 2, _) ⟨k + 1, p, q, g, hk, .inl ⟨i, hi, rfl, rfl⟩⟩
    · exact h.eq_of_joined (k + 1, _) (k + 2, _) ⟨k + 1, p, q, g, hk, .inr (.inl ⟨i, hi, rfl, rfl⟩)⟩
    · exact h.eq_of_joined (k + 1, _) (k + 1, _)
        ⟨k + 1, p, q, _, hk, .inr (.inr (.inl ⟨a, rfl, rfl, rfl⟩))⟩
    · exact h.eq_of_joined (k + 2, _) (k + 2, _)
        ⟨k + 1, p, q, _, hk, .inr (.inr (.inr (.inl ⟨a, rfl, rfl, rfl⟩)))⟩
    · exact h.eq_of_joined (k + 1, _) (k + 2, _)
        ⟨k + 1, p, q, _, hk, .inr (.inr (.inr (.inr ⟨a, b, o, rfl, .inl ⟨rfl, rfl⟩⟩)))⟩
    · exact h.eq_of_joined (k + 1, _) (k + 2, _)
        ⟨k + 1, p, q, _, hk, .inr (.inr (.inr (.inr ⟨a, b, o, rfl, .inr ⟨rfl, rfl⟩⟩)))⟩

/-- A colouring of the points gives the colours carried along the word, and every colour is one of
the lowest line or of a minimum. -/
theorem IsColouring.exists_traces : ∀ {w : List (Slice κ (NoCoupon κ))} {t u : List (TangleEnd κ)},
    IsPath t w u → ∀ {c : ℕ → List α}, IsColouring t w c →
    ∃ C, Traces w (c 0) (c w.length) C ∧ ∀ k ≤ w.length, ∀ a ∈ c k, a ∈ c 0 ∨ a ∈ C
  | [], _, _, _, c, _ => ⟨[], ⟨rfl, rfl⟩, fun k hk a ha => .inl (by
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact ha)⟩
  | ⟨l, g, r⟩ :: w, _, u, ⟨rfl, hp⟩, c, h => by
    obtain ⟨C, hC, hmem⟩ := exists_traces hp h.tail
    have hmem' : ∀ k ≤ w.length + 1, ∀ z ∈ c k, z ∈ c 0 ∨ z ∈ c 1 ∨ z ∈ C
      | 0, _, _, hz => .inl hz
      | k + 1, hk, z, hz => .inr (hmem k (Nat.le_of_succ_le_succ hk) z hz)
    have h0 : (c 0).length = l.length + g.src.length + r.length :=
      (h.length_eq 0 (Nat.zero_le _)).trans (by simp [line, Slice.src]; omega)
    have h1 : (c 1).length = l.length + g.tgt.length + r.length :=
      (h.length_eq 1 (Nat.succ_le_succ (Nat.zero_le _))).trans
        ((congrArg List.length (top_simpleEquiv ⟨l, g, r⟩)).trans (by simp [Slice.tgt]; omega))
    obtain ⟨A, M, M', B, hA, hM, hM', hB, e, e'⟩ := exists_parts h0 h1 (fun i hi =>
      h.eq_of_joined (0, i) (1, i) ⟨0, l, r, _, rfl, .inl ⟨i, hi, rfl, rfl⟩⟩) fun i hi => by
        have := h.eq_of_joined (0, _) (1, _) ⟨0, l, r, _, rfl, .inr (.inl ⟨i, hi, rfl, rfl⟩)⟩
        rwa [bottom_elementaryEquiv, top_elementaryEquiv] at this
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      have m1 := h.eq_of_joined (0, l.length) (1, l.length + 1)
        ⟨0, l, r, _, rfl, .inr (.inr (.inr (.inr ⟨a, b, o, rfl, .inl ⟨rfl, rfl⟩⟩)))⟩
      have m2 := h.eq_of_joined (0, l.length + 1) (1, l.length)
        ⟨0, l, r, _, rfl, .inr (.inr (.inr (.inr ⟨a, b, o, rfl, .inr ⟨rfl, rfl⟩⟩)))⟩
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hM
      obtain ⟨x', y', rfl⟩ := List.length_eq_two.1 hM'
      simp [e, e', ← hA] at m1 m2
      subst m1 m2
      refine ⟨C, ⟨h0, (congrArg (Traces w · _ C) ?_).mpr hC⟩, fun k hk z hz => ?_⟩
      · simp [e, e', ← hA]
      · have := hmem' k hk z hz
        simp only [e, e', List.mem_append, List.mem_cons] at this ⊢
        tauto
    | cup a =>
      have m1 := h.eq_of_joined (1, l.length) (1, l.length + 1)
        ⟨0, l, r, _, rfl, .inr (.inr (.inr (.inl ⟨a, rfl, rfl, rfl⟩)))⟩
      obtain rfl := List.length_eq_zero_iff.1 hM
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hM'
      simp [e', ← hA] at m1
      subst m1
      refine ⟨x :: C, ⟨h0, x, C, rfl, (congrArg (Traces w · _ C) ?_).mpr hC⟩, fun k hk z hz => ?_⟩
      · simp [e, e', ← hA]
      · have := hmem' k hk z hz
        simp only [e, e', List.mem_append, List.mem_cons] at this ⊢
        tauto
    | cap a =>
      have m1 := h.eq_of_joined (0, l.length) (0, l.length + 1)
        ⟨0, l, r, _, rfl, .inr (.inr (.inl ⟨_, rfl, rfl, rfl⟩))⟩
      obtain rfl := List.length_eq_zero_iff.1 hM'
      obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hM
      simp [e, ← hA] at m1
      subst m1
      refine ⟨C, ⟨h0, x, ?_, (congrArg (Traces w · _ C) ?_).mpr hC⟩, fun k hk z hz => ?_⟩
      · simp [e, ← hA]
      · simp [e, e', ← hA]
      · have := hmem' k hk z hz
        simp only [e, e', List.mem_append, List.mem_cons] at this ⊢
        tauto

/-- Colours on the lowest line, and on the lines above it. -/
def consLines (S : List α) (c : ℕ → List α) : ℕ → List α
  | 0 => S
  | k + 1 => c k

open Diagram.Layered in
/-- A colouring of the points above a slice, and colours on the line below it that fit. -/
theorem IsColouring.cons {l r : List (TangleEnd κ)}
    {g : Canon.SlicedTangle.Generator κ (NoCoupon κ)} {w : List (Slice κ (NoCoupon κ))}
    {c : ℕ → List α} (h : IsColouring (Slice.tgt ⟨l, g, r⟩) w c) {A M M' B : List α}
    (hA : A.length = l.length) (hM : M.length = g.src.length) (hM' : M'.length = g.tgt.length)
    (hB : B.length = r.length) (e : c 0 = A ++ (M' ++ B))
    (hcap : ∀ a, elementaryEquiv g = Piece.cap a → ∃ x, M = [x, x])
    (hcup : ∀ a, elementaryEquiv g = Piece.cup a → ∃ x, M' = [x, x])
    (hcross : ∀ a b o, elementaryEquiv g = Piece.cross a b o → ∃ x y, M = [x, y] ∧ M' = [y, x]) :
    IsColouring (Slice.src ⟨l, g, r⟩) (⟨l, g, r⟩ :: w) (consLines (A ++ (M ++ B)) c) where
  length_eq
    | 0, _ => by simp [consLines, line, Slice.src, hA, hM, hB]
    | k + 1, hk => (h.length_eq k (Nat.le_of_succ_le_succ hk)).trans <| by
      cases k with
      | zero => exact congrArg List.length (top_simpleEquiv ⟨l, g, r⟩).symm
      | succ k => rfl
  eq_of_joined := by
    rintro _ _ ⟨_ | k, p, q, g', hk, hg⟩
    · obtain ⟨rfl, rfl, rfl⟩ : l = p ∧ elementaryEquiv g = g' ∧ r = q := by
        simpa [simpleEquiv] using hk
      rw [bottom_elementaryEquiv, top_elementaryEquiv, ← hM, ← hM', ← hA] at hg
      rcases hg with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨a, hg, rfl, rfl⟩ | ⟨a, hg, rfl, rfl⟩ |
        ⟨a, b, o, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · simp [consLines, e, List.getElem?_append_left hi]
      · simp [consLines, e, add_assoc, List.getElem?_append_right]
      · obtain ⟨x, rfl⟩ := hcap a hg
        simp [consLines]
      · obtain ⟨x, rfl⟩ := hcup a hg
        simp [consLines, e]
      · obtain ⟨x, y, rfl, rfl⟩ := hcross a b o hg
        simp [consLines, e]
      · obtain ⟨x, y, rfl, rfl⟩ := hcross a b o hg
        simp [consLines, e]
    · rcases hg with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨a, hg, rfl, rfl⟩ | ⟨a, hg, rfl, rfl⟩ |
        ⟨a, b, o, hg, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h.eq_of_joined (k, _) (k + 1, _) ⟨k, p, q, g', hk, .inl ⟨i, hi, rfl, rfl⟩⟩
      · exact h.eq_of_joined (k, _) (k + 1, _) ⟨k, p, q, g', hk, .inr (.inl ⟨i, hi, rfl, rfl⟩)⟩
      · exact h.eq_of_joined (k, _) (k, _)
          ⟨k, p, q, g', hk, .inr (.inr (.inl ⟨a, hg, rfl, rfl⟩))⟩
      · exact h.eq_of_joined (k + 1, _) (k + 1, _)
          ⟨k, p, q, g', hk, .inr (.inr (.inr (.inl ⟨a, hg, rfl, rfl⟩)))⟩
      · exact h.eq_of_joined (k, _) (k + 1, _)
          ⟨k, p, q, g', hk, .inr (.inr (.inr (.inr ⟨a, b, o, hg, .inl ⟨rfl, rfl⟩⟩)))⟩
      · exact h.eq_of_joined (k, _) (k + 1, _)
          ⟨k, p, q, g', hk, .inr (.inr (.inr (.inr ⟨a, b, o, hg, .inr ⟨rfl, rfl⟩⟩)))⟩

/-- The colours carried along a word give a colouring of the points. -/
theorem exists_isColouring : ∀ {w : List (Slice κ (NoCoupon κ))} {t u : List (TangleEnd κ)},
    IsPath t w u → ∀ {S T C : List α}, Traces w S T C → S.length = t.length →
    ∃ c, IsColouring t w c ∧ c 0 = S ∧ c w.length = T ∧ ∀ z ∈ C, ∃ k ≤ w.length, z ∈ c k
  | [], _, _, _, S, _, _, ⟨rfl, rfl⟩, hS =>
    ⟨fun _ => S, ⟨fun k hk => by
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      exact hS, by rintro _ _ ⟨k, _, _, _, hk, -⟩; simp at hk⟩, rfl, rfl, by simp⟩
  | ⟨l, .coupon box, r⟩ :: w, _, _, _, _, _, _, _, _ => nomatch box
  | ⟨l, .crossing a b o, r⟩ :: w, _, u, ⟨rfl, hp⟩, S, T, C, ⟨hlen, h⟩, _ => by
    obtain ⟨A, M, -, B, hA, hM, -, hB, rfl, -⟩ :=
      exists_parts hlen hlen (fun _ _ => rfl) fun _ _ => rfl
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hM
    simp [← hA] at h
    obtain ⟨c, hc, h0, hT, hC⟩ := exists_isColouring hp h (by
      simp [Slice.tgt, Canon.SlicedTangle.Generator.tgt, hA, hB])
    exact ⟨consLines _ c, hc.cons hA rfl rfl hB (M' := [y, x]) h0 nofun nofun
      fun _ _ _ _ => ⟨x, y, rfl, rfl⟩, rfl, hT, fun z hz =>
        (hC z hz).elim fun k hk => ⟨k + 1, Nat.succ_le_succ hk.1, hk.2⟩⟩
  | ⟨l, .cup a, r⟩ :: w, _, u, ⟨rfl, hp⟩, S, T, _, ⟨hlen, x, C, rfl, h⟩, _ => by
    obtain ⟨A, M, -, B, hA, hM, -, hB, rfl, -⟩ := exists_parts (m := 0) (m' := 0)
      hlen hlen (fun _ _ => rfl) fun _ _ => rfl
    obtain rfl := List.length_eq_zero_iff.1 hM
    simp [← hA] at h
    obtain ⟨c, hc, h0, hT, hC⟩ := exists_isColouring hp h (by
      simp [Slice.tgt, Canon.SlicedTangle.Generator.tgt, hA, hB])
    refine ⟨consLines _ c, hc.cons hA rfl rfl hB (M' := [x, x]) h0 nofun
      (fun _ _ => ⟨x, rfl⟩) nofun, rfl, hT, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), show z ∈ c 0 by simp [h0]⟩
    · exact (hC z hz).elim fun k hk => ⟨k + 1, Nat.succ_le_succ hk.1, hk.2⟩
  | ⟨l, .cap a, r⟩ :: w, _, u, ⟨rfl, hp⟩, S, T, C, ⟨hlen, x, hx, h⟩, _ => by
    obtain ⟨A, M, -, B, hA, hM, -, hB, rfl, -⟩ :=
      exists_parts hlen hlen (fun _ _ => rfl) fun _ _ => rfl
    obtain ⟨x', y, rfl⟩ := List.length_eq_two.1 hM
    simp [← hA] at h hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨c, hc, h0, hT, hC⟩ := exists_isColouring hp h (by
      simp [Slice.tgt, Canon.SlicedTangle.Generator.tgt, hA, hB])
    exact ⟨consLines _ c, hc.cons hA rfl rfl hB (M' := []) h0
      (fun _ _ => ⟨_, rfl⟩) nofun nofun, rfl, hT, fun z hz =>
        (hC z hz).elim fun k hk => ⟨k + 1, Nat.succ_le_succ hk.1, hk.2⟩⟩

section Diagram

open Diagram.Layered

variable {I K : Type*} {bot top : K → List (TangleEnd I)}

/-- A line of a diagram carries the ends below the next simple tangle. -/
theorem line_eq_bottom {w : List (SimpleTangle I K)} {s t : List (TangleEnd I)}
    (h : Diagram.Layered.IsPath TangleEnd.flip bot top s w t) {k : ℕ} {x : SimpleTangle I K}
    (hk : w[k]? = some x) : line top s w k = x.bottom bot := by
  induction w generalizing s k with
  | nil => simp at hk
  | cons y w ih =>
    cases k with
    | zero =>
      obtain rfl : y = x := by simpa using hk
      exact h.1
    | succ k =>
      rw [← ih h.2 hk]
      cases k <;> rfl

/-- The ends of a strand are points of the diagram. -/
theorem lt_of_joined {w : List (SimpleTangle I K)} {s t : List (TangleEnd I)}
    (h : Diagram.Layered.IsPath TangleEnd.flip bot top s w t) {x y : ℕ × ℕ}
    (hj : Joined bot top w x y) :
    (x.1 < w.length + 1 ∧ x.2 < (line top s w x.1).length) ∧
      y.1 < w.length + 1 ∧ y.2 < (line top s w y.1).length := by
  obtain ⟨k, p, q, g, hk, hg⟩ := hj
  have hlt : k < w.length := (List.getElem?_eq_some_iff.1 hk).1
  have h0 := line_eq_bottom h hk
  have h1 : line top s w (k + 1) = SimpleTangle.top top (p, g, q) := by simp [line, hk]
  rcases hg with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl⟩ | ⟨a, rfl, rfl, rfl⟩ |
    ⟨a, b, o, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
  simp [h0, h1, SimpleTangle.bottom, SimpleTangle.top, ElementaryTangle.bottom,
    ElementaryTangle.top, Piece.dom, Piece.cod, Piece.cup, Piece.cap, Piece.cross] <;> omega

variable {s t : List (TangleEnd I)} (T : SlicedTangle bot top s t)

/-- The components of a diagram, as colours of the points on its lines. -/
def componentLines (k : ℕ) : List T.Component :=
  if hk : k < T.1.length + 1 then
    List.ofFn fun i : Fin (line top s T.1 k).length => Quot.mk _ ⟨⟨k, hk⟩, i⟩
  else []

/-- There is one colour for each point. -/
theorem length_componentLines {k : ℕ} (hk : k < T.1.length + 1) :
    (componentLines T k).length = (line top s T.1 k).length :=
  (congrArg List.length (dif_pos hk)).trans List.length_ofFn

/-- The colour of a point is its component. -/
theorem getElem?_componentLines {k i : ℕ} (hk : k < T.1.length + 1)
    (hi : i < (line top s T.1 k).length) :
    (componentLines T k)[i]? = some (Quot.mk _ ⟨⟨k, hk⟩, ⟨i, hi⟩⟩) :=
  (congrArg (fun l : List T.Component => l[i]?) (dif_pos hk)).trans
    (List.getElem?_ofFn.trans (dif_pos hi))

end Diagram

variable {s t : List (TangleEnd κ)} (T : Canon.SlicedTangle κ (NoCoupon κ) s t)

/-- The components are a colouring of the points. -/
theorem isColouring_componentLines :
    IsColouring s T.slices (componentLines (slicedTangleEquiv T)) where
  length_eq k hk := length_componentLines (slicedTangleEquiv T)
    (Nat.lt_succ_of_le (hk.trans_eq (List.length_map _).symm))
  eq_of_joined x y hxy := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := lt_of_joined (slicedTangleEquiv T).2 hxy
    refine (getElem?_componentLines _ h1 h2).trans
      (.trans ?_ (getElem?_componentLines _ h3 h4).symm)
    exact congrArg some (Quot.sound hxy)

/-- The numbered pieces of strand at the top of a sliced diagram without coupons are the components
of the diagram, and the pieces at its end points are the components there. -/
theorem exists_equiv_component :
    ∃ e : Fin T.strandTrace.numPieces ≃ (slicedTangleEquiv T).Component,
      (∀ i, e (T.strandTrace.bottom i) = (slicedTangleEquiv T).endComponent (.inl i)) ∧
        ∀ j, e (T.strandTrace.top j) = (slicedTangleEquiv T).endComponent (.inr j) := by
  have hlen : (slicedTangleEquiv T).1.length = T.slices.length := List.length_map _
  obtain ⟨C, hC, hmem⟩ := (isColouring_componentLines T).exists_traces T.isPath
  have h0 : componentLines (slicedTangleEquiv T) 0 =
      List.ofFn fun i : Fin s.length => (slicedTangleEquiv T).endComponent (.inl i) :=
    dif_pos (Nat.succ_pos _)
  have h1 : componentLines (slicedTangleEquiv T) T.slices.length =
      List.ofFn fun i : Fin t.length => (slicedTangleEquiv T).endComponent (.inr i) :=
    (congrArg _ hlen.symm).trans ((dif_pos (Nat.lt_succ_self _)).trans
      (List.ofFn_congr (congrArg List.length (SlicedTangle.line_length (slicedTangleEquiv T).2)) _))
  rw [h0, h1] at hC
  obtain ⟨g, htop, hbot, hr, hr'⟩ := hC.exists_pieceColours T.isPath
    (Canon.SlicedTangle.StrandTrace.initial s)
    (fun i => (slicedTangleEquiv T).endComponent (.inl i))
  have hg : Function.Surjective g := by
    rintro ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
    rcases hmem k (by omega) _ (List.mem_of_getElem? (getElem?_componentLines _ hk hi)) with h | h
    · rw [h0] at h
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 h
      exact hr ⟨j, hj⟩
    · exact hr' _ h
  obtain ⟨f, D, hD, -, hfr⟩ := Canon.SlicedTangle.exists_traces_pieces T.isPath
    (Canon.SlicedTangle.StrandTrace.initial s) (fun z : Fin T.strandTrace.numPieces => z)
  obtain ⟨c, hc, hc0, -, hcD⟩ := exists_isColouring T.isPath hD (by simp)
  have hlt : ∀ x : (slicedTangleEquiv T).Point, x.2.1 < (c x.1.1).length := fun x =>
    x.2.2.trans_eq (hc.length_eq _ (by have := x.1.2; omega)).symm
  let L : (slicedTangleEquiv T).Component → Fin T.strandTrace.numPieces :=
    Quot.lift (fun x => (c x.1.1)[x.2.1]'(hlt x)) fun x y hxy => by
      have := hc.eq_of_joined _ _ hxy
      rwa [List.getElem?_eq_getElem (hlt x), List.getElem?_eq_getElem (hlt y),
        Option.some_inj] at this
  have hL : Function.Surjective L := by
    intro z
    obtain ⟨k, hk, hz⟩ : ∃ k ≤ T.slices.length, z ∈ c k := by
      rcases hfr z with ⟨j, hj⟩ | hz
      · exact ⟨0, Nat.zero_le _, hc0 ▸ List.mem_ofFn.2 ⟨j, hj⟩⟩
      · exact hcD z hz
    obtain ⟨i, hi, hz⟩ := List.mem_iff_getElem.1 hz
    exact ⟨Quot.mk _ ⟨⟨k, by omega⟩, ⟨i, hi.trans_eq (hc.length_eq k hk)⟩⟩, hz⟩
  have := Finite.of_surjective g hg
  refine ⟨Equiv.ofBijective g (hg.bijective_of_nat_card_le (Nat.card_le_card_of_surjective L hL)),
    hbot, fun j => (congrFun (List.ofFn_injective htop) j).symm⟩

/-- A sliced diagram without coupons has as many components as numbered pieces of strand. -/
theorem numComponents_slicedTangleEquiv :
    (slicedTangleEquiv T).numComponents = T.numComponents := by
  obtain ⟨e, -⟩ := exists_equiv_component T
  exact (Nat.card_congr e.symm).trans (Nat.card_fin _)

end Published3.Links.TangleComponents
