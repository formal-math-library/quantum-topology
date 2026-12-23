/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Sliced.Basic

/-!
# Slices that fit onto pieces of strands

The pieces of a sliced diagram are read off slice by slice. When the slices fit onto the pieces that
reach them from below, every place is an end of one piece, and a change of the places below changes
the pieces in the same way.

## Main definitions

* `WFoamB.SKTG.Sliced.Fits`.

## Main results

* `WFoamB.SKTG.Sliced.fits_of_isPath`: the slices of a sliced diagram fit.
* `WFoamB.SKTG.Sliced.count_places_pieces`, `WFoamB.SKTG.Sliced.pieces_map`.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*}

/-- The simple tangles `W` fit onto the pieces with the lower ends `L`. -/
inductive Fits : List Foot → List (SimpleTangle I ℕ × ℕ) → Prop
  | nil (L : List Foot) : Fits L []
  | node {P Q : List Foot} {a b c : Foot} {p q : List (TangleEnd I)} {v j : ℕ}
      {W : List (SimpleTangle I ℕ × ℕ)} (h : P.length = p.length) (hW : Fits (P ++ Q) W) :
      Fits (P ++ a :: b :: c :: Q) (((p, .inl v, q), j) :: W)
  | cap {P Q : List Foot} {a b : Foot} {p q : List (TangleEnd I)} {x : TangleEnd I} {j : ℕ}
      {W : List (SimpleTangle I ℕ × ℕ)} (h : P.length = p.length) (hab : b.2 = !a.2)
      (hW : Fits (P ++ Q) W) : Fits (P ++ a :: b :: Q) (((p, .inr (.inl x), q), j) :: W)
  | cup {P Q : List Foot} {p q : List (TangleEnd I)} {x : TangleEnd I} {j : ℕ}
      {W : List (SimpleTangle I ℕ × ℕ)} (h : P.length = p.length)
      (hW : Fits (P ++ (.inl (.over j, x.2), x.2) :: (.inl (.over j, !x.2), !x.2) :: Q) W) :
      Fits (P ++ Q) (((p, .inr (.inr (.inl x)), q), j) :: W)
  | cross {P Q : List Foot} {a b : Foot} {p q : List (TangleEnd I)} {x y : TangleEnd I}
      {o : Bool} {j : ℕ} {W : List (SimpleTangle I ℕ × ℕ)} (h : P.length = p.length)
      (ha : a.2 = x.2) (hb : b.2 = y.2)
      (hW : Fits (P ++ (.inl (pieceMark (!o) j, b.2), b.2) :: (.inl (pieceMark o j, a.2), a.2) :: Q)
        W) : Fits (P ++ a :: b :: Q) (((p, .inr (.inr (.inr (x, y, o))), q), j) :: W)

section Length

/-! Simple tangles with vertical strands on the left, above as many pieces. -/

variable {P : List Foot} {p : List (TangleEnd I)}

theorem next_of_length (h : P.length = p.length) (L : List Foot) (q : List (TangleEnd I))
    (g : ElementaryTangle I ℕ) (j : ℕ) : next (P ++ L) ((p, g, q), j) = P ++ feet j g L := by
  simp [next, ← h]

theorem pieces_of_length (h : P.length = p.length) (L : List Foot) (q : List (TangleEnd I))
    (g : ElementaryTangle I ℕ) (j : ℕ) (W : List (SimpleTangle I ℕ × ℕ)) :
    pieces (P ++ L) (((p, g, q), j) :: W) = ending j g L ++ pieces (P ++ feet j g L) W := by
  rw [pieces, next_of_length h]
  simp [← h]

theorem row_of_length (h : P.length = p.length) (L : List Foot) (q : List (TangleEnd I))
    (g : ElementaryTangle I ℕ) (j : ℕ) (W : List (SimpleTangle I ℕ × ℕ)) :
    row (P ++ L) (((p, g, q), j) :: W) = row (P ++ feet j g L) W := by
  rw [row, List.foldl_cons, next_of_length h, row]

end Length

theorem Fits.head {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)} {l : SimpleTangle I ℕ × ℕ}
    (h : Fits L (l :: W)) : Fits L [l] := by
  cases h with
  | node h _ => exact .node h (.nil _)
  | cap h hab _ => exact .cap h hab (.nil _)
  | cup h _ => exact .cup h (.nil _)
  | cross h ha hb _ => exact .cross h ha hb (.nil _)

theorem Fits.tail {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)} {l : SimpleTangle I ℕ × ℕ}
    (h : Fits L (l :: W)) : Fits (next L l) W := by
  cases h with
  | node h hW => rwa [next_of_length h]
  | cap h hab hW => rwa [next_of_length h]
  | cup h hW => rwa [next_of_length h]
  | cross h ha hb hW => rwa [next_of_length h]

/-- Pieces with the directions of a row of ends are as many as these ends. -/
theorem length_eq_of_map {L : List Foot} {s : List (TangleEnd I)}
    (h : L.map Prod.snd = s.map Prod.snd) : L.length = s.length := by
  simpa using congrArg List.length h

/-- The directions of the pieces at the lower row of ends. -/
theorem map_snd_start (s : List (TangleEnd I)) : (start s).map Prod.snd = s.map Prod.snd := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 s]
  rw [start, List.map_map, List.map_map]
  rfl

/-- The slices of a sliced diagram fit onto pieces with the right directions. -/
theorem fits_of_isPath {bot top : ℕ → List (TangleEnd I)} (hbot : ∀ v, (bot v).length = 3)
    (htop : ∀ v, top v = []) {W : List (SimpleTangle I ℕ × ℕ)} {s t : List (TangleEnd I)}
    (h : IsPath TangleEnd.flip bot top s (W.map Prod.fst) t) {L : List Foot}
    (hL : L.map Prod.snd = s.map Prod.snd) :
    Fits L W ∧ (row L W).map Prod.snd = t.map Prod.snd := by
  induction W generalizing s L with
  | nil => exact ⟨.nil L, hL.trans (congrArg _ h)⟩
  | cons l W ih =>
    obtain ⟨⟨p, g, q⟩, j⟩ := l
    obtain ⟨rfl, h⟩ := h
    simp only [Layer.dom, List.map_append, List.append_assoc] at hL
    obtain ⟨P, R, rfl, hP, hR⟩ := List.map_eq_append_iff.1 hL
    have hP' := length_eq_of_map hP
    obtain ⟨X, Q, rfl, hX, hQ⟩ := List.map_eq_append_iff.1 hR
    have key : ∀ {Y : List Foot}, Y.map Prod.snd = (g.cod TangleEnd.flip top).map Prod.snd →
        Fits (P ++ (Y ++ Q)) W ∧ (row (P ++ (Y ++ Q)) W).map Prod.snd = t.map Prod.snd :=
      fun hY => ih h (by simp [Layer.cod, hP, hY, hQ])
    rw [row_of_length hP']
    rcases g with v | x | x | ⟨x, y, o⟩
    · have hl := congrArg List.length hX
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, X = [a, b, c] :=
        List.length_eq_three.1 (by simpa [Piece.dom, hbot] using hl)
      have := key (Y := []) (by simp [Piece.cod, htop])
      exact ⟨.node hP' this.1, this.2⟩
    · obtain ⟨a, X, rfl, ha, hX⟩ := List.map_eq_cons_iff.1 hX
      obtain ⟨b, X, rfl, hb, hX⟩ := List.map_eq_cons_iff.1 hX
      obtain rfl := List.map_eq_nil_iff.1 hX
      have := key (Y := []) rfl
      exact ⟨.cap hP' (by rw [ha, hb]; exact (Bool.not_not _).symm) this.1, this.2⟩
    · obtain rfl := List.map_eq_nil_iff.1 hX
      have := key (Y := [(.inl (.over j, x.2), x.2), (.inl (.over j, !x.2), !x.2)]) rfl
      exact ⟨.cup hP' this.1, this.2⟩
    · obtain ⟨a, X, rfl, ha, hX⟩ := List.map_eq_cons_iff.1 hX
      obtain ⟨b, X, rfl, hb, hX⟩ := List.map_eq_cons_iff.1 hX
      obtain rfl := List.map_eq_nil_iff.1 hX
      have := key (Y := [(.inl (pieceMark (!o) j, b.2), b.2), (.inl (pieceMark o j, a.2), a.2)])
        (by rw [List.map_cons, List.map_cons, ha, hb]; rfl)
      exact ⟨.cross hP' ha hb this.1, this.2⟩

/-- The numbers of the vertices. -/
def nodes (W : List (SimpleTangle I ℕ × ℕ)) : List ℕ :=
  W.filterMap fun l => l.1.2.1.getLeft?

theorem nodes_inl (p q : List (TangleEnd I)) (v j : ℕ) (W : List (SimpleTangle I ℕ × ℕ)) :
    nodes (((p, .inl v, q), j) :: W) = v :: nodes W :=
  rfl

theorem nodes_inr (p q : List (TangleEnd I)) (g) (j : ℕ) (W : List (SimpleTangle I ℕ × ℕ)) :
    nodes (((p, .inr g, q), j) :: W) = nodes W :=
  rfl

/-- The places that a piece joins. -/
theorem count_places_piece (p : Port) (a : Foot) (q : Port) (Λ : List (Port × Port)) :
    (places (piece a q :: Λ)).count p = (places Λ).count p + [a.1].count p + [q].count p := by
  unfold places piece
  rw [List.flatMap_cons, List.count_append]
  split_ifs <;> simp [List.count_cons] <;> omega

variable {L : List Foot} {W : List (SimpleTangle I ℕ × ℕ)}

/-- The places that the pieces join. -/
theorem count_places_pieces (h : Fits L W) (p : Port) :
    (places (pieces L W)).count p + ((row L W).map Prod.fst).count p = (L.map Prod.fst).count p +
      ((W.flatMap coloured).flatMap fun a => [.inl (a.1, false), .inl (a.1, true)]).count p +
      ((nodes W).flatMap fun v => [.inr (.leg v 0), .inr (.leg v 1), .inr (.leg v 2)]).count p := by
  induction h with
  | nil L => simp [pieces, row, places, nodes]
  | node h _ ih =>
    rw [row_of_length h, pieces_of_length h, nodes_inl]
    simp only [ending, feet, List.cons_append, List.nil_append, count_places_piece]
    simp [coloured, List.count_cons] at ih ⊢
    omega
  | cap h _ _ ih =>
    rw [row_of_length h, pieces_of_length h, nodes_inr]
    simp only [ending, feet, List.cons_append, List.nil_append, count_places_piece]
    simp [coloured, List.count_cons] at ih ⊢
    omega
  | @cup P Q p q x j W h _ ih =>
    rw [row_of_length h, pieces_of_length h, nodes_inr]
    simp only [ending, feet, coloured, List.cons_append, List.nil_append, List.flatMap_cons,
      List.map_append, List.map_cons, List.count_append, List.count_cons] at ih ⊢
    rcases x with ⟨x, - | -⟩ <;> simp only [Bool.not_true, Bool.not_false] at ih ⊢ <;> omega
  | @cross P Q a b p q x y o j W h ha hb _ ih =>
    rw [row_of_length h, pieces_of_length h, nodes_inr]
    simp only [ending, feet, List.cons_append, List.nil_append, count_places_piece]
    simp only [coloured, List.flatMap_cons, List.cons_append, List.nil_append, List.map_append,
      List.map_cons, List.count_append, List.count_cons, List.count_nil] at ih ⊢
    obtain ⟨a, - | -⟩ := a <;> obtain ⟨b, - | -⟩ := b <;>
      simp only [Bool.not_true, Bool.not_false] at ih ⊢ <;> omega

/-- A piece read from its other end. -/
theorem piece_not (p q : Port) (d : Bool) : piece (p, !d) q = piece (q, d) p := by
  cases d <;> rfl

theorem map_piece (φ : Port → Port) (a : Foot) (q : Port) :
    Prod.map φ φ (piece a q) = piece (Prod.map φ id a) (φ q) := by
  obtain ⟨a, - | -⟩ := a <;> rfl

/-- A change of the places below changes the pieces above in the same way. -/
theorem pieces_map {φ : Port → Port} (h : Fits L W) (h₀ : ∀ e, φ (.inr e) = .inr e)
    (h₁ : ∀ a ∈ W.flatMap coloured, ∀ b, φ (.inl (a.1, b)) = .inl (a.1, b)) :
    row (L.map (Prod.map φ id)) W = (row L W).map (Prod.map φ id) ∧
      pieces (L.map (Prod.map φ id)) W = (pieces L W).map (Prod.map φ φ) := by
  induction h with
  | nil L => exact ⟨rfl, rfl⟩
  | node h _ ih =>
    have h' := (List.length_map (Prod.map φ id)).trans h
    rw [List.flatMap_cons, List.forall_mem_append] at h₁
    rw [List.map_append, row_of_length h', pieces_of_length h', row_of_length h, pieces_of_length h]
    simp only [List.map_cons, List.map_append, ending, feet, map_piece, h₀, List.map_nil] at ih ⊢
    exact ⟨(ih h₁.2).1, by rw [(ih h₁.2).2]⟩
  | cap h _ _ ih =>
    have h' := (List.length_map (Prod.map φ id)).trans h
    rw [List.flatMap_cons, List.forall_mem_append] at h₁
    rw [List.map_append, row_of_length h', pieces_of_length h', row_of_length h, pieces_of_length h]
    simp only [List.map_cons, List.map_append, ending, feet, map_piece, List.map_nil,
      Prod.map_fst] at ih ⊢
    exact ⟨(ih h₁.2).1, by rw [(ih h₁.2).2]⟩
  | cup h _ ih =>
    have h' := (List.length_map (Prod.map φ id)).trans h
    rw [List.flatMap_cons, List.forall_mem_append] at h₁
    have h₂ := h₁.1 _ List.mem_cons_self
    rw [List.map_append, row_of_length h', pieces_of_length h', row_of_length h, pieces_of_length h]
    simp only [List.map_cons, List.map_append, ending, feet, Prod.map_apply, h₂, id] at ih ⊢
    exact ih h₁.2
  | cross h _ _ _ ih =>
    have h' := (List.length_map (Prod.map φ id)).trans h
    rw [List.flatMap_cons, List.forall_mem_append] at h₁
    have h₂ := h₁.1 _ List.mem_cons_self
    have h₃ := h₁.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.map_append, row_of_length h', pieces_of_length h', row_of_length h, pieces_of_length h]
    simp only [List.map_cons, List.map_append, ending, feet, Prod.map_apply, h₂, h₃, id, map_piece,
      List.map_nil, Prod.map_snd] at ih ⊢
    exact ⟨(ih h₁.2).1, by rw [(ih h₁.2).2]⟩

end WFoamB.SKTG.Sliced
