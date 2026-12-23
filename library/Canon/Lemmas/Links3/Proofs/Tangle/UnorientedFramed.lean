/-
Unoriented framed tangles drawn by slices and by rows: the two categories agree.
-/
import Canon.Lemmas.BMW.TangleEval.Invariance
import Canon.Lemmas.Diagram.StripTangleMoves
import Canon.Lemmas.Links3.Proofs.Tangle.UnorientedTuraev
import Canon.Lemmas.Links3.Tangle.WhitneyTrick
import Canon.Published3.Tangle.UnorientedFramedTangle
import Mathlib.CategoryTheory.Category.Cat

/-!
# Unoriented framed tangles by slices and by rows

The proofs draw an unoriented framed tangle by slices, each with one crossing, minimum or maximum.
The official diagrams `Published3.UnorientedSlicedTangle` are words of rows, in which crossings,
extrema and vertical strands stand side by side.  The two lists of framed Turaev moves differ: the
framed first move of slices carries a curl to the other side of its strand, that of rows removes two
opposite curls, and slices have moves of a strand across a maximum and a minimum where rows have one
of a crossing across a maximum.  They identify the same diagrams.

## Main results

All names are in the namespace `Published3.Links.FramedTangle`.

* `simpleEnds_row`: a slice and its row have the same numbers of ends.
* `ofSliced_comp`: diagrams are stacked in the same way.
* `equivalent_iff_framedSetoid`: the moves of slices and of rows give the same isotopies.
* `tangleEquiv`, `tangleEquiv_comp`: the framed tangles and their composites agree.
* `categoryIso`: the two categories of framed tangles are isomorphic.
-/

namespace Published3.Links.FramedTangle

open Canon Diagram Diagram.Sliced Relation TangleEval UnorientedSliced UnorientedSlicedTangle

variable {n m k a b l r : ℕ}

/-! ### The diagrams -/

/-- The official piece of an elementary unoriented tangle. -/
def elementary : UnorientedGenerator → Elementary
  | .crossing true => .crossPos
  | .crossing false => .crossNeg
  | .cup => .min
  | .cap => .max

/-- The row of a slice: its elementary tangle between vertical strands. -/
def row (x : UnorientedSlice) : List Elementary := pad x.left x.right [elementary x.gen]

/-- The rows of a word of slices, from the top down. -/
def rows (w : List UnorientedSlice) : List (List Elementary) := (w.map row).reverse

/-- **The ends of a slice**: the number of ends of a slice on its bottom line, and on its top line,
is the number of ends of its row there. -/
theorem simpleEnds_row (x : UnorientedSlice) :
    simpleEnds (row x) false = x.src ∧ simpleEnds (row x) true = x.tgt := by
  obtain ⟨i, (_ | _) | _ | _, j⟩ := x <;> simp only [row, ends_pad] <;>
    simp [elementary, simpleEnds, Elementary.ends, UnorientedSlice.src, UnorientedSlice.tgt,
      UnorientedGenerator.src, UnorientedGenerator.tgt, add_assoc]

/-- The rows of two words, one above the other. -/
theorem rows_append (w w' : List UnorientedSlice) : rows (w ++ w') = rows w' ++ rows w := by
  simp [rows]

/-- Further vertical strands beside the slices are vertical strands beside the rows. -/
theorem rows_map_whisker (w : List UnorientedSlice) (l r : ℕ) :
    rows (w.map (·.whisker l r)) = (rows w).map (pad l r) := by
  simp [rows, row, UnorientedSlice.whisker, Function.comp_def, pad_pad]

/-- The rows of a diagram form an official diagram. -/
theorem isSliced_rows {w : List UnorientedSlice} (h : IsPath n w m) : IsSliced (rows w) n m := by
  induction w generalizing n with
  | nil => exact h
  | cons x w ih =>
    rw [rows, List.map_cons, List.reverse_cons]
    exact isSliced_stack (ih h.2) ⟨(simpleEnds_row x).2, h.1.symm.trans (simpleEnds_row x).1.symm⟩

/-- The official diagram of a sliced diagram. -/
def ofSliced (d : Canon.UnorientedSlicedTangle n m) : Published3.UnorientedSlicedTangle n m :=
  ⟨rows d.slices, isSliced_rows d.isPath⟩

/-- **Stacking of diagrams**: the official diagram of a product is the official product. -/
theorem ofSliced_comp (d : Canon.UnorientedSlicedTangle n m)
    (e : Canon.UnorientedSlicedTangle m k) :
    ofSliced (d.comp e) = (ofSliced d).comp (ofSliced e) :=
  Subtype.ext (rows_append _ _)

/-! ### Words that present the same framed tangle -/

/-- The words `A` and `B` are diagrams with `n` ends below and `m` above of one framed tangle. -/
def SameFramed (n m : ℕ) (A B : List (List Elementary)) : Prop :=
  ∃ (hA : IsSliced A n m) (hB : IsSliced B n m), (framedSetoid n m).r ⟨A, hA⟩ ⟨B, hB⟩

namespace SameFramed

variable {A B C A' B' U V : List (List Elementary)}

/-- Every diagram presents the same framed tangle as itself. -/
theorem refl (h : IsSliced A n m) : SameFramed n m A A := ⟨h, h, .refl _⟩

/-- The relation is symmetric. -/
theorem symm : SameFramed n m A B → SameFramed n m B A := fun ⟨h, h', e⟩ => ⟨h', h, .symm _ _ e⟩

/-- The relation is transitive. -/
theorem trans : SameFramed n m A B → SameFramed n m B C → SameFramed n m A C :=
  fun ⟨h, _, e⟩ ⟨_, h', e'⟩ => ⟨h, h', .trans _ _ _ e e'⟩

/-- The relation is kept between further rows and between further vertical strands. -/
theorem context (h : SameFramed a b A B) (hU : IsSliced U (l + b + r) m)
    (hV : IsSliced V n (l + a + r)) :
    SameFramed n m (U ++ A.map (pad l r) ++ V) (U ++ B.map (pad l r) ++ V) := by
  have hp : ∀ D : Published3.UnorientedSlicedTangle a b,
      IsSliced (U ++ D.1.map (pad l r) ++ V) n m := fun D =>
    isSliced_stack (isSliced_stack hU (isSliced_padded D.2 l r)) hV
  obtain ⟨hA, hB, e⟩ := h
  refine ⟨hp ⟨A, hA⟩, hp ⟨B, hB⟩, ?_⟩
  suffices ∀ D E : Published3.UnorientedSlicedTangle a b, (framedSetoid a b).r D E →
      (framedSetoid n m).r ⟨_, hp D⟩ ⟨_, hp E⟩ from this _ _ e
  intro D E e
  induction e with
  | rel x y h =>
    obtain ⟨u, v, L, R, i, j, hm, hx, hy⟩ := h
    refine .rel _ _ ⟨U ++ u.map (pad l r), v.map (pad l r) ++ V, L, R, l + i, j + r, hm, ?_, ?_⟩ <;>
    simp [hx, hy, Function.comp_def, pad_pad]
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Two diagrams may be changed one above the other. -/
theorem append (h : SameFramed k m A A') (h' : SameFramed n k B B') :
    SameFramed n m (A ++ B) (A' ++ B') := by
  have e : ∀ w : List (List Elementary), w.map (pad 0 0) = w := fun w => by
    rw [show pad 0 0 = fun s => s from funext pad_zero_zero, List.map_id']
  obtain ⟨hA, hA', -⟩ := id h
  obtain ⟨hB, hB', -⟩ := id h'
  have h₁ := h.context (l := 0) (r := 0) (U := []) (V := B) (n := n) (m := m)
    (by simp [IsSliced]) (by simpa using hB)
  have h₂ := h'.context (l := 0) (r := 0) (U := A') (V := []) (n := n) (m := m)
    (by simpa using hA') (by simp [IsSliced])
  simp only [e, List.nil_append, List.append_nil] at h₁ h₂
  exact h₁.trans h₂

/-- A move between the rows `U` and `V`, with `l` vertical strands on the left and `r` on the right.
-/
theorem move (hm : IsFramedMove A B) (U V : List (List Elementary)) (l r : ℕ)
    (h : IsSliced (U ++ A.map (pad l r) ++ V) n m := by decide)
    (h' : IsSliced (U ++ B.map (pad l r) ++ V) n m := by decide) :
    SameFramed n m (U ++ A.map (pad l r) ++ V) (U ++ B.map (pad l r) ++ V) :=
  ⟨h, h', .rel _ _ ⟨U, V, A, B, l, r, hm, rfl, rfl⟩⟩

/-- A move that leads to a row of `k` vertical strands: the row may be left out. -/
theorem remove (hm : IsFramedMove A [.replicate k .id]) (U V : List (List Elementary)) (l r : ℕ)
    (h : IsSliced (U ++ A.map (pad l r) ++ V) n m := by decide)
    (h' : IsSliced (U ++ [List.replicate k Elementary.id].map (pad l r) ++ V) n m := by decide)
    (h'' : IsSliced (U ++ V) n m := by decide) :
    SameFramed n m (U ++ A.map (pad l r) ++ V) (U ++ V) := by
  refine (move hm U V l r h h').trans ⟨h', h'', .rel _ _ ⟨U, V, [[]], [], l + k, r,
    .inr (.inl (by decide)), ?_, by simp⟩⟩
  simp only [List.map_cons, List.map_nil, pad, List.replicate_add, List.append_nil]

/-- Two rows on different strands may exchange their heights. -/
theorem exchange (U : List (List Elementary)) (s t : List Elementary) (V : List (List Elementary))
    (h : IsSliced (U ++ [s ++ t] ++ V) n m := by decide) :
    SameFramed n m
      (U ++ [s ++ .replicate (simpleEnds t true) .id, .replicate (simpleEnds s false) .id ++ t] ++
        V)
      (U ++ [.replicate (simpleEnds s true) .id ++ t, s ++ .replicate (simpleEnds t false) .id] ++
        V) := by
  have e : ∀ w : List (List Elementary), w.map (pad 0 0) = w := fun w => by
    rw [show pad 0 0 = fun s => s from funext pad_zero_zero, List.map_id']
  obtain ⟨i, hU, hV⟩ := isSliced_append.1 h
  obtain ⟨j, hj, hs⟩ := isSliced_append.1 hU
  have key : ∀ B, IsFramedMove [s ++ t] B → IsSliced B i j →
      SameFramed n m (U ++ [s ++ t] ++ V) (U ++ B ++ V) := fun B hB hB' =>
    ⟨h, isSliced_stack (isSliced_stack hj hB') hV,
      .rel _ _ ⟨U, V, _, B, 0, 0, hB, by rw [e], by rw [e]⟩⟩
  have h₁ : simpleEnds s true + simpleEnds t true = j := (simpleEnds_append' ..).symm.trans hs.1
  have h₂ : i = simpleEnds s false + simpleEnds t false := hs.2.trans (simpleEnds_append' ..)
  refine (key _ (.inr (.inr ⟨s, t, rfl, .inl rfl⟩)) ?_).symm.trans
    (key _ (.inr (.inr ⟨s, t, rfl, .inr rfl⟩)) ?_) <;>
  simp only [IsSliced, simpleEnds_append', simpleEnds_replicate, h₁, h₂, true_and]

/-- A crossing under the left leg of a minimum becomes the opposite crossing under its right leg. -/
theorem cupSlide : SameFramed 1 3 [[.crossPos, .id], [.id, .min]] [[.id, .crossNeg], [.min, .id]] ∧
    SameFramed 1 3 [[.crossNeg, .id], [.id, .min]] [[.id, .crossPos], [.min, .id]] := by
  constructor
  · exact (remove (.inr WhitneyTrick.zigzag') [] [[.crossPos, .id], [.id, .min]] 0 2).symm.trans <|
      (exchange [[.id, .max, .id, .id]] [.min] [.crossPos, .id] [[.id, .min]]).trans <|
      (exchange [[.id, .max, .id, .id], [.id, .id, .crossPos, .id]] [.min, .id] [.min] []).trans <|
      (move (.inr WhitneyTrick.turn') [] [[.id, .id, .id, .min], [.min, .id]] 1 1).symm.trans <|
      (exchange [[.id, .id, .max, .id]] [.id, .crossNeg] [.min] [[.min, .id]]).trans <|
      remove (.inr WhitneyTrick.zigzag) [] [[.id, .crossNeg], [.min, .id]] 2 0
  · exact (remove (.inr WhitneyTrick.zigzag') [] [[.crossNeg, .id], [.id, .min]] 0 2).symm.trans <|
      (exchange [[.id, .max, .id, .id]] [.min] [.crossNeg, .id] [[.id, .min]]).trans <|
      (exchange [[.id, .max, .id, .id], [.id, .id, .crossNeg, .id]] [.min, .id] [.min] []).trans <|
      (move (.inr WhitneyTrick.turn) [] [[.id, .id, .id, .min], [.min, .id]] 1 1).symm.trans <|
      (exchange [[.id, .id, .max, .id]] [.id, .crossPos] [.min] [[.min, .id]]).trans <|
      remove (.inr WhitneyTrick.zigzag) [] [[.id, .crossPos], [.min, .id]] 2 0

/-- Diagrams that are regularly isotopic present the same framed tangle. -/
theorem of_stripTangle {hA : IsSliced A n n} {hB : IsSliced B n n}
    (h : StripTangle.mk A hA = StripTangle.mk B hB) : SameFramed n n A B := by
  suffices ∀ D E : {w : List (List Elementary) // IsSliced w n n}, (regularSetoid n).r D E →
      (framedSetoid n n).r D E from ⟨hA, hB, this _ _ (Quotient.exact h)⟩
  intro D E h
  induction h with
  | rel x y h =>
    obtain ⟨u, v, L, R, l, r, hm, hx, hy⟩ := h
    exact .rel _ _ ⟨u, v, L, R, l, r, .inr hm, hx, hy⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A curl on the right of a strand becomes the curl with the same crossing on its left. -/
theorem curlSide : SameFramed 1 1 (curl .crossPos) [[.max, .id], [.id, .crossPos], [.min, .id]] ∧
    SameFramed 1 1 (curl .crossNeg) [[.max, .id], [.id, .crossNeg], [.min, .id]] := by
  have key : ∀ {X Y Z : List (List Elementary)}, SameFramed 1 1 (X ++ Y) [] →
      SameFramed 1 1 (Y ++ Z) [] → IsSliced X 1 1 → IsSliced Z 1 1 → SameFramed 1 1 X Z :=
    fun {X Y Z} h h' hX hZ => by
      have h₁ := (SameFramed.refl hX).append h'
      have h₂ := h.append (.refl hZ)
      rw [List.append_nil, ← List.append_assoc] at h₁
      exact h₁.symm.trans h₂
  exact ⟨key (remove (k := 1) (.inl ⟨rfl, .inl rfl⟩) [] [] 0 0)
      (of_stripTangle (hB := rfl) WhitneyTrick.mk_curl_crossNeg) (by decide) (by decide),
    key (remove (k := 1) (.inl ⟨rfl, .inr rfl⟩) [] [] 0 0)
      (of_stripTangle (hB := rfl) WhitneyTrick.mk_curl_crossPos) (by decide) (by decide)⟩

end SameFramed

open SameFramed in
/-- A framed Turaev move of slices does not change the framed tangle of the rows. -/
theorem sameFramed_of_move {w w' : List UnorientedSlice} (hm : UnorientedSlicedTangle.Move w w') :
    w ≠ [] ∧ ∃ a b, IsPath a w b ∧ SameFramed a b (rows w) (rows w') := by
  rcases move_iff.1 hm with ⟨g, h, j, rfl, rfl⟩ | ⟨o, rfl, rfl⟩ | ⟨o, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨o, rfl, rfl⟩ | ⟨o, rfl, rfl⟩
  · have e : ∀ g, simpleEnds [elementary g] false = g.src ∧
        simpleEnds [elementary g] true = g.tgt := fun g => by
      rcases g with (_ | _) | _ | _ <;> exact ⟨rfl, rfl⟩
    have h₁ := exchange (n := g.src + j + h.src) (m := g.tgt + j + h.tgt) []
      (pad 0 j [elementary g]) [elementary h] [] (by
        simp only [List.nil_append, List.append_nil, IsSliced, simpleEnds_append', ends_pad, e,
          Nat.zero_add, true_and])
    refine ⟨by simp, g.src + j + h.src, g.tgt + j + h.tgt, ?_, ?_⟩
    · simp only [IsPath, UnorientedSlice.src, UnorientedSlice.tgt]
      omega
    · simp only [ends_pad, e, Nat.zero_add] at h₁
      convert h₁.symm using 1 <;> simp [rows, row, pad]
  · refine ⟨by simp, 1, 1, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    cases o
    exacts [curlSide.2, curlSide.1]
  · refine ⟨by simp, 2, 2, ⟨rfl, rfl, rfl⟩, ?_⟩
    cases o
    exacts [remove (.inr WhitneyTrick.second) [] [] 0 0,
      remove (.inr WhitneyTrick.second') [] [] 0 0]
  · exact ⟨by simp, 3, 3, ⟨rfl, rfl, rfl, rfl⟩, move (.inr WhitneyTrick.third) [] [] 0 0⟩
  · exact ⟨by simp, 1, 1, ⟨rfl, rfl, rfl⟩, remove (.inr WhitneyTrick.zigzag) [] [] 0 0⟩
  · exact ⟨by simp, 1, 1, ⟨rfl, rfl, rfl⟩, remove (.inr WhitneyTrick.zigzag') [] [] 0 0⟩
  · refine ⟨by simp, 1, 3, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    cases o
    · exact (SameFramed.append (A := [[.id, .crossNeg]]) (.refl ⟨rfl, rfl⟩) cupSlide.2).trans
        (remove (.inr WhitneyTrick.second') [] [[.min, .id]] 1 0)
    · exact (SameFramed.append (A := [[.id, .crossPos]]) (.refl ⟨rfl, rfl⟩) cupSlide.1).trans
        (remove (.inr WhitneyTrick.second) [] [[.min, .id]] 1 0)
  · refine ⟨by simp, 3, 1, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    cases o
    · exact (move (.inr WhitneyTrick.turn) [] [[.crossNeg, .id]] 0 0).symm.trans
        (remove (.inr WhitneyTrick.second) [[.id, .max]] [] 0 1)
    · exact (move (.inr WhitneyTrick.turn') [] [[.crossPos, .id]] 0 0).symm.trans
        (remove (.inr WhitneyTrick.second') [[.id, .max]] [] 0 1)

/-- **Isotopic diagrams** of slices present the same framed tangle by rows. -/
theorem framedSetoid_of_equivalent {d d' : Canon.UnorientedSlicedTangle n m}
    (h : d.Equivalent d') : (framedSetoid n m).r (ofSliced d) (ofSliced d') := by
  induction h with
  | rel x y h =>
    obtain ⟨B, C, w, w', l, r, hm, hx, hy⟩ := h
    obtain ⟨hne, a, b, hw, hs⟩ := sameFramed_of_move hm
    obtain ⟨i, hi, hp⟩ := isPath_append_iff.1 (hx ▸ x.isPath)
    obtain ⟨j, hj, hp⟩ := isPath_append_iff.1 hp
    have hwl := isPath_whisker hw l r
    obtain rfl : i = l + (a + r) := by
      cases w with
      | nil => exact absurd rfl hne
      | cons x w => exact hj.1.symm.trans hwl.1
    obtain rfl : j = l + (b + r) := isPath_unique hj hwl
    obtain ⟨h₁, h₂, e⟩ := hs.context (by rw [add_assoc]; exact isSliced_rows hp)
      (by rw [add_assoc]; exact isSliced_rows hi)
    convert e
    all_goals simp only [ofSliced, hx, hy, rows_append, rows_map_whisker]
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-! ### From rows to slices -/

/-- The piece of a diagram by rows with the same picture. -/
def diagramPiece : Elementary → DiagramPiece 0
  | .id => .inl .vertical
  | .crossPos => .inl .positive
  | .crossNeg => .inl .negative
  | .min => .inl .localMin
  | .max => .inl .localMax

/-- The slices of an official diagram, one for each piece that is not a vertical strand. -/
def slices (w : List (List Elementary)) : List UnorientedSlice := word (w.map (.map diagramPiece))

/-- The numbers of ends of a row. -/
theorem rowEnds_map_diagramPiece (s : List Elementary) :
    rowTop (s.map diagramPiece) = simpleEnds s true ∧
      rowBottom (s.map diagramPiece) = simpleEnds s false := by
  have h : ∀ e, (diagramPiece e).arity = (e.ends true, e.ends false) := by
    rintro (_ | _ | _ | _ | _) <;> rfl
  simp [rowTop, rowBottom, simpleEnds, Function.comp_def, h]

/-- Words of rows that fit together, in both forms. -/
theorem fits_map_diagramPiece {w : List (List Elementary)} :
    Fits n (w.map (.map diagramPiece)) m ↔ IsSliced w n m := by
  induction w generalizing m with
  | nil => rfl
  | cons s w ih =>
    rw [List.map_cons, Fits, ih, (rowEnds_map_diagramPiece s).1, (rowEnds_map_diagramPiece s).2,
      IsSliced]

/-- The slices of an official diagram form a diagram. -/
theorem isPath_slices {w : List (List Elementary)} (h : IsSliced w n m) : IsPath n (slices w) m :=
  isPath_word (fits_map_diagramPiece.2 h)

/-- The slices of two diagrams, one above the other. -/
theorem slices_append (v w : List (List Elementary)) : slices (v ++ w) = slices w ++ slices v := by
  rw [slices, List.map_append, word_append]
  rfl

/-- Further vertical strands beside the rows are vertical strands beside the slices. -/
theorem slices_map_pad (w : List (List Elementary)) (l r : ℕ) :
    slices (w.map (pad l r)) = (slices w).map (·.whisker l r) := by
  rw [slices, slices, ← word_whisker, DiagramPiece.whisker, List.map_map, List.map_map]
  simp [Function.comp_def, pad, diagramPiece]

/-- The slices of the rows of slices are these slices. -/
theorem slices_rows (w : List UnorientedSlice) : slices (rows w) = w := by
  have h : ∀ g, diagramPiece (elementary g) = .inl (fundamental g) := by
    rintro ((_ | _) | _ | _) <;> rfl
  have h' : ∀ x, (row x).map diagramPiece = UnorientedSliced.row x := fun x => by
    simp [row, pad, UnorientedSliced.row, h, show diagramPiece .id = .inl .vertical from rfl]
  conv_rhs => rw [← word_rows w]
  rw [slices, rows, UnorientedSliced.rows, List.map_reverse, List.map_map]
  exact congrArg (fun w => word w.reverse) (List.map_congr_left fun x _ => h' x)

/-- The rows of the slices of a diagram present the same framed tangle as the diagram. -/
theorem sameFramed_slices {w : List (List Elementary)} (h : IsSliced w n m) :
    SameFramed n m (rows (slices w)) w := by
  have single : ∀ s : List Elementary,
      SameFramed (simpleEnds s false) (simpleEnds s true) (rows (slices [s])) [s] := by
    intro s
    induction s with
    | nil => exact ⟨rfl, ⟨rfl, rfl⟩, .symm _ _ (.rel _ _ ⟨[], [], [[]], [], 0, 0,
        .inr (.inl (by decide)), by simp [pad], rfl⟩)⟩
    | cons e s ih =>
      have hs : slices [e :: s] = ((generator (diagramPiece e)).map
          (⟨0, ·, simpleEnds s false⟩)).toList ++ (slices [s]).map (·.whisker (e.ends true) 0) := by
        have ha : (diagramPiece e).arity.1 = e.ends true := by
          rcases e with _ | _ | _ | _ | _ <;> rfl
        simp [slices, word, rowWord, (rowEnds_map_diagramPiece s).2, ha]
      have hc : ∀ c, simpleEnds (e :: s) c = e.ends c + simpleEnds s c := simpleEnds_cons e s
      have he : IsSliced [e :: .replicate (simpleEnds s false) .id] (simpleEnds (e :: s) false)
          (e.ends true + simpleEnds s false) := by
        simp only [IsSliced, simpleEnds_cons, simpleEnds_replicate, true_and]
      have h₀ : SameFramed (simpleEnds (e :: s) false) (e.ends true + simpleEnds s false)
          (rows ((generator (diagramPiece e)).map (⟨0, ·, simpleEnds s false⟩)).toList)
          [e :: .replicate (simpleEnds s false) .id] := by
        rcases e with _ | _ | _ | _ | _
        rotate_left
        iterate 4 exact .refl he
        exact ⟨hc false, he, .symm _ _ (.rel _ _ ⟨[], [], [[]], [], 0, 1 + simpleEnds s false,
          .inr (.inl (by decide)), by simp [pad, Nat.add_comm 1, List.replicate_succ], rfl⟩)⟩
      have h₁ := ih.context (l := e.ends true) (r := 0) (U := []) (V := []) rfl rfl
      simp only [List.nil_append, List.append_nil, List.map_cons, List.map_nil, Nat.add_zero] at h₁
      rw [hs, rows_append, rows_map_whisker]
      have h₂ := h₁.append h₀
      rw [← hc true] at h₂
      obtain ⟨-, hB, -⟩ := id h₂
      exact h₂.trans (.symm ⟨⟨rfl, rfl⟩, hB, .rel _ _ ⟨[], [], _, _, 0, 0,
        .inr (.inr ⟨[e], s, rfl, .inr rfl⟩), by simp [pad], by simp [pad, simpleEnds]⟩⟩)
  induction w generalizing m with
  | nil => exact .refl h
  | cons s w ih =>
    rw [← List.singleton_append, slices_append, rows_append]
    exact (h.1 ▸ single s).append (ih h.2)

/-- Moves of rows that can be made on the slices can also be made there inside a diagram. -/
theorem derivable_slices_context {L R u v : List (List Elementary)}
    (h : slices L = slices R ∨ L ≠ [] ∧ ∃ a b, IsSliced L a b ∧
      Derivable UnorientedSlicedTangle.Move a b (slices L) (slices R))
    (hw : IsSliced (u ++ L.map (pad l r) ++ v) n m) :
    Derivable UnorientedSlicedTangle.Move n m (slices (u ++ L.map (pad l r) ++ v))
      (slices (u ++ R.map (pad l r) ++ v)) := by
  have hp := isPath_slices hw
  simp only [slices_append, slices_map_pad] at hp ⊢
  rcases h with h | ⟨hne, a, b, hL, hD⟩
  · rw [h] at hp ⊢
    exact .refl hp
  · obtain ⟨i, hu, hv⟩ := isSliced_append.1 hw
    obtain ⟨j, hj, hu⟩ := isSliced_append.1 hu
    obtain ⟨rfl, rfl⟩ := isSliced_unique (by simpa using hne) hu (isSliced_padded hL l r)
    have := hD.context (isPath_slices (add_assoc l a r ▸ hv))
      (isPath_slices (add_assoc l b r ▸ hj))
    exact this

/-- A move of regular isotopy of rows does not change the framed tangle of the slices. -/
theorem derivable_of_regular {L R : List (List Elementary)} (hm : IsLocalRegularMove L R) :
    slices L = slices R ∨ L ≠ [] ∧ ∃ a b, IsSliced L a b ∧
      Derivable UnorientedSlicedTangle.Move a b (slices L) (slices R) := by
  have key : ∀ {L R : List (List Elementary)},
      DiagramPiece.Move (L.map (.map diagramPiece)) (R.map (.map diagramPiece)) →
      slices L = slices R ∨ L ≠ [] ∧ ∃ a b, IsSliced L a b ∧
        Derivable UnorientedSlicedTangle.Move a b (slices L) (slices R) := fun h => by
    simpa only [fits_map_diagramPiece, ne_eq, List.map_eq_nil_iff, slices] using
      derivable_of_turaev h
  have flip : ∀ {L R : List (List Elementary)} {a b : ℕ}, L ≠ [] → IsSliced L a b → R ≠ [] →
      IsSliced R a b → DiagramPiece.Move (R.map (.map diagramPiece)) (L.map (.map diagramPiece)) →
      slices L = slices R ∨ L ≠ [] ∧ ∃ a b, IsSliced L a b ∧
        Derivable UnorientedSlicedTangle.Move a b (slices L) (slices R) := fun hL hL' hR hR' h => by
    rcases key h with h | ⟨-, c, d, h, hD⟩
    · exact .inl h.symm
    · obtain ⟨rfl, rfl⟩ := isSliced_unique hR hR' h
      exact .inr ⟨hL, _, _, hL', hD.symm⟩
  have hv : ∀ k, (List.replicate k Elementary.id).map diagramPiece =
    .replicate k (.inl .vertical) := fun k => List.map_replicate
  rcases hm with hm | ⟨s, t, rfl, rfl | rfl⟩
  · simp only [regularMoves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl rfl, key (.reidemeister2 true), key (.reidemeister2 false),
      key (.reidemeister3 true), key .zigzag, key .zigzag',
      flip (a := 3) (b := 1) (by simp) (by decide) (by simp) (by decide) (.capSlide false),
      flip (a := 3) (b := 1) (by simp) (by decide) (by simp) (by decide) (.capSlide true)]
  · refine key ?_
    simp only [List.map_cons, List.map_nil, List.map_append, hv, ← (rowEnds_map_diagramPiece _).1,
      ← (rowEnds_map_diagramPiece _).2]
    exact .interchange ..
  · refine key ?_
    simp only [List.map_cons, List.map_nil, List.map_append, hv, ← (rowEnds_map_diagramPiece _).1,
      ← (rowEnds_map_diagramPiece _).2]
    exact .interchange' ..

/-- A framed Turaev move of rows does not change the framed tangle of the slices. -/
theorem derivable_of_framed {L R : List (List Elementary)} (hm : IsFramedMove L R) :
    slices L = slices R ∨ L ≠ [] ∧ ∃ a b, IsSliced L a b ∧
      Derivable UnorientedSlicedTangle.Move a b (slices L) (slices R) := by
  have strip : ∀ {A B : List (List Elementary)} {hA : IsSliced A 1 1} {hB : IsSliced B 1 1},
      StripTangle.mk A hA = StripTangle.mk B hB →
      Derivable UnorientedSlicedTangle.Move 1 1 (slices A) (slices B) := by
    intro A B hA hB h
    suffices ∀ D E : {w : List (List Elementary) // IsSliced w 1 1}, (regularSetoid 1).r D E →
        Derivable UnorientedSlicedTangle.Move 1 1 (slices D.1) (slices E.1) from
      this _ _ (Quotient.exact h)
    intro D E h
    induction h with
    | rel x y h =>
      obtain ⟨u, v, L, R, l, r, hm, hx, hy⟩ := h
      rw [hx, hy]
      exact derivable_slices_context (derivable_of_regular hm) (hx ▸ x.2)
    | refl x => exact .refl (isPath_slices x.2)
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  have side : ∀ o, Derivable UnorientedSlicedTangle.Move 1 1
      ([⟨1, .cup, 0⟩, ⟨0, .crossing o, 1⟩, ⟨1, .cap, 0⟩] ++
        [⟨1, .cup, 0⟩, ⟨0, .crossing !o, 1⟩, ⟨1, .cap, 0⟩])
      ([⟨0, .cup, 1⟩, ⟨1, .crossing o, 0⟩, ⟨0, .cap, 1⟩] ++
        [⟨1, .cup, 0⟩, ⟨0, .crossing !o, 1⟩, ⟨1, .cap, 0⟩]) := fun o =>
    .append (.of_rel (move_iff.2 (.inr (.inl ⟨o, rfl, rfl⟩))) ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩) (.refl ⟨rfl, rfl, rfl, rfl⟩)
  rcases hm with ⟨rfl, rfl | rfl⟩ | hm
  · exact .inr ⟨by simp [curl], 1, 1, by decide,
      (side false).trans (strip (B := []) (hB := rfl) WhitneyTrick.mk_curl_crossPos)⟩
  · exact .inr ⟨by simp [curl], 1, 1, by decide,
      (side true).trans (strip (B := []) (hB := rfl) WhitneyTrick.mk_curl_crossNeg)⟩
  · exact derivable_of_regular hm

/-- Official diagrams of the same framed tangle have isotopic slices. -/
theorem equivalent_of_framedSetoid {D E : Published3.UnorientedSlicedTangle n m}
    (h : (framedSetoid n m).r D E) :
    Canon.UnorientedSlicedTangle.Equivalent ⟨slices D.1, isPath_slices D.2⟩
      ⟨slices E.1, isPath_slices E.2⟩ := by
  induction h with
  | rel x y h =>
    obtain ⟨u, v, L, R, l, r, hm, hx, hy⟩ := h
    obtain ⟨h₁, h₂, e⟩ := derivable_slices_context (derivable_of_framed hm) (hx ▸ x.2)
    simp only [hx, hy]
    exact e
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **Isotopy of unoriented framed tangles**: the framed Turaev moves of slices and the official
framed Turaev moves of rows identify the same diagrams. -/
theorem equivalent_iff_framedSetoid {d d' : Canon.UnorientedSlicedTangle n m} :
    d.Equivalent d' ↔ (framedSetoid n m).r (ofSliced d) (ofSliced d') := by
  refine ⟨framedSetoid_of_equivalent, fun h => ?_⟩
  simpa only [ofSliced, slices_rows] using equivalent_of_framedSetoid h

/-! ### The categories -/

/-- The framed tangles given by slices are the official framed tangles. -/
def tangleEquiv (n m : ℕ) : UnorientedFramedTangleClass n m ≃ UnorientedFramedTangle n m where
  toFun := Quotient.map ofSliced fun _ _ => framedSetoid_of_equivalent
  invFun := Quotient.map (fun D => ⟨slices D.1, isPath_slices D.2⟩) fun _ _ =>
    equivalent_of_framedSetoid
  left_inv x := Quotient.inductionOn x fun d =>
    congrArg (Quotient.mk _) (UnorientedSlicedTangle.ext (slices_rows d.slices))
  right_inv x := Quotient.inductionOn x fun D =>
    Quotient.sound (let ⟨_, _, h⟩ := sameFramed_slices D.2; h)

/-- **Composition of framed tangles**: the two composites agree. -/
theorem tangleEquiv_comp (x : UnorientedFramedTangleClass n m)
    (y : UnorientedFramedTangleClass m k) :
    tangleEquiv n k (x.comp y) = (tangleEquiv n m x).comp (tangleEquiv m k y) :=
  Quotient.inductionOn₂ x y fun d e => congrArg (Quotient.mk _) (ofSliced_comp d e)

/-- The slices of a composite of official framed tangles are composed. -/
theorem tangleEquiv_symm_comp (x : UnorientedFramedTangle n m) (y : UnorientedFramedTangle m k) :
    (tangleEquiv n k).symm (x.comp y) =
      ((tangleEquiv n m).symm x).comp ((tangleEquiv m k).symm y) :=
  Quotient.inductionOn₂ x y fun D E =>
    congrArg (Quotient.mk _) (UnorientedSlicedTangle.ext (slices_append E.1 D.1))

open CategoryTheory in
/-- **The category of unoriented framed tangles** given by slices is isomorphic to the official one,
by an isomorphism that keeps the numbers of ends. -/
def categoryIso : Cat.of Canon.UnorientedFramedTangleCategory ≅
    Cat.of Published3.UnorientedFramedTangleCategory where
  hom := Functor.toCatHom
    { obj := fun X => X.ends
      map := fun {X Y} => tangleEquiv X.ends Y.ends
      map_comp := tangleEquiv_comp }
  inv := Functor.toCatHom
    { obj := fun X => .of X
      map := fun {X Y} => (tangleEquiv X Y).symm
      map_comp := tangleEquiv_symm_comp }
  hom_inv_id := congrArg Functor.toCatHom <| Functor.hext (fun _ => rfl) fun X Y f =>
    heq_of_eq ((tangleEquiv X.ends Y.ends).symm_apply_apply f)
  inv_hom_id := congrArg Functor.toCatHom <| Functor.hext (fun _ => rfl) fun X Y f =>
    heq_of_eq ((tangleEquiv X Y).apply_symm_apply f)

end Published3.Links.FramedTangle
