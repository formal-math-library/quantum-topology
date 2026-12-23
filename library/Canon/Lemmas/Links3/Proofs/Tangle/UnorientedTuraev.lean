import Canon.Lemmas.Links3.Proofs.Tangle.UnorientedIsotopy
import Canon.Lemmas.Links3.Proofs.Tangle.UnorientedWhisker

/-!
# Isotopy of unoriented framed tangles and Turaev moves of rows

A sliced diagram of an unoriented framed tangle has one crossing, cup or cap in each slice. Tangle
diagrams may also be drawn by rows (`Canon.DiagramPiece`), each a list of crossings, cups, caps and
vertical lines side by side. Drawing each slice as a row turns the moves of sliced diagrams into
the framed Turaev moves of rows, and the two notions of isotopy agree.

## Main results

* `Published3.Links.UnorientedSliced.equivalent_iff_turaev`: two sliced diagrams are isotopic
  exactly when Turaev moves carry the rows of one to the rows of the other.
-/

namespace Published3.Links.UnorientedSliced

open Canon UnorientedSlicedTangle Relation

variable {n m k a b c d l r : ℕ}

/-! ### Diagrams by rows -/

/-- The number of ends of a row on top. -/
def rowTop (p : List (DiagramPiece 0)) : ℕ := (p.map fun t => t.arity.1).sum

/-- The number of ends of a row at the bottom. -/
def rowBottom (p : List (DiagramPiece 0)) : ℕ := (p.map fun t => t.arity.2).sum

/-- The rows, listed from the top down, fit together to a diagram with `n` ends at the bottom and
`m` ends on top. -/
def Fits (n : ℕ) : List (List (DiagramPiece 0)) → ℕ → Prop
  | [], m => n = m
  | p :: ls, m => rowTop p = m ∧ Fits n ls (rowBottom p)

/-- Two stacked diagrams fit together when they agree on the ends in between. -/
theorem fits_append_iff {A B : List (List (DiagramPiece 0))} :
    Fits n (A ++ B) m ↔ ∃ k, Fits n B k ∧ Fits k A m := by
  induction A generalizing m with
  | nil => exact ⟨fun h => ⟨m, h, rfl⟩, fun ⟨k, h, hk⟩ => (show k = m from hk) ▸ h⟩
  | cons p A ih =>
    exact ⟨fun h => let ⟨k, hk, hk'⟩ := ih.1 h.2; ⟨k, hk, h.1, hk'⟩,
      fun ⟨k, hk, hk'⟩ => ⟨hk'.1, ih.2 ⟨k, hk, hk'.2⟩⟩⟩

/-- The numbers of ends of a diagram with at least one row are determined by its rows. -/
theorem fits_unique {A : List (List (DiagramPiece 0))} (hA : A ≠ []) (h : Fits a A b)
    (h' : Fits c A d) : a = c ∧ b = d := by
  induction A generalizing b d with
  | nil => exact absurd rfl hA
  | cons p A ih =>
    refine ⟨?_, h.1.symm.trans h'.1⟩
    cases A with
    | nil => exact h.2.trans h'.2.symm
    | cons q A => exact (ih (by simp) h.2 h'.2).1

/-- The elementary tangle of a piece, none for a vertical line. -/
def generator : DiagramPiece 0 → Option UnorientedGenerator
  | .inl .vertical => none
  | .inl .positive => some (.crossing true)
  | .inl .negative => some (.crossing false)
  | .inl .localMin => some .cup
  | .inl .localMax => some .cap
  | .inr b => b.1.elim0

/-- The slices of a row, one for each piece that is not a vertical line, from the left to the
right. -/
def rowWord : List (DiagramPiece 0) → List UnorientedSlice
  | [] => []
  | t :: p => ((generator t).map (⟨0, ·, rowBottom p⟩)).toList ++
      (rowWord p).map (·.whisker t.arity.1 0)

/-- The slices of a list of rows. -/
def word : List (List (DiagramPiece 0)) → List UnorientedSlice
  | [] => []
  | p :: ls => word ls ++ rowWord p

/-- The slices of a row fit together, from the lower ends of the row to its upper ends. -/
theorem isPath_rowWord (p : List (DiagramPiece 0)) :
    IsPath (rowBottom p) (rowWord p) (rowTop p) := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have h := isPath_whisker ih t.arity.1 0
    rw [Nat.add_zero, Nat.add_zero] at h
    have key : ∀ g : UnorientedGenerator, generator t = some g → t.arity = (g.tgt, g.src) →
        IsPath (rowBottom (t :: p)) (rowWord (t :: p)) (rowTop (t :: p)) := fun g hg ha => by
      rw [rowWord, hg]
      refine ⟨?_, ?_⟩
      · simp [UnorientedSlice.src, rowBottom, ha]
      · rw [show UnorientedSlice.tgt ⟨0, g, rowBottom p⟩ = t.arity.1 + rowBottom p by
          simp [UnorientedSlice.tgt, ha]]
        exact h
    rcases t with (_ | _ | _ | _ | _) | b
    exacts [h, key _ rfl rfl, key _ rfl rfl, key _ rfl rfl, key _ rfl rfl, b.1.elim0]

/-- The slices of a diagram of rows fit together. -/
theorem isPath_word {ls : List (List (DiagramPiece 0))} (h : Fits n ls m) :
    IsPath n (word ls) m := by
  induction ls generalizing m with
  | nil => exact h
  | cons p ls ih => exact (ih h.2).append (h.1 ▸ isPath_rowWord p)

/-- The slices of two stacked diagrams, the lower one first. -/
theorem word_append (A B : List (List (DiagramPiece 0))) : word (A ++ B) = word B ++ word A := by
  induction A with
  | nil => simp [word]
  | cons p A ih => simp [word, ih]

/-- The lower ends of two rows side by side. -/
theorem rowBottom_append (p q : List (DiagramPiece 0)) :
    rowBottom (p ++ q) = rowBottom p + rowBottom q := by
  simp [rowBottom]

/-- The upper ends of two rows side by side. -/
theorem rowTop_append (p q : List (DiagramPiece 0)) :
    rowTop (p ++ q) = rowTop p + rowTop q := by
  simp [rowTop]

/-- A row of `k` vertical lines has `k` lower ends. -/
theorem rowBottom_replicate (k : ℕ) :
    rowBottom (.replicate k (.inl .vertical)) = k := by
  simp [rowBottom, DiagramPiece.arity, FundamentalTangle.arity]

/-- A row of `k` vertical lines has `k` upper ends. -/
theorem rowTop_replicate (k : ℕ) :
    rowTop (.replicate k (.inl .vertical)) = k := by
  simp [rowTop, DiagramPiece.arity, FundamentalTangle.arity]

/-- The slices of two rows side by side: first those of the left row, then those of the right. -/
theorem rowWord_append (p q : List (DiagramPiece 0)) :
    rowWord (p ++ q) = (rowWord p).map (·.whisker 0 (rowBottom q)) ++
      (rowWord q).map (·.whisker (rowTop p) 0) := by
  induction p with
  | nil => simp [rowWord, UnorientedSlice.whisker, rowTop]
  | cons t p ih =>
    rw [List.cons_append, rowWord, ih, rowWord, rowBottom_append]
    cases h : generator t <;>
    simp [UnorientedSlice.whisker, Function.comp_def, rowTop, add_assoc]

/-- A row of vertical lines has no slices. -/
theorem rowWord_replicate (k : ℕ) : rowWord (.replicate k (.inl .vertical)) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, rowWord, ih, generator]

/-- Adding vertical lines on both sides of all rows adds strands on both sides of all slices. -/
theorem word_whisker (l r : ℕ) (M : List (List (DiagramPiece 0))) :
    word (DiagramPiece.whisker l r M) = (word M).map (·.whisker l r) := by
  induction M with
  | nil => rfl
  | cons p M ih =>
    rw [DiagramPiece.whisker, List.map_cons, word, ← DiagramPiece.whisker, ih, word,
      List.map_append, rowWord_append, rowWord_append, rowWord_replicate, rowWord_replicate]
    simp [rowBottom_replicate, rowTop_replicate, UnorientedSlice.whisker, Function.comp_def]

/-- The row of a slice has this one slice. -/
theorem rowWord_row (x : UnorientedSlice) : rowWord (row x) = [x] := by
  rw [row, rowWord_append, rowWord_replicate, rowWord, rowWord_replicate]
  obtain ⟨l, (_ | _) | _ | _, r⟩ := x <;>
  simp [fundamental, FundamentalTangle.cross, generator, rowBottom_replicate, rowTop_replicate,
    UnorientedSlice.whisker]

/-- The slices of the rows of a sliced diagram are those of the diagram. -/
theorem word_rows (w : List UnorientedSlice) : word (rows w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [rows, List.map_cons, List.reverse_cons, word_append, ← rows, ih, word, rowWord_row]
    rfl

/-! ### From rows to slices -/

/-- Two slices side by side can be drawn in either order. -/
theorem derivable_slices (x y : UnorientedSlice) :
    Derivable UnorientedSlicedTangle.Move (x.src + y.src) (x.tgt + y.tgt)
      [x.whisker 0 y.src, y.whisker x.tgt 0] [y.whisker x.src 0, x.whisker 0 y.tgt] := by
  obtain ⟨l, g, i⟩ := x
  obtain ⟨j, h, r⟩ := y
  have hD : Derivable UnorientedSlicedTangle.Move (g.src + (i + j) + h.src)
      (g.tgt + (i + j) + h.tgt) _ _ :=
    .of_rel (move_iff.2 (.inl ⟨g, h, i + j, rfl, rfl⟩))
      (by simp only [IsPath, UnorientedSlice.src, UnorientedSlice.tgt]; omega)
      (by simp only [IsPath, UnorientedSlice.src, UnorientedSlice.tgt]; omega)
  have := hD.context (l := l) (r := r) (before := []) (after := []) rfl rfl
  convert this using 1 <;>
  simp only [UnorientedSlice.src, UnorientedSlice.tgt, UnorientedSlice.whisker, List.nil_append,
    List.append_nil, List.map_cons, List.map_nil, List.cons.injEq, UnorientedSlice.mk.injEq,
    true_and, and_true] <;>
  omega

/-- Two diagrams side by side can be drawn in either order. -/
theorem derivable_beside {w v : List UnorientedSlice} (hw : IsPath a w b) (hv : IsPath c v d) :
    Derivable UnorientedSlicedTangle.Move (a + c) (b + d)
      (w.map (·.whisker 0 c) ++ v.map (·.whisker b 0))
      (v.map (·.whisker a 0) ++ w.map (·.whisker 0 d)) := by
  have hl : ∀ {v : List UnorientedSlice} {c d : ℕ} (k : ℕ), IsPath c v d →
      IsPath (k + c) (v.map (·.whisker k 0)) (k + d) := fun k h => isPath_whisker h k 0
  have hr : ∀ {w : List UnorientedSlice} {a b : ℕ} (k : ℕ), IsPath a w b →
      IsPath (a + k) (w.map (·.whisker 0 k)) (b + k) := fun k h => by
    simpa using isPath_whisker h 0 k
  have single : ∀ (x : UnorientedSlice) {v : List UnorientedSlice} {c d : ℕ}, IsPath c v d →
      Derivable UnorientedSlicedTangle.Move (x.src + c) (x.tgt + d)
        (x.whisker 0 c :: v.map (·.whisker x.tgt 0))
        (v.map (·.whisker x.src 0) ++ [x.whisker 0 d]) := by
    intro x v
    induction v with
    | nil =>
      rintro c _ rfl
      exact .refl (hr c (w := [x]) ⟨rfl, rfl⟩)
    | cons y v ih =>
      rintro _ d ⟨rfl, hv⟩
      have h := Derivable.append (.refl (hl x.src (v := [y]) ⟨rfl, rfl⟩)) (ih hv)
      exact ((derivable_slices x y).append (.refl (hl x.tgt hv))).trans h
  induction w generalizing a with
  | nil =>
    obtain rfl : a = b := hw
    simpa using .refl (hl a hv)
  | cons x w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have := (Derivable.append (.refl (hr c (w := [x]) ⟨rfl, rfl⟩)) (ih hw)).trans
      ((single x hv).append (.refl (hr d hw)))
    simpa using this

/-- A Turaev move of rows does not change the isotopy class of the slices. -/
theorem derivable_of_turaev {M M' : List (List (DiagramPiece 0))} (h : DiagramPiece.Move M M') :
    word M = word M' ∨ M ≠ [] ∧ ∃ a b, Fits a M b ∧
      Derivable UnorientedSlicedTangle.Move a b (word M) (word M') := by
  have framed : ∀ {w w' : List UnorientedSlice} {a b : ℕ}, IsPath a w b → Framed w w' →
      Derivable UnorientedSlicedTangle.Move a b w w' := fun {w w' a b} hw hf => by
    obtain ⟨hne, c, d, hD⟩ := derivable_move_of_framed hf
    obtain rfl : a = c := by
      cases w with
      | nil => exact absurd rfl hne
      | cons x w => exact hw.1.symm.trans hD.1.1
    obtain rfl := isPath_unique hw hD.1
    exact hD
  cases h with
  | interchange p q =>
    refine .inr ⟨by simp, rowBottom (p ++ q), rowTop (p ++ q), ⟨rfl, rfl⟩, ?_⟩
    have := derivable_beside (isPath_rowWord p) (isPath_rowWord q)
    simp only [word, rowWord_append, rowWord_replicate, rowTop_append, rowBottom_append,
      rowTop_replicate, rowBottom_replicate, List.map_nil, List.nil_append, List.append_nil]
    exact this
  | interchange' p q =>
    left
    simp [word, rowWord_append, rowWord_replicate, rowTop_replicate, rowBottom_replicate]
    rfl
  | unit w => exact .inl (by simp [word, rowWord_replicate])
  | zigzag => exact .inr ⟨by simp, 1, 1, ⟨rfl, rfl, rfl⟩, framed ⟨rfl, rfl, rfl⟩
      (.inl (regular_iff.2 (.inr (.inr (.inl ⟨rfl, rfl⟩)))))⟩
  | zigzag' => exact .inr ⟨by simp, 1, 1, ⟨rfl, rfl, rfl⟩, framed ⟨rfl, rfl, rfl⟩
      (.inl (regular_iff.2 (.inr (.inl ⟨rfl, rfl⟩))))⟩
  | reidemeister2 ε =>
    refine .inr ⟨by simp, 2, 2, ?_, ?_⟩ <;> cases ε
    exacts [⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      framed ⟨rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨true, rfl, rfl⟩)))))))),
      framed ⟨rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨false, rfl, rfl⟩))))))))]
  | reidemeister3 ε =>
    refine .inr ⟨by simp, 3, 3, ?_, ?_⟩ <;> cases ε
    exacts [⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      framed ⟨rfl, rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨false, rfl, rfl⟩)))))))),
      framed ⟨rfl, rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨true, rfl, rfl⟩))))))))]
  | capSlide ε =>
    refine .inr ⟨by simp, 3, 1, ?_, ?_⟩ <;> cases ε
    exacts [⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      framed ⟨rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inl ⟨false, rfl, rfl⟩)))))),
      framed ⟨rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inl ⟨true, rfl, rfl⟩))))))]
  | cupSlide ε =>
    refine .inr ⟨by simp, 1, 3, ?_, ?_⟩ <;> cases ε
    exacts [⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      framed ⟨rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inr (.inl
        ⟨false, rfl, rfl⟩))))))),
      framed ⟨rfl, rfl, rfl⟩ (.inl (regular_iff.2 (.inr (.inr (.inr (.inr (.inl
        ⟨true, rfl, rfl⟩)))))))]
  | twist ε =>
    have hc : Framed [⟨1, .cup, 0⟩, ⟨0, .crossing ε, 1⟩, ⟨1, .cap, 0⟩]
      [⟨0, .cup, 1⟩, ⟨1, .crossing ε, 0⟩, ⟨0, .cap, 1⟩] := .inr ⟨ε, rfl, rfl⟩
    have h := (framed (a := 1) (b := 1) (by exact ⟨rfl, rfl, rfl, rfl⟩) hc).symm
    refine .inr ⟨by simp, 1, 1, ?_, ?_⟩ <;> cases ε
    exacts [⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, h, h]
  | beadCross b => exact b.1.elim0
  | beadCross' b => exact b.1.elim0
  | beadMax i => exact i.elim0
  | beadMin i => exact i.elim0

/-! ### From slices to rows -/

/-- The lists of rows `A` and `B` are diagrams between the same ends and Turaev moves of rows carry
one to the other. -/
def RowDerivable (n m : ℕ) (A B : List (List (DiagramPiece 0))) : Prop :=
  ∃ (h : Fits n A m) (h' : Fits n B m),
    EqvGen (fun D D' : {ls // Fits n ls m} => DiagramPiece.Step D.1 D'.1) ⟨A, h⟩ ⟨B, h'⟩

namespace RowDerivable

variable {A A' A'' B B' : List (List (DiagramPiece 0))}

/-- Every diagram is related to itself. -/
theorem refl (h : Fits n A m) : RowDerivable n m A A := ⟨h, h, .refl _⟩

/-- The relation is symmetric. -/
theorem symm : RowDerivable n m A A' → RowDerivable n m A' A := fun ⟨h, h', e⟩ => ⟨h', h, e.symm⟩

/-- The relation is transitive. -/
theorem trans : RowDerivable n m A A' → RowDerivable n m A' A'' → RowDerivable n m A A'' :=
  fun ⟨h, _, e⟩ ⟨_, h'', e'⟩ => ⟨h, h'', e.trans _ _ _ e'⟩

/-- Adding no vertical lines changes nothing. -/
theorem whisker_zero (A : List (List (DiagramPiece 0))) : DiagramPiece.whisker 0 0 A = A := by
  simp [DiagramPiece.whisker]

/-- A single move relates two diagrams. -/
theorem of_move (hm : DiagramPiece.Move A A') (h : Fits n A m) (h' : Fits n A' m) :
    RowDerivable n m A A' :=
  ⟨h, h', .rel _ _ ⟨[], [], A, A', 0, 0, hm, by simp [whisker_zero], by simp [whisker_zero]⟩⟩

/-- Rows that fit together still do after adding vertical lines on both sides. -/
theorem fits_whisker (h : Fits a A b) (l r : ℕ) :
    Fits (l + (a + r)) (DiagramPiece.whisker l r A) (l + (b + r)) := by
  induction A generalizing b with
  | nil => exact congrArg (fun n => l + (n + r)) h
  | cons p A ih =>
    refine ⟨?_, ?_⟩
    · rw [rowTop_append, rowTop_append, rowTop_replicate, rowTop_replicate, h.1, add_assoc]
    · rw [rowBottom_append, rowBottom_append, rowBottom_replicate, rowBottom_replicate, add_assoc]
      exact ih h.2

/-- Vertical lines are added to stacked diagrams one diagram at a time. -/
theorem whisker_append (l r : ℕ) (A B : List (List (DiagramPiece 0))) :
    DiagramPiece.whisker l r (A ++ B) = DiagramPiece.whisker l r A ++ DiagramPiece.whisker l r B :=
  List.map_append

/-- Adding vertical lines twice. -/
theorem whisker_whisker (l r i j : ℕ) (A : List (List (DiagramPiece 0))) :
    DiagramPiece.whisker l r (DiagramPiece.whisker i j A) =
      DiagramPiece.whisker (l + i) (j + r) A := by
  simp only [DiagramPiece.whisker, List.map_map, Function.comp_def, List.replicate_add,
    List.append_assoc]

/-- Moves can be made inside a larger diagram. -/
theorem context (h : RowDerivable a b A A') (hB : Fits n B (l + (a + r)))
    (hB' : Fits (l + (b + r)) B' m) :
    RowDerivable n m (B' ++ DiagramPiece.whisker l r A ++ B)
      (B' ++ DiagramPiece.whisker l r A' ++ B) := by
  have hp : ∀ D : {ls // Fits a ls b}, Fits n (B' ++ DiagramPiece.whisker l r D.1 ++ B) m :=
    fun D => fits_append_iff.2 ⟨_, hB, fits_append_iff.2 ⟨_, fits_whisker D.2 l r, hB'⟩⟩
  obtain ⟨h, h', e⟩ := h
  refine ⟨hp ⟨A, h⟩, hp ⟨A', h'⟩, ?_⟩
  suffices ∀ D D' : {ls // Fits a ls b}, EqvGen (fun D D' => DiagramPiece.Step D.1 D'.1) D D' →
      EqvGen (fun D D' : {ls // Fits n ls m} => DiagramPiece.Step D.1 D'.1) ⟨_, hp D⟩
        ⟨_, hp D'⟩ from this _ _ e
  intro D D' e
  induction e with
  | rel x y h =>
    obtain ⟨C, C', M, M', i, j, hm, hx, hy⟩ := h
    refine .rel _ _ ⟨B' ++ DiagramPiece.whisker l r C, DiagramPiece.whisker l r C' ++ B, M, M',
      l + i, j + r, hm, ?_, ?_⟩ <;>
    simp only [hx, hy, whisker_append, whisker_whisker, List.append_assoc]
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

end RowDerivable

/-- The rows of a diagram fit together. -/
theorem fits_rows {w : List UnorientedSlice} (h : IsPath n w m) : Fits n (rows w) m := by
  induction w generalizing n with
  | nil => exact h
  | cons x w ih =>
    have hx := rowWord_row x ▸ isPath_rowWord (row x)
    rw [rows, List.map_cons, List.reverse_cons]
    exact fits_append_iff.2 ⟨x.tgt, ⟨hx.2.symm, h.1.symm.trans hx.1⟩, ih h.2⟩

/-- The moves of regular isotopy and the framed first move follow from the Turaev moves of rows. -/
theorem rowDerivable_of_framed {w w' : List UnorientedSlice} (hf : Framed w w')
    (h : IsPath a w b) (h' : IsPath a w' b) : RowDerivable a b (rows w) (rows w') := by
  have move : ∀ {A B}, DiagramPiece.Move A B → rows w = A → rows w' = B →
      RowDerivable a b (rows w) (rows w') := fun hm hA hB =>
    .of_move (hA ▸ hB ▸ hm) (fits_rows h) (fits_rows h')
  have move' : ∀ {A : List (List (DiagramPiece 0))} (k : ℕ),
      DiagramPiece.Move A [.replicate k (.inl .vertical)] → rows w = A → w' = [] → a = k →
      RowDerivable a b (rows w) (rows w') := by
    rintro _ k hm rfl rfl rfl
    have e : a = b := h'
    subst e
    have hk : Fits a [.replicate a (.inl .vertical)] a :=
      ⟨rowTop_replicate a, (rowBottom_replicate a).symm⟩
    exact (RowDerivable.of_move hm (fits_rows h) hk).trans
      (RowDerivable.of_move (.unit a) (fits_rows h') hk).symm
  rcases hf with hf | ⟨o, rfl, rfl⟩
  · rcases regular_iff.1 hf with ⟨g, i, j, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨o, rfl, rfl⟩ |
      ⟨o, rfl, rfl⟩ | ⟨o, rfl, rfl⟩ | ⟨o, rfl, rfl⟩
    · let p : List (DiagramPiece 0) := .inl (fundamental g) :: .replicate j (.inl .vertical)
      let q : List (DiagramPiece 0) := [.inl (fundamental i)]
      have hg : ∀ k, rowTop [.inl (fundamental k)] = k.tgt ∧
          rowBottom [.inl (fundamental k)] = k.src := fun k => by
        simp [rowTop, rowBottom, DiagramPiece.arity, arity_fundamental]
      have hp : rowTop p = g.tgt + j ∧ rowBottom p = g.src + j := by
        rw [show p = [.inl (fundamental g)] ++ .replicate j (.inl .vertical) from rfl,
          rowTop_append, rowBottom_append, rowTop_replicate, rowBottom_replicate, (hg g).1,
          (hg g).2]
        exact ⟨rfl, rfl⟩
      have hpq : Fits a [p ++ q] b := by
        refine ⟨?_, show a = _ from ?_⟩
        · rw [rowTop_append, hp.1, (hg i).1, ← h.2.2]
          simp [UnorientedSlice.tgt, add_assoc]
        · rw [rowBottom_append, hp.2, (hg i).2, ← h.1]
          simp [UnorientedSlice.src, add_assoc]
      have h₁ : DiagramPiece.Move [p ++ q] [p ++ .replicate (rowTop q) (.inl .vertical),
        .replicate (rowBottom p) (.inl .vertical) ++ q] := .interchange p q
      have h₂ : DiagramPiece.Move [p ++ q] [.replicate (rowTop p) (.inl .vertical) ++ q,
        p ++ .replicate (rowBottom q) (.inl .vertical)] := .interchange' p q
      have e₁ := RowDerivable.of_move h₁ hpq
      have e₂ := RowDerivable.of_move h₂ hpq
      rw [hp.1, (hg i).2] at e₂
      rw [hp.2, (hg i).1] at e₁
      simp only [p, q, List.cons_append, List.replicate_append_replicate] at e₁ e₂
      exact (e₂ (fits_rows h)).symm.trans (e₁ (fits_rows h'))
    · exact move' 1 .zigzag' rfl rfl h.1.symm
    · exact move' 1 .zigzag rfl rfl h.1.symm
    · exact move (.capSlide o) rfl rfl
    · exact move (.cupSlide o) rfl rfl
    · exact move' 2 (.reidemeister2 !o) (by simp [rows, row, fundamental]) rfl h.1.symm
    · exact move (.reidemeister3 o) rfl rfl
  · exact (RowDerivable.of_move (.twist o) (fits_rows h') (fits_rows h)).symm

/-- The rows of a concatenation. -/
theorem rows_append (w w' : List UnorientedSlice) :
    rows (m := k) (w ++ w') = rows w' ++ rows w := by
  simp [rows]

/-- **Isotopy of unoriented framed tangles** is generated by the official Turaev moves: two sliced
diagrams are isotopic if and only if their rows are related by moves of rows, through diagrams with
the same numbers of ends. -/
theorem equivalent_iff_turaev {d d' : UnorientedSlicedTangle n m} :
    d.Equivalent d' ↔ EqvGen (fun D D' : {ls // Fits n ls m} => DiagramPiece.Step D.1 D'.1)
      ⟨rows d.slices, fits_rows d.isPath⟩ ⟨rows d'.slices, fits_rows d'.isPath⟩ := by
  constructor
  · rw [equivalent_iff_eqvGen_framed]
    intro h
    induction h with
    | rel x y h =>
      obtain ⟨B, C, w, w', l, r, hf, hx, hy⟩ := h
      obtain ⟨hne, a, b, hw, hw', -⟩ := derivable_move_of_framed hf
      obtain ⟨i, hi, hp⟩ := isPath_append_iff.1 (hx ▸ x.isPath)
      obtain ⟨j, hj, hp⟩ := isPath_append_iff.1 hp
      have hwl := isPath_whisker hw l r
      obtain rfl : i = l + (a + r) := by
        cases w with
        | nil => exact absurd rfl hne
        | cons x w => exact hj.1.symm.trans hwl.1
      obtain rfl : j = l + (b + r) := isPath_unique hj hwl
      obtain ⟨h₁, h₂, e⟩ := (rowDerivable_of_framed hf hw hw').context (fits_rows hi) (fits_rows hp)
      convert e using 2 <;> simp only [hx, hy, rows_append, rows_map_whisker, List.append_assoc]
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'
  · suffices ∀ D D' : {ls // Fits n ls m}, EqvGen (fun D D' => DiagramPiece.Step D.1 D'.1) D D' →
        Equivalent (⟨word D.1, isPath_word D.2⟩ : UnorientedSlicedTangle n m)
          ⟨word D'.1, isPath_word D'.2⟩ by
      intro h
      simpa only [word_rows] using this _ _ h
    intro D D' h
    induction h with
    | rel x y h =>
      obtain ⟨A, B, M, M', l, r, hm, hx, hy⟩ := h
      have hw : ∀ M, word (A ++ DiagramPiece.whisker l r M ++ B) =
          word B ++ ((word M).map (·.whisker l r) ++ word A) := fun M => by
        rw [word_append, word_append, word_whisker]
      rcases derivable_of_turaev hm with he | ⟨hne, a, b, hM, hD⟩
      · have he : word x.1 = word y.1 := by rw [hx, hy, hw, hw, he]
        rw [show (⟨word x.1, isPath_word x.2⟩ : UnorientedSlicedTangle n m) =
          ⟨word y.1, isPath_word y.2⟩ from UnorientedSlicedTangle.ext he]
        exact EqvGen.refl _
      · obtain ⟨i, hB, hA⟩ := fits_append_iff.1 (hx ▸ x.2)
        obtain ⟨j, hj, hA⟩ := fits_append_iff.1 hA
        obtain ⟨rfl, rfl⟩ := fits_unique (by simpa [DiagramPiece.whisker] using hne) hj
          (RowDerivable.fits_whisker hM l r)
        obtain ⟨h₁, h₂, e⟩ := hD.context (isPath_word hB) (isPath_word hA)
        simp only [hx, hy, hw]
        exact e
    | refl x => exact .refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

end Published3.Links.UnorientedSliced
