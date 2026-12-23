import Canon.Diagram.Sliced
import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced

/-!
# Words of slices and words of rows

The proofs draw an unoriented tangle as a word of slices, from the bottom up, each with one
crossing, minimum or maximum between vertical strands (`Canon.UnorientedSlicedTangle`). The official
sliced diagrams are words of rows of elementary pieces, from the top down (`Diagram.IsSliced`). A
word of slices is a word of rows with exactly one piece in each row that is not a vertical strand.

## Main definitions

* `generatorEquiv`: the elementary tangles are the pieces other than a vertical strand.
* `sliceEquiv`: the slices are the rows with one such piece.
* `slicedEquiv`: the words of slices are the sliced diagrams whose rows have one such piece.

## Main results

* `isSliced_rows_iff`: slices fit together exactly when their rows do.
-/

open Diagram Canon Canon.UnorientedSlicedTangle

namespace Published3.Links.UnorientedRows

/-- The official piece of an elementary unoriented tangle. -/
def piece : UnorientedGenerator → Elementary
  | .crossing true => .crossPos
  | .crossing false => .crossNeg
  | .cup => .min
  | .cap => .max

/-- The elementary unoriented tangles are the official pieces other than a vertical strand. -/
def generatorEquiv : UnorientedGenerator ≃ {e : Elementary // e ≠ .id} where
  toFun g := ⟨piece g, by rcases g with (_ | _) | _ | _ <;> simp [piece]⟩
  invFun e := match e with
    | ⟨.id, h⟩ => (h rfl).elim
    | ⟨.crossPos, _⟩ => .crossing true
    | ⟨.crossNeg, _⟩ => .crossing false
    | ⟨.min, _⟩ => .cup
    | ⟨.max, _⟩ => .cap
  left_inv g := by rcases g with (_ | _) | _ | _ <;> rfl
  right_inv := by
    rintro ⟨_ | _ | _ | _ | _, h⟩
    exacts [(h rfl).elim, rfl, rfl, rfl, rfl]

/-- The ends of an elementary tangle are those of its piece. -/
theorem ends_generatorEquiv (g : UnorientedGenerator) :
    (generatorEquiv g).1.ends true = g.tgt ∧ (generatorEquiv g).1.ends false = g.src := by
  rcases g with (_ | _) | _ | _ <;> exact ⟨rfl, rfl⟩

/-- The row of a slice: its piece between vertical strands. -/
def row (x : UnorientedSlice) : List Elementary :=
  .replicate x.left .id ++ (generatorEquiv x.gen).1 :: .replicate x.right .id

/-- The ends of a slice are those of its row. -/
theorem simpleEnds_row (x : UnorientedSlice) :
    simpleEnds (row x) true = x.tgt ∧ simpleEnds (row x) false = x.src := by
  have h := ends_generatorEquiv x.gen
  have hid : ∀ b, Elementary.id.ends b = 1 := fun _ => rfl
  simp [simpleEnds, row, UnorientedSlice.src, UnorientedSlice.tgt, h.1, h.2, hid]

/-- A row has exactly one piece that is not a vertical strand. -/
theorem countP_row (x : UnorientedSlice) : (row x).countP (· ≠ .id) = 1 := by
  have h : ∀ k, (List.replicate k Elementary.id).countP (· ≠ .id) = 0 := fun k => by simp
  rw [row, List.countP_append, List.countP_cons, h, h, if_pos (by simpa using (generatorEquiv _).2)]

/-- A slice is determined by its row. -/
theorem row_injective : Function.Injective row := by
  rintro ⟨l, g, r⟩ ⟨l', g', r'⟩ h
  induction l generalizing l' with
  | zero =>
    cases l' with
    | zero =>
      obtain ⟨h₁, h₂⟩ := List.cons.inj h
      obtain rfl : g = g' := generatorEquiv.injective (Subtype.ext h₁)
      obtain rfl : r = r' := List.replicate_left_injective _ h₂
      rfl
    | succ l' => exact absurd (List.cons.inj h).1 (generatorEquiv g).2
  | succ l ih =>
    cases l' with
    | zero => exact absurd (List.cons.inj h).1.symm (generatorEquiv g').2
    | succ l' =>
      have := ih l' (List.cons.inj h).2
      simp only [UnorientedSlice.mk.injEq] at this ⊢
      exact ⟨congrArg (· + 1) this.1, this.2⟩

/-- A row with exactly one piece that is not a vertical strand is the row of a slice. -/
theorem exists_row_eq {s : List Elementary} (hs : s.countP (· ≠ .id) = 1) : ∃ x, row x = s := by
  induction s with
  | nil => simp at hs
  | cons e s ih =>
    by_cases he : e = .id
    · subst he
      obtain ⟨x, rfl⟩ := ih (by simpa using hs)
      exact ⟨{ x with left := x.left + 1 }, rfl⟩
    · have h0 : s.countP (· ≠ .id) = 0 := by simpa [he] using hs
      have hs' : s = .replicate s.length .id :=
        List.eq_replicate_iff.2 ⟨rfl, fun e h => by simpa using List.countP_eq_zero.1 h0 e h⟩
      refine ⟨⟨0, generatorEquiv.symm ⟨e, he⟩, s.length⟩, ?_⟩
      rw [row, Equiv.apply_symm_apply, ← hs']
      rfl

/-- The slices are the rows with exactly one piece that is not a vertical strand. -/
noncomputable def sliceEquiv : UnorientedSlice ≃ {s : List Elementary // s.countP (· ≠ .id) = 1} :=
  .ofBijective (fun x => ⟨row x, countP_row x⟩) ⟨fun _ _ h => row_injective (Subtype.ext_iff.1 h),
    fun s => let ⟨x, hx⟩ := exists_row_eq s.2; ⟨x, Subtype.ext hx⟩⟩

/-- The rows of a word of slices, from the top down. -/
def rows (w : List UnorientedSlice) : List (List Elementary) := (w.map row).reverse

/-- A row at the bottom of a word of rows. -/
theorem isSliced_append_singleton {v : List (List Elementary)} {s : List Elementary} {b t : ℕ} :
    IsSliced (v ++ [s]) b t ↔ b = simpleEnds s false ∧ IsSliced v (simpleEnds s true) t := by
  induction v generalizing t with
  | nil => exact and_comm
  | cons s' v ih => exact (and_congr_right fun _ => ih).trans and_left_comm

/-- Slices lead from `n` ends to `m` ends exactly when their rows are an official sliced diagram
with `n` ends at the bottom and `m` ends on top. -/
theorem isSliced_rows_iff {w : List UnorientedSlice} {n m : ℕ} :
    IsSliced (rows w) n m ↔ IsPath n w m := by
  induction w generalizing n with
  | nil => exact Iff.rfl
  | cons x w ih =>
    rw [rows, List.map_cons, List.reverse_cons, isSliced_append_singleton, (simpleEnds_row x).1,
      (simpleEnds_row x).2, eq_comm]
    exact and_congr_right fun _ => ih

/-- The sliced diagrams of unoriented tangles with `n` ends below and `m` above are the official
sliced diagrams with these numbers of ends whose rows each have exactly one piece that is not a
vertical strand. -/
noncomputable def slicedEquiv (n m : ℕ) : UnorientedSlicedTangle n m ≃
    {w : List (List Elementary) // IsSliced w n m ∧ ∀ s ∈ w, s.countP (· ≠ .id) = 1} :=
  .ofBijective (fun d => ⟨rows d.slices, isSliced_rows_iff.2 d.isPath, by
      simp only [rows, List.mem_reverse, List.mem_map]
      rintro _ ⟨x, -, rfl⟩
      exact countP_row x⟩)
    ⟨fun d e h => UnorientedSlicedTangle.ext (List.map_injective_iff.2 row_injective
      (List.reverse_injective (Subtype.ext_iff.1 h))), fun w => by
      obtain ⟨v, hv⟩ : w.1.reverse ∈ Set.range (List.map row) := by
        rw [Set.range_list_map]
        exact fun s hs => exists_row_eq (w.2.2 s (List.mem_reverse.1 hs))
      have hw : rows v = w.1 := by rw [rows, hv, List.reverse_reverse]
      exact ⟨⟨v, isSliced_rows_iff.1 (hw ▸ w.2.1)⟩, Subtype.ext hw⟩⟩

end Published3.Links.UnorientedRows
