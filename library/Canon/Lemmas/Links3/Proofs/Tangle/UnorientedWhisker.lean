import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced
import Canon.Topology.Knot.BottomTangle.Hopf

/-!
# Vertical strands beside a sliced diagram

The proofs draw an unoriented tangle by slices, each an elementary tangle between vertical strands,
listed from the bottom up. The official diagrams `List (List (DiagramPiece m))` are rows of pieces,
listed from the top down. A word of slices is a list of rows, and further vertical strands on both
sides, `Canon.UnorientedSlice.whisker`, are the official ones, `DiagramPiece.whisker`.

## Main results

* `Published3.Links.UnorientedSliced.rows_injective`: different words have different rows.
* `Published3.Links.UnorientedSliced.rows_map_whisker`: the two ways of adding strands agree.
-/

namespace Published3.Links.UnorientedSliced

open Canon

variable {m : ℕ}

/-- The official piece of an elementary unoriented tangle: a crossing in which the strand from the
lower left passes over or under, a local minimum or a local maximum. -/
def fundamental : UnorientedGenerator → FundamentalTangle
  | .crossing o => .cross o
  | .cup => .localMin
  | .cap => .localMax

/-- The row of pieces of a slice: its elementary tangle between vertical lines. -/
def row (x : UnorientedSlice) : List (DiagramPiece m) :=
  .replicate x.left (.inl .vertical) ++
    .inl (fundamental x.gen) :: .replicate x.right (.inl .vertical)

/-- The rows of a word of slices, from the top down. -/
def rows (w : List UnorientedSlice) : List (List (DiagramPiece m)) :=
  (w.map row).reverse

/-- The piece of an elementary tangle has the same numbers of ends on top and at the bottom. -/
theorem arity_fundamental (g : UnorientedGenerator) : (fundamental g).arity = (g.tgt, g.src) := by
  rcases g with (_ | _) | _ | _ <;> rfl

/-- Different elementary tangles have different pieces. -/
theorem fundamental_injective : Function.Injective fundamental := by
  rintro ((_ | _) | _ | _) ((_ | _) | _ | _) h <;>
    first | rfl | simp [fundamental, FundamentalTangle.cross] at h

/-- The piece of an elementary tangle is not a vertical line. -/
theorem fundamental_ne_vertical (g : UnorientedGenerator) : fundamental g ≠ .vertical := by
  rcases g with (_ | _) | _ | _ <;> simp [fundamental, FundamentalTangle.cross]

/-- A slice is determined by its row. -/
theorem row_injective : Function.Injective (row (m := m)) := by
  rintro ⟨l, g, r⟩ ⟨l', g', r'⟩ h
  have hne : ∀ g : UnorientedGenerator,
      (Sum.inl .vertical : DiagramPiece m) ≠ .inl (fundamental g) := fun g e =>
    fundamental_ne_vertical g (Sum.inl.inj e).symm
  induction l generalizing l' with
  | zero =>
    cases l' with
    | zero =>
      obtain ⟨h₁, h₂⟩ := List.cons.inj h
      obtain rfl : g = g' := fundamental_injective (Sum.inl.inj h₁)
      obtain rfl : r = r' := List.replicate_left_injective _ h₂
      rfl
    | succ l' => exact absurd (List.cons.inj h).1.symm (hne g)
  | succ l ih =>
    cases l' with
    | zero => exact absurd (List.cons.inj h).1 (hne g')
    | succ l' =>
      have := ih l' (List.cons.inj h).2
      simp only [UnorientedSlice.mk.injEq] at this ⊢
      exact ⟨congrArg (· + 1) this.1, this.2⟩

/-- A word of slices is determined by its rows. -/
theorem rows_injective : Function.Injective (rows (m := m)) :=
  List.reverse_injective.comp (List.map_injective_iff.2 row_injective)

/-- **Vertical strands beside a diagram.** The rows of a word of slices with `l` more vertical
strands on the left and `r` more on the right are the rows of the word, with `l` more vertical lines
on the left and `r` more on the right. -/
theorem rows_map_whisker (w : List UnorientedSlice) (l r : ℕ) :
    rows (m := m) (w.map (·.whisker l r)) = DiagramPiece.whisker l r (rows w) := by
  rw [rows, DiagramPiece.whisker, rows, List.map_reverse, List.map_map, List.map_map]
  refine congrArg List.reverse (List.map_congr_left fun x _ => ?_)
  simp only [row, UnorientedSlice.whisker, Function.comp_apply, List.replicate_add,
    List.append_assoc, List.cons_append]

end Published3.Links.UnorientedSliced
