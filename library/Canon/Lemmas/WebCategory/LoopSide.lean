/-
A loop to the left of a strand is not isotopic to a loop to the right of it.
-/
import Canon.Skein.Spider.PlanarWeb
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.NormNum

/-!
# The face of a loop in a planar web

Planar isotopy in a strip does not move a closed component across a strand.  The invariant gives
every cup and every cap a weight that depends on the parity of the number of strands to its left.

## Main results

* `Skein.PlanarWebSignature.not_isotopic_loop_sides`
-/

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The weight of a piece with `k` strands to its left: a loop weighs `2` over an even number
and `1 / 2` over an odd one. -/
private def sideWeight (k : ℕ) : S.Piece → ℚ
  | .cup _ => if Even k then 2 else 1
  | .cap _ => if Even k then 1 else 1 / 2
  | .vertex _ => 0

/-- The product of the weights of a list of layers with `k` further strands to the left. -/
private def sideValue (k : ℕ) (d : List S.Layer) : ℚ :=
  (d.map fun x => sideWeight (k + x.1.length) x.2.1).prod

private theorem sideValue_append (k : ℕ) (d d' : List S.Layer) :
    sideValue k (d ++ d') = sideValue k d * sideValue k d' := by
  simp [sideValue]

private theorem sideValue_whisk (l r : List S.Colour) (d : List S.Layer) :
    sideValue 0 (whiskLayers l r d) = sideValue l.length d := by
  simp [sideValue, whiskLayers, Function.comp_def]

private theorem sideValue_move [IsEmpty S.Vertex] {s t : List S.Colour} {x y : List S.Layer}
    (h : S.IsotopyMove s t x y) (k : ℕ) : sideValue k x = sideValue k y := by
  cases h with
  | exchange a p b p' c =>
    rcases p with c₁ | c₁ | v
    · rcases p' with c₂ | c₂ | v
      all_goals first
        | exact isEmptyElim v
        | simp [sideValue, sideWeight, Piece.dom, Piece.cod, Nat.even_add, mul_comm]
    · rcases p' with c₂ | c₂ | v
      all_goals first
        | exact isEmptyElim v
        | simp [sideValue, sideWeight, Piece.dom, Piece.cod, Nat.even_add, mul_comm]
    · exact isEmptyElim v
  | zigzagLeft c =>
    by_cases hk : Even k <;> simp [sideValue, sideWeight, Nat.even_add_one, hk]
  | zigzagRight c =>
    by_cases hk : Even k <;> simp [sideValue, sideWeight, Nat.even_add_one, hk]
  | turn v => exact isEmptyElim v

private theorem sideValue_isotopic [IsEmpty S.Vertex] {s t : List S.Colour} {d d' : S.Web s t}
    (h : Isotopic d d') : sideValue 0 d.1 = sideValue 0 d'.1 := by
  induction h with
  | rel a b h =>
    obtain ⟨l, r, s', t', x, y, below, above, hm, -, -, -, -, e, e'⟩ := h
    rw [e, e', sideValue_append, sideValue_append, sideValue_append, sideValue_append,
      sideValue_whisk, sideValue_whisk, sideValue_move hm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Without vertices, a loop to the left of a strand is not isotopic to the same loop to the
right of it. -/
theorem not_isotopic_loop_sides [IsEmpty S.Vertex] (c e : S.Colour) (d d' : S.Web [e] [e])
    (hd : d.1 = [([], .cup c, [e]), ([], .cap c, [e])])
    (hd' : d'.1 = [([e], .cup c, []), ([e], .cap c, [])]) : ¬ Isotopic d d' := fun h => by
  have := sideValue_isotopic h
  rw [hd, hd'] at this
  norm_num [sideValue, sideWeight] at this

end Skein.PlanarWebSignature
