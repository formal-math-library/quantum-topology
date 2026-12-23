import Canon.Other.Proofs.Braid.Colouring
import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning

/-!
# Sliced diagrams of coloured braids

A braid word with coloured strands, all pointing upwards, is a sliced diagram of crossings. With
all strands but the first joined round on the right it is a tangle with one end at the bottom and
one at the top.
-/

namespace Canon

universe u v

namespace BraidWord

open SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {n : ℕ}

/-- Ends with the given colours, all pointing upwards. -/
def upEnds : ∀ {m : ℕ}, (Fin m → κ) → List (TangleEnd κ)
  | 0, _ => []
  | _ + 1, c => (c 0, true) :: upEnds (Fin.tail c)

theorem upEnds_eq_ofFn : ∀ {m : ℕ} (c : Fin m → κ),
    upEnds c = List.ofFn fun i => (c i, true)
  | 0, _ => rfl
  | m + 1, c => by
    rw [List.ofFn_succ, upEnds, upEnds_eq_ofFn (Fin.tail c)]
    rfl

/-- The slice of a letter: a crossing of two upward strands, the one from the lower left on top
when the exponent is `+1`. -/
def letterSlice (c : Fin (n + 1) → κ) (l : Fin n × Bool) : Slice κ Coupon where
  left := (upEnds c).take l.1
  gen := .crossing (c l.1.castSucc, true) (c l.1.succ, true) l.2
  right := (upEnds c).drop (l.1 + 2)

theorem src_letterSlice (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    (letterSlice (Coupon := Coupon) c l).src = upEnds c := by
  refine List.ext_getElem ?_ fun i hi hi' => ?_
  · simp [letterSlice, Slice.src, Generator.src, upEnds_eq_ofFn]; omega
  · simp [letterSlice, Slice.src, Generator.src, upEnds_eq_ofFn, List.getElem_append, List.getElem_cons]
    split_ifs <;> congr 2 <;> ext <;> simp <;> omega

theorem tgt_letterSlice (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    (letterSlice (Coupon := Coupon) c l).tgt = upEnds (coloursAbove c l.1) := by
  refine List.ext_getElem ?_ fun i hi hi' => ?_
  · simp [letterSlice, Slice.tgt, Generator.tgt, upEnds_eq_ofFn]; omega
  · obtain h | h | h | h : i < (l.1 : ℕ) ∨ i = l.1 ∨ i = l.1 + 1 ∨ (l.1 : ℕ) + 2 ≤ i := by omega
    all_goals
      simp [letterSlice, Slice.tgt, Generator.tgt, upEnds_eq_ofFn, coloursAbove, List.getElem_append,
        List.getElem_cons, Equiv.swap_apply_def, Fin.ext_iff, h]
    all_goals try split_ifs
    all_goals first
      | omega
      | (congr 2 <;> omega)
      | (refine Prod.ext (congrArg c (Fin.ext ?_)) rfl; simp; omega)

/-- The slices of a braid word whose bottom ends have colours `c`, the first letter lowest. -/
def wordSlices (c : Fin (n + 1) → κ) : BraidWord (n + 1) → List (Slice κ Coupon)
  | [] => []
  | l :: w => letterSlice c l :: wordSlices (coloursAbove c l.1) w

theorem isPath_wordSlices (c : Fin (n + 1) → κ) : ∀ w : BraidWord (n + 1),
    IsPath (upEnds c) (wordSlices (Coupon := Coupon) c w) (upEnds (topColours c w))
  | [] => rfl
  | l :: w => ⟨src_letterSlice c l, (tgt_letterSlice (Coupon := Coupon) c l).symm ▸
      isPath_wordSlices (coloursAbove c l.1) w⟩

/-- The sliced diagram of a braid word with all strands upwards and bottom ends coloured by `c`,
the first letter lowest, `+1` having the lower left strand on top. -/
def tangle (c : Fin (n + 1) → κ) (w : BraidWord (n + 1)) :
    SlicedTangle κ Coupon (upEnds c) (upEnds (topColours c w)) :=
  ⟨wordSlices c w, isPath_wordSlices c w⟩

/-- The braid closed up on the right except for its first strand: every other top end is joined
round to the bottom end in the same position, for colours that agree on the bottom and the top.


-/
def cutClosure (c : Fin (n + 1) → κ) (w : BraidWord (n + 1)) (h : topColours c w = c) :
    SlicedTangle κ Coupon [(c 0, true)] [(c 0, true)] :=
  ⟨(cupsWord (upEnds (Fin.tail c))).map (Slice.whisker · [(c 0, true)] []) ++
      ((wordSlices c w).map (Slice.whisker · [] (dualEnds (upEnds (Fin.tail c)))) ++
        (capsWord (upEnds (Fin.tail c))).map (Slice.whisker · [(c 0, true)] [])), by
    have e : upEnds c = (c 0, true) :: upEnds (Fin.tail c) := rfl
    have hb := (isPath_wordSlices (Coupon := Coupon) c w).whisker []
      (dualEnds (upEnds (Fin.tail c)))
    rw [h, e] at hb
    have hu := (isPath_cupsWord (Coupon := Coupon) (upEnds (Fin.tail c))).whisker [(c 0, true)] []
    have hd := (isPath_capsWord (Coupon := Coupon) (upEnds (Fin.tail c))).whisker [(c 0, true)] []
    exact IsPath.append (by simpa using hu) (IsPath.append (by simpa using hb) (by simpa using hd))⟩

end BraidWord

end Canon
