import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Crossing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Mathlib.GroupTheory.Nilpotent

/-!
# Sliced words for knots and short-circuit closures

A plain sliced word on the empty lines stands for a knot when a diagram of the knot has it as a
value. The short-circuit closure of a braid word is drawn as such a word: a long knot made of
minima, the braid and maxima, with its two ends joined round on the left.

## Main definitions

* `Canon.Knot.HasWord`: the knots of a word.
* `Canon.SlicedTangle.shortCircuitWord`: the word of a long short-circuit closure.
* `Canon.SlicedTangle.closeLong`: the closed word of a long word.
* `Canon.SlicedTangle.GammaChange`: one change of a pure braid box by an element of `γₙ`.
-/

namespace Canon

open SlicedTangle

/-- The knot has a diagram whose value is the word, up to isotopy of plain words. -/
def Knot.HasWord (K : Knot) (v : CodeValue.Word) : Prop :=
  ∃ (D : LinkDiagram) (v' : CodeValue.Word),
    D.Represents K.1 ∧ D.HasValue v' ∧ PlainIsotopic [] [] v' v

/-- The image in the braid group of the `n`-th term of the lower central series of the pure
braids, with `γ₀` read as `γ₁`. -/
def BraidGroup.pureGamma (n N : ℕ) : Subgroup (BraidGroup N) :=
  ((⊤ : Subgroup (BraidGroup.pureBraidGroup N)).lowerCentralSeries (n - 1)).map
    (BraidGroup.pureBraidGroup N).subtype

namespace SlicedTangle

/-- An end that points down. -/
abbrev downEnd : TangleEnd Unit := ((), false)

/-- An end that points up. -/
abbrev upEnd : TangleEnd Unit := ((), true)

/-- The line of `2k + 1` ends of a short-circuit closure: down and up in turn. -/
def shortCircuitLine : ℕ → List (TangleEnd Unit)
  | 0 => [downEnd]
  | k + 1 => downEnd :: upEnd :: shortCircuitLine k

/-- The minima of a short-circuit closure, which join the places `2j` and `2j + 1`. -/
def shortCircuitBottom : ℕ → CodeValue.Word
  | 0 => []
  | k + 1 => ⟨[], .cup downEnd, [downEnd]⟩ ::
      (shortCircuitBottom k).map (Slice.whisker · [downEnd, upEnd] [])

/-- The maxima of a short-circuit closure, which join the places `2j + 1` and `2j + 2`. -/
def shortCircuitTop : ℕ → CodeValue.Word
  | 0 => []
  | k + 1 => (shortCircuitTop k).map (Slice.whisker · [downEnd, upEnd] []) ++
      [⟨[downEnd], .cap upEnd, []⟩]

/-- The long word of the short-circuit closure of a braid word. -/
def shortCircuitWord {k : ℕ} (w : BraidWord (2 * k + 1)) : CodeValue.Word :=
  shortCircuitBottom k ++ (braidSlices (shortCircuitLine k) w ++ shortCircuitTop k)

/-- A long word closed up round the left. -/
def closeLong (l : CodeValue.Word) : CodeValue.Word :=
  ⟨[], .cup upEnd, []⟩ :: (l.map (Slice.whisker · [upEnd] []) ++ [⟨[], .cap upEnd, []⟩])

/-- Pairs of ends, one for each given end, each pair to be closed by a maximum. -/
def pairEnds : List (TangleEnd Unit) → List (TangleEnd Unit)
  | [] => []
  | a :: r => a.flip :: a :: pairEnds r

/-- The maxima over pairs of ends, side by side. -/
def pairCaps : List (TangleEnd Unit) → CodeValue.Word
  | [] => []
  | a :: r => (pairCaps r).map (Slice.whisker · [a.flip, a] []) ++ [⟨[], .cap a.flip, []⟩]

/-- The word `v'` comes from `v` by putting a pure braid of `γₙ` under maxima of a presentation
of `v`. -/
def GammaChange (n : ℕ) (v v' : CodeValue.Word) : Prop :=
  ∃ (as : List (TangleEnd Unit)) (X : CodeValue.Word) (w : BraidWord (2 * as.length)),
    IsPath [] X (pairEnds as) ∧ BraidGroup.ofWord w ∈ BraidGroup.pureGamma n (2 * as.length) ∧
      PlainIsotopic [] [] v (X ++ pairCaps as) ∧
      PlainIsotopic [] [] v' (X ++ (braidSlices (pairEnds as) w ++ pairCaps as))

@[simp]
theorem length_shortCircuitLine : ∀ k, (shortCircuitLine k).length = 2 * k + 1
  | 0 => rfl
  | k + 1 => by simp [shortCircuitLine, length_shortCircuitLine k]; omega

/-- The ends at even places point down, those at odd places up. -/
theorem getElem?_shortCircuitLine : ∀ (k q : ℕ), q < 2 * k + 1 →
    (shortCircuitLine k)[q]? = some ((), decide (Odd q))
  | 0, q, h => by
    obtain rfl : q = 0 := by omega
    simp [shortCircuitLine]
  | k + 1, 0, _ => by simp [shortCircuitLine]
  | k + 1, 1, _ => by simp [shortCircuitLine]
  | k + 1, q + 2, h => by
    simp [shortCircuitLine, getElem?_shortCircuitLine k q (by omega), Nat.odd_add]

@[simp]
theorem length_pairEnds : ∀ as : List (TangleEnd Unit), (pairEnds as).length = 2 * as.length
  | [] => rfl
  | a :: r => by simp [pairEnds, length_pairEnds r]; omega

theorem isPath_shortCircuitBottom :
    ∀ k, IsPath [downEnd] (shortCircuitBottom k) (shortCircuitLine k)
  | 0 => rfl
  | k + 1 => ⟨rfl, by
      simpa [shortCircuitLine, Slice.tgt, Generator.tgt, TangleEnd.flip] using
        (isPath_shortCircuitBottom k).whisker [downEnd, upEnd] []⟩

theorem isPath_shortCircuitTop : ∀ k, IsPath (shortCircuitLine k) (shortCircuitTop k) [downEnd]
  | 0 => rfl
  | k + 1 => by
    refine IsPath.append (t := [downEnd, upEnd, downEnd]) ?_ ?_
    · simpa [shortCircuitLine] using (isPath_shortCircuitTop k).whisker [downEnd, upEnd] []
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

theorem isPath_pairCaps : ∀ as : List (TangleEnd Unit), IsPath (pairEnds as) (pairCaps as) []
  | [] => rfl
  | a :: r => by
    refine IsPath.append (t := [a.flip, a]) ?_ ?_
    · simpa [pairEnds] using (isPath_pairCaps r).whisker [a.flip, a] []
    · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]

theorem isPath_closeLong {l : CodeValue.Word} (h : IsPath [downEnd] l [downEnd]) :
    IsPath [] (closeLong l) [] := by
  refine ⟨rfl, IsPath.append (t := [upEnd, downEnd]) ?_ ?_⟩
  · simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using h.whisker [upEnd] []
  · simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]

theorem pureGamma_le_pure (n N : ℕ) :
    BraidGroup.pureGamma n N ≤ BraidGroup.pureBraidGroup N :=
  Subgroup.map_subtype_le _

instance pureGamma_normal (n N : ℕ) : (BraidGroup.pureGamma n N).Normal := by
  have : (BraidGroup.pureBraidGroup N).Normal := MonoidHom.normal_ker _
  unfold BraidGroup.pureGamma
  infer_instance

theorem isPath_shortCircuitWord {k : ℕ} {w : BraidWord (2 * k + 1)}
    (hw : BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup (2 * k + 1)) :
    IsPath [downEnd] (shortCircuitWord w) [downEnd] := by
  have h := isPath_braidSlices (Coupon := NoCoupon Unit) (shortCircuitLine k) w
  rw [braidEnds_of_pure (length_shortCircuitLine k) hw] at h
  exact (isPath_shortCircuitBottom k).append (h.append (isPath_shortCircuitTop k))

end SlicedTangle

end Canon
