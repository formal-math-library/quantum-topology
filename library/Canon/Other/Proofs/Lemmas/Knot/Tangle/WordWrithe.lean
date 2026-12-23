import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Mathlib.Algebra.BigOperators.Fin

/-!
# The writhe of a word of slices

The crossings of a word of slices have the signs of the crossings of the diagram that it draws,
so the writhe of the diagram is their sum.

## Main result

* `Canon.SlicedTangle.writhe_linkDiagram`
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

/-- The sign of the crossing of a slice, zero where there is none. -/
def Slice.crossingSign (x : Slice κ (NoCoupon κ)) : ℤ :=
  match x.gen with
  | .crossing a b o => if crossingIsPositive a b o then 1 else -1
  | _ => 0

/-- The sum of the crossing signs of a word of slices. -/
def wordWrithe (w : List (Slice κ (NoCoupon κ))) : ℤ := (w.map Slice.crossingSign).sum

/-- Concatenation adds writhes. -/
@[simp]
theorem wordWrithe_append (w w' : List (Slice κ (NoCoupon κ))) :
    wordWrithe (w ++ w') = wordWrithe w + wordWrithe w' := by
  simp [wordWrithe]

/-- Vertical strands do not change the writhe. -/
@[simp]
theorem wordWrithe_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    wordWrithe (w.map (Slice.whisker · l r)) = wordWrithe w := by
  rw [wordWrithe, List.map_map]; rfl

/-- Nested minima have no crossings. -/
@[simp]
theorem wordWrithe_cupsWord : ∀ A : List (TangleEnd κ),
    wordWrithe (cupsWord A) = 0
  | [] => rfl
  | a :: A => by
    show wordWrithe ([(⟨[], .cup a, []⟩ : Slice κ (NoCoupon κ))] ++ _) = 0
    rw [wordWrithe_append, wordWrithe_whisker, wordWrithe_cupsWord A]
    simp [wordWrithe, Slice.crossingSign]

/-- Nested maxima have no crossings. -/
@[simp]
theorem wordWrithe_capsWord : ∀ A : List (TangleEnd κ),
    wordWrithe (capsWord A) = 0
  | [] => rfl
  | a :: A => by
    rw [capsWord, wordWrithe_append, wordWrithe_whisker, wordWrithe_capsWord A]
    simp [wordWrithe, Slice.crossingSign]

/-- Adding a word to a code adds its writhe. -/
theorem sum_sign_addWord {s : List (TangleEnd κ)} : ∀ {t u : List (TangleEnd κ)}
    (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u) (p : PartialCode s t),
    (∑ i, if (p.addWord w h).2.1 i then (1 : ℤ) else -1) =
      (∑ i, if p.2.1 i then (1 : ℤ) else -1) + wordWrithe w
  | _, _, [], h, p => by subst h; exact (add_zero _).symm
  | _, _, x :: w, h, p => by
    obtain ⟨l, g, r⟩ := x
    obtain ⟨rfl, h'⟩ := h
    refine (sum_sign_addWord w h' (PartialCode.addSlice ⟨l, g, r⟩ p)).trans ?_
    obtain ⟨c, sign, n, σ⟩ := p
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      refine (congrArg (· + wordWrithe w) (Fin.sum_univ_castSucc (n := c) _)).trans ?_
      simp [PartialCode.addSlice, PartialCode.addCrossing, wordWrithe, Slice.crossingSign,
        add_assoc]
    | cup a | cap a =>
      simp [PartialCode.addSlice, PartialCode.addCup, PartialCode.addCap, wordWrithe,
        Slice.crossingSign]
      rfl

/-- The diagram drawn by a closed word has the writhe of the word. -/
theorem writhe_linkDiagram (d : SlicedTangle κ (NoCoupon κ) [] []) :
    d.linkDiagram.writhe = wordWrithe d.slices := by
  have h := sum_sign_addWord d.slices d.isPath (PartialCode.initial [])
  exact h.trans (zero_add _)

end Canon.SlicedTangle
