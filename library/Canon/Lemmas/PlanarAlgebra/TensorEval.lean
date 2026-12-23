/-
Evaluation of slice words of planar tangles in a tensor model.
-/
import Canon.PlanarAlgebra.Tangle
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.List.Basic

/-!
# Tensor evaluation of slice words

A tensor model colours the strings of a tangle by the elements of a finite set `I`.  A cup and a
cap carry a matrix of weights, a `k`-box carries a tensor with `k` upper and `k` lower indices,
and a word of slices is evaluated by summing, over all colourings of the strings, the product of
the weights of its slices.  The evaluation is given in the form that computes: rows of colours
are followed from the top edge downwards, with their weights.
-/

universe u

namespace PlanarAlgebraB

variable {L : ℕ → Type u} {I : Type*} {K : Type*} [CommRing K]

/-! ### Tensor models -/

/-- Weights of a tensor model: a matrix for the cup, a matrix for the cap, and for every label
of a `k`-box a tensor with `k` upper and `k` lower indices. -/
structure TensorData (L : ℕ → Type u) (I : Type*) (K : Type*) where
  cup : I → I → K
  cap : I → I → K
  box : (k : ℕ) → L k → (Fin k → I) → (Fin k → I) → K

/-- The kernel of a slice in a tensor model: the cup matrix for a cup, the cap matrix for a cap,
and the tensor of its label for a box. -/
def sliceKer (M : TensorData L I K) : (g : Slice L) → (Fin g.top → I) → (Fin g.bot → I) → K
  | (_, Sum.inl false) => fun (α : Fin 2 → I) _ => M.cup (α 0) (α 1)
  | (_, Sum.inl true) => fun _ (β : Fin 2 → I) => M.cap (β 0) (β 1)
  | (_, Sum.inr x) => M.box x.1 x.2

/-! ### Evaluation by lists of weighted rows

For a tensor model whose colours are listed explicitly, the kernel of a word of slices is
computed by following the rows of colours from the top edge downwards: a weighted row above a
slice is replaced by the weighted rows below it, and rows of weight zero are dropped. -/

/-- All rows of `q` colours taken from the list `cols`. -/
def rowsOf (cols : List I) : ℕ → List (List I)
  | 0 => [[]]
  | q + 1 => cols.flatMap fun a => (rowsOf cols q).map fun r => a :: r

/-- The first `k` colours of a list as a function, padded by a default colour. -/
def rowFn [Inhabited I] (r : List I) (k : ℕ) : Fin k → I :=
  fun j => r.getD j.1 default

/-- The weighted rows below a slice, for one weighted row above it; rows of weight zero are
left out. -/
def sliceStates [Inhabited I] [DecidableEq K] (M : TensorData L I K) (cols : List I)
    (g : Slice L) (st : K × List I) : List (K × List I) :=
  ((rowsOf cols g.bot).map fun β =>
    (st.1 * sliceKer M g (rowFn (st.2.drop g.pos) g.top) (rowFn β g.bot),
      st.2.take g.pos ++ β ++ st.2.drop (g.pos + g.top))).filter fun y => y.1 ≠ 0

/-- The weighted rows below a word of slices, for a list of weighted rows above it. -/
def wordStates [Inhabited I] [DecidableEq K] (M : TensorData L I K) (cols : List I) :
    List (Slice L) → List (K × List I) → List (K × List I)
  | [], st => st
  | g :: w, st => wordStates M cols w (st.flatMap (sliceStates M cols g))

/-- A weighted row added to a list of weighted rows, weights of equal rows being summed. -/
def addRow [DecidableEq I] (y : K × List I) : List (K × List I) → List (K × List I)
  | [] => [y]
  | z :: t => if z.2 = y.2 then (z.1 + y.1, z.2) :: t else z :: addRow y t

/-- The weighted rows below a list of weighted words of slices, for the row `α` above them;
words that are not valid between `j` and `j` end points are left out. -/
def sumStates [Inhabited I] [DecidableEq K] (M : TensorData L I K) (cols : List I) (j : ℕ)
    (l : List (K × List (Slice L))) (α : List I) : List (K × List I) :=
  l.flatMap fun cw => if Valid false j cw.2 j then wordStates M cols cw.2 [(cw.1, α)] else []

/-- Whether a linear combination of words between `j` and `j` end points has kernel zero in the
tensor model `M` with colours `cols`. -/
def vanishes [Inhabited I] [DecidableEq K] [DecidableEq I] (M : TensorData L I K) (cols : List I)
    (j : ℕ) (l : List (K × List (Slice L))) : Bool :=
  (rowsOf cols j).all fun α =>
    ((sumStates M cols j l α).foldr addRow []).all fun y => decide (y.1 = 0)

end PlanarAlgebraB
