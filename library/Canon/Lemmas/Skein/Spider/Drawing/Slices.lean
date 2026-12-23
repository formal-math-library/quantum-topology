/-
Diagrams in the lower half plane as lists of slices.
-/
import Canon.Lemmas.Planar.Slices.Marks
import Canon.Lemmas.Skein.Spider.Drawing.Strands

/-!
# Diagrams as lists of slices

A diagram in the lower half plane, whose pieces lie one above the other, is a list of slices. A
homeomorphism of the plane that carries one diagram onto another, with the corners at its vertices in
order, carries the colourings of the slices.

## Main definitions

* `Skein.WebDrawing.Numbers.slices`: the list of slices of a diagram.
* `Skein.WebDrawing.Numbers.Corresponds`: a homeomorphism carries a strand with its two sides to
  another.
* `Skein.WebDrawing.Numbers.CornersCorrespond`: a homeomorphism carries the corners at a vertex to
  those of another, in order.
-/

open Set Topology ShadedPlanar PlanarSlices

namespace Skein.WebDrawing.Numbers

variable {ι : Type} {W W' : Numbers} {V V' : Set ℕ}

open Classical in
variable (W) in
/-- The diagram as a list of slices. The vertex at the point `z` has the name `f z`. -/
noncomputable def slices (V : Set ℕ) (f : ℂ → ι) : List (Slice ι) :=
  (List.range W.length).map fun j =>
    if j ∈ V then .disc (W.left j) (f (W.point j))
    else if W.upper j = 2 then .min (W.left j) else .max (W.left j)

variable (W W') in
/-- The strand `x` corresponds to the strand `x'`: the homeomorphism `ψ` carries its edge and the
faces on its sides to those of `x'`. Here `true` keeps the sides and `false` exchanges them. -/
def Corresponds (V V' : Set ℕ) (ψ : ℂ ≃ₜ ℂ) (s : Bool) (x x' : ℕ × ℕ) : Prop :=
  x ∈ W.strandIndex ∧ x' ∈ W'.strandIndex ∧ ψ '' W.component V x = W'.component V' x' ∧
    ψ '' W.face (W.gap x.1 (bif s then x.2 else x.2 + 1)) = W'.face (W'.gap x'.1 x'.2) ∧
    ψ '' W.face (W.gap x.1 (bif s then x.2 + 1 else x.2)) = W'.face (W'.gap x'.1 (x'.2 + 1))

variable (W W') in
/-- The vertex number `j` corresponds to the vertex number `j'` when its ends, and the corners
between them, are numbered from `a` on and those of the other one from `a'` on. -/
def CornersCorrespond (V V' : Set ℕ) (ψ : ℂ ≃ₜ ℂ) (a a' j j' : ℕ) : Prop :=
  W.upper j = W'.upper j' ∧
    (∀ m < W.upper j, ∀ m' < W.upper j, (a + m) % W.upper j = (a' + m') % W.upper j →
      ψ '' W.component V (j + 1, W.left j + m) = W'.component V' (j' + 1, W'.left j' + m') ∧
      ψ '' W.face (W.gap (j + 1) (W.left j + m)) = W'.face (W'.gap (j' + 1) (W'.left j' + m'))) ∧
    (W.upper j = 0 → ψ '' W.face (W.gap j (W.left j)) = W'.face (W'.gap j' (W'.left j')))

end Skein.WebDrawing.Numbers
