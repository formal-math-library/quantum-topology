/-
Exact fields whose lines are bent by adding one-forms along them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# Bent lines

To bend the lines of an exact field one adds a one-form that is given in coordinates along the
lines. The frame stays the same.

## Main definition

* `SeibergWitten.HeegaardPlug.ExactField.IsBent`: a field with a one-form added along its lines.
-/

open Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The exact field `G` is `N` with one-forms added along the lines `n`. In the coordinates
`(x + i y, t)` on the sets `D j` they are `a dx + b dt` with `(a, b) = f j`. -/
structure ExactField.IsBent {J : Type*} (N : ExactField o) (n : J → ℂ × ℝ → M)
    (D : J → Set (ℂ × ℝ)) (f : J → ℂ × ℝ → ℝ × ℝ) (G : ExactField o) : Prop where
  frame_eq : G.frame = N.frame
  form_eq (x : M) (hx : x ∉ ⋃ j, n j '' D j) : G.form x = N.form x
  form_apply (j : J) (p : ℂ × ℝ) (hp : p ∈ D j) (u : ℂ × ℝ) :
    G.form (n j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u) =
      N.form (n j p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u) +
        ((f j p).1 * u.1.re + (f j p).2 * u.2)

end SeibergWitten.HeegaardPlug
