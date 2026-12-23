/-
The framing of the binding of an open book by its pages.
-/
import Canon.Knot.Tube
import Mathlib.Analysis.Complex.Circle

/-!
# The page framing

A tube about the binding of an open book frames each component by the pages when its angle is
that of the fibration, so that its parallels are the push-offs into a page.

## Main definition

* `Manifold3.IsPageFramed L π T`: the tube `T` frames the binding `L` by the pages of `π`.
-/

open scoped Manifold

noncomputable section

namespace Manifold3

/-- The tube `T` *frames the binding* `L` *by the pages* of the fibration `π`: in each solid torus
`π` is the angle of the disc coordinate, so that each parallel lies in a page.

See more: ozsvath-szabo-genus-bounds p.16 ; standard
Convention: the framing induced by the page is given by any tube in which the pages are the rays, as every open book has; for any map `π` of a three-manifold to the plane. -/
def IsPageFramed {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (T : Knot.Tube L) : Prop :=
  ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)

end Manifold3
