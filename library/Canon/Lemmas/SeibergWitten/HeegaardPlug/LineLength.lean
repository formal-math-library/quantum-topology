/-
The lengths of the lines of a plug from zero to zero.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# The action of a tuple of points

A point in which two curves of a Heegaard diagram meet lies on a line of the plug from one zero of
the field to another one. The integrals of the one-form over these lines are the levels of the
solutions near them.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.lineLength F p`: the integral over the line of the point `p`.
* `SeibergWitten.HeegaardPlug.PlugField.action F x`: the sum over the points of the tuple `x`.
-/

open Manifold
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The integral of the one-form over the line of the point `p`, from zero to zero. -/
def lineLength (F : PlugField o ι a b c thin T L) (p : S) : ℝ :=
  ∫ t in (1 : ℝ)..2, F.form (F.page (p, t)) fun _ =>
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (p, t) ((0 : ℂ), (1 : ℝ))

/-- The sum of the integrals of the one-form over the lines of the points of the tuple `x`. -/
def action (F : PlugField o ι a b c thin T L) (x : SymmetricProductSpace S g) : ℝ :=
  ((SymmetricProductSpace.points x).map F.lineLength).sum

end SeibergWitten.HeegaardPlug.PlugField
