/-
The axes of the handles on the surfaces of holomorphic discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaisedHandle

/-!
# The axes of the handles

Behind the edges of its pages the surface of each holomorphic disc goes on along the axis of a
handle. All discs have the same functions there: the points of the axis, the frames of its normal
planes and the coefficients of a wall.

## Main definitions

* `SeibergWitten.HeegaardPlug.EdgeAxis`: functions on the axis of a handle.
* `SeibergWitten.HeegaardPlug.EdgeAxis.IsAxis`: they are explicit on the ray, and bounded.
* `SeibergWitten.HeegaardPlug.AlignedField.axisPlace`: the places of the points of the axes.
* `SeibergWitten.HeegaardPlug.edgePlaces`: places on a strip, from the distances to its edges.
-/

open Complex
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}

/-- What the surfaces of all discs have in common on the axis of a handle: the points of the axis,
the frames of the normal planes and the coefficients of the walls, as functions of the time. -/
structure EdgeAxis (w d : ℝ) where
  /-- The points of the axis. -/
  point : ℝ → ℝ
  /-- The frames of the normal planes. -/
  frame : Handle w d → ℝ → ℂ →L[ℝ] ℂ
  /-- The coefficient of the wall. -/
  mass : Handle w d → ℝ → ℝ
  /-- The shear of the wall. -/
  shear : Handle w d → ℝ → ℝ

/-- The points of `Γ` run along the axis of the handle `H`, and those with negative numbers come
from its ray. There the frames and the walls are explicit, for all handles that differ from `H` by a
barrier from `a₁` to `b₁`. Behind the barrier the walls are bounded. -/
structure EdgeAxis.IsAxis (H : Handle w d) (a₁ b₁ : ℝ) (j : Fin g ⊕ Fin g) (Γ : EdgeAxis w d) :
    Prop where
  continuous_point : Continuous Γ.point
  strictMono : StrictMono Γ.point
  point_zero : Γ.point 0 = H.radius 0
  exists_point : ∃ τ ≤ 0, Γ.point τ = H.tubeLength - 1 / 2
  ray {H' : Handle w d} (hH : H.IsRaised H' a₁ b₁) (τ : ℝ) (hτ : Γ.point τ ≤ H.tubeLength - 1 / 2) :
    Γ.mass H' τ = H'.rate (Γ.point τ) ∧ Γ.shear H' τ = 0 ∧
      (∀ y : ℂ, Γ.frame H' τ y = y.re + zeroSign j * y.im * I) ∧
        ∀ τ' ≤ τ, Γ.point τ' = Γ.point τ + (τ' - τ)
  exists_abs_le : ∃ C, ∀ H' : Handle w d, H.IsRaised H' a₁ b₁ → ∀ τ ≤ 0, b₁ ≤ Γ.point τ →
    |Γ.mass H' τ| ≤ C ∧ |Γ.shear H' τ| ≤ C

/-- The place of the point with the number `τ` on the axis of the handle `j`, as a distance from the
edge of the pages on the wide strip. Behind the edge it is negative. -/
def AlignedField.axisPlace {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε δ μ B : ℝ}
    {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} (N : AlignedField F A H P ν ε δ μ B) (τ : Fin g ⊕ Fin g → ℝ)
    (j : Fin g ⊕ Fin g) : ℝ :=
  (μ * τ j - N.delay j) / (1 - 2 * ε)

/-- The places on a strip whose distances from the edges are `x`. The handles `.inr i` belong to the
left edge (`false`), and the handles `.inl i` to the right one (`true`). -/
def edgePlaces (x : Fin g ⊕ Fin g → ℝ) (i : Fin g) (e : Bool) : ℝ :=
  if e then 1 - x (.inl i) else x (.inr i)

end SeibergWitten.HeegaardPlug
