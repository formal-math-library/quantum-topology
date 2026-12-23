/-
Coordinates of a Heegaard surface near a curve, given by the flat ball about a zero.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field

/-!
# The collar of a zero

The lines of a field of the plug that start near a curve of the diagram run through the flat ball
about the zero that belongs to the curve. The angle and the area that they have there are
coordinates of the Heegaard surface near the curve.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsCollar`: coordinates near a simple closed curve.
* `SeibergWitten.HeegaardPlug.flatPoint`: the points of the lines in the flat ball.
* `SeibergWitten.HeegaardPlug.PlugField.HasCollar`: the coordinates given by a zero.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The map `P` gives coordinates `x + i y` with `|y| < δ` of the surface near the simple closed
curve `C`, which has the equation `y = 0`. The number `x` is given up to multiples of `w`. -/
structure IsCollar (C : Set S) (w δ : ℝ) (P : ℂ → S) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P {z | |z.im| < δ}
  injective_mfderiv (z : ℂ) (hz : |z.im| < δ) : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)
  eq_iff (z z' : ℂ) (hz : |z.im| < δ) (hz' : |z'.im| < δ) :
    P z = P z' ↔ ∃ n : ℤ, z' = z + n * w
  mem_iff (z : ℂ) (hz : |z.im| < δ) : P z ∈ C ↔ z.im = 0
  subset : C ⊆ P '' {z | z.im = 0}

/-- The point of the flat ball about a zero at the distance `R` from the axis, on the line with the
angle `2 π x / w` and the area `y` for `z = x + i y`. -/
def flatPoint (σ ρ w R : ℝ) (z : ℂ) : ℂ × ℝ :=
  (R * exp (2 * π * z.re / w * I), σ * w * z.im / (π * ρ ^ 2 * R ^ 2))

/-- The lines through the pages near the curve `C` run through the flat ball `f`, and `P` gives
coordinates near `C` in which the two-form is `dx dy`. -/
structure PlugField.HasCollar (F : PlugField o ι a b c thin T L) (σ w δ R₀ : ℝ)
    (f : OpenPartialHomeomorph (ℂ × ℝ) M) (C : Set S) (P : ℂ → S) : Prop where
  isCollar : IsCollar C w δ P
  exists_page_eq (z : ℂ) (R : ℝ) (hR : 0 < R) (hR₀ : R ≤ R₀) (hz : |z.im| < δ * R ^ 2) :
    flatPoint σ F.scale w R z ∈ f.source ∧ ∃ t : ℝ, (P z, t) ∈ F.page.source ∧
      F.page (P z, t) = f (flatPoint σ F.scale w R z)
  extDeriv_apply (z : ℂ) (t : ℝ) (hz : |z.im| < δ) (ht : (P z, t) ∈ F.page.source) :
    let v (u : ℂ) : TangentSpace (𝓡 3) (F.page (P z, t)) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, t)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z u, (0 : ℝ))
    extDeriv (𝓡 3) F.form (F.page (P z, t)) ![v 1, v I] = 1

end SeibergWitten.HeegaardPlug
