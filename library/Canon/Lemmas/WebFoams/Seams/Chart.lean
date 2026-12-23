/-
Charts of 4-dimensional bifolds along seams: quotients by the Klein four-group.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerConformal

/-!
# Charts along seams

Along a seam a bifold in normal coordinates is the line times the quotient of space by the Klein
four-group.  The quotient map is the corner map, followed by the radial extension of a Lorentz map
that varies along the seam.

## Main definitions

* `WebFoams.IsFutureLorentz`: Lorentz maps that preserve the future.
* `WebFoams.seamMap`: the quotient map with a family of Lorentz maps.
* `WebFoams.IsSeamAt`: charts that are such a quotient map in smooth coordinates.
-/

open scoped Manifold ContDiff Topology
open Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

/-- Linear maps of time and space that preserve the Lorentz form and the future. -/
def IsFutureLorentz (L : (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)) : Prop :=
  (∀ a b, lorentz (L a) (L b) = lorentz a b) ∧ ∀ x : Coord 3, x ≠ 0 → 0 < (L (‖x‖, x)).1

/-- The quotient of the line times space by the Klein four-group, with Lorentz maps that vary along
the line. -/
def seamMap (L : ℝ → (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)) (p : ℝ × Coord 3) : ℝ × Coord 3 :=
  (p.1, radial (L p.1) (corner p.2))

/-- Smooth families of Lorentz maps near a point of the line. -/
def IsLorentzFamilyAt (L : ℝ → (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ L s ∧ IsFutureLorentz (L s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At the point `x` over a seam the map `f` is the quotient by the Klein four-group in smooth
coordinates. -/
def IsSeamAt (I : ModelWithCorners ℝ E H) (f : Coord 4 → M) (x : Coord 4) : Prop :=
  ∃ (φ : ℝ × Coord 3 → Coord 4) (ψ : ℝ × Coord 3 → M)
    (L : ℝ → (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)),
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × Coord 3) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧ φ 0 = x ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × Coord 3) I ∞ ψ 0 ∧ IsLorentzFamilyAt L 0 ∧
        ∀ᶠ p in 𝓝 0, f (φ p) = ψ (seamMap L p)

end WebFoams
