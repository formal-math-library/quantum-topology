/-
Seams of foams: radial vector fields and inner products across a seam, and the charts of bifolds
that belong to them.
-/
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LorentzRays
import Canon.Lemmas.WebFoams.Atlas.GermField

/-!
# Charts along seams

Along a seam a bifold in normal coordinates is given by a vector field, which vanishes on the seam,
is the identity across it to first order and is tangent to the facets, and by inner products on the
spaces across the seam.  In coordinates in which the field is radial and the inner products are the
usual ones the foam consists of three rays at each time, and the chart is the corner map with these
rays.  Such fields and inner products may be patched, as they are convex conditions.

## Main definitions

* `WebFoams.seamPoints`: the points of seams of a set in space-time.
* `WebFoams.IsRadialAt`, `WebFoams.IsNormalMetricAt`: the fields and inner products at a seam point.
* `WebFoams.rayQuotient`: the corner map at each time.
* `WebFoams.IsSeamChartAt`: the charts of a field and inner products.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

/-- The points of seams of the set `X`. -/
def seamPoints (X : Set SpaceTime) : Set SpaceTime :=
  {z | ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
    HasLocalModel X z (seamModel d)}

/-- At the seam point `z` the vector field `ε` is radial to first order: it vanishes on the seam, is
the identity across it and is tangent to the facets. -/
structure IsRadialAt (X : Set SpaceTime) (ε : SpaceTime → SpaceTime) (z : SpaceTime) : Prop where
  /-- The field is smooth. -/
  contDiffAt : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ ε y
  /-- It vanishes on the seam. -/
  eq_zero : ∀ᶠ y in 𝓝 z, y ∈ seamPoints X → ε y = 0
  /-- Its derivative is the identity up to tangent vectors of the seam. -/
  fderiv_sub : ∀ᶠ y in 𝓝 z, y ∈ seamPoints X → ∀ v,
    fderiv ℝ ε y v - v ∈ Submodule.span ℝ (tangentConeAt ℝ (seamPoints X) y)
  /-- It is tangent to the facets. -/
  tangent : ∀ᶠ y in 𝓝 z, y ∈ X → ε y ∈ Submodule.span ℝ (tangentConeAt ℝ X y)

/-- At the seam point `z` the bilinear forms `g` give inner products across the seam. -/
structure IsNormalMetricAt (X : Set SpaceTime) (g : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ)
    (z : SpaceTime) : Prop where
  /-- The forms are smooth. -/
  contDiffAt : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y
  /-- They are symmetric. -/
  symm : ∀ᶠ y in 𝓝 z, y ∈ seamPoints X → ∀ v w, g y v w = g y w v
  /-- They are not negative. -/
  nonneg : ∀ᶠ y in 𝓝 z, y ∈ seamPoints X → ∀ v, 0 ≤ g y v v
  /-- Their null vectors are the tangent vectors of the seam. -/
  eq_zero_iff : ∀ᶠ y in 𝓝 z, y ∈ seamPoints X → ∀ v,
    g y v v = 0 ↔ v ∈ Submodule.span ℝ (tangentConeAt ℝ (seamPoints X) y)

/-- The corner map across a seam, with the singular rays in the directions `m s` at the time `s`. -/
def rayQuotient (m : ℝ → Fin 3 → Space) (v : Coord 4) : SpaceTime :=
  (v 0, radial (rayMap (m (v 0))) (corner (spacePart v)))

/-- The map `f` is, in coordinates of its source at `x`, the corner map across the seam of `X`, in
coordinates of space-time in which the field `ε` is radial and the inner product `g` is the usual
one up to scale. -/
def IsSeamChartAt (X : Set SpaceTime) (ε : SpaceTime → SpaceTime)
    (g : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (f : Coord 4 → SpaceTime) (x : Coord 4) :
    Prop :=
  ∃ (φ : Coord 4 → Coord 4) (ψ : SpaceTime → SpaceTime) (m : ℝ → Fin 3 → Space),
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧ φ 0 = x ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ ψ 0 ∧
    ContDiff ℝ ∞ m ∧ (∀ s i, ‖m s i‖ = 1) ∧ (∀ s, Function.Injective (m s)) ∧
    (∀ᶠ v in 𝓝 0, f (φ v) = ψ (rayQuotient m v)) ∧
    (∀ᶠ p in 𝓝 0, ψ p ∈ X ↔ p.2 ∈ rays (m p.1)) ∧
    (∀ᶠ p in 𝓝 0, fderiv ℝ ψ p (0, p.2) = ε (ψ p)) ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ c > 0, ∀ y : Space,
      g (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, y)) (fderiv ℝ ψ (s, 0) (0, y)) = c * ‖y‖ ^ 2

end WebFoams
