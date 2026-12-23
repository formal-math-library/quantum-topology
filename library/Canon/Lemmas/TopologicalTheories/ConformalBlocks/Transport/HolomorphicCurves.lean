/-
Families of pointed curves varying holomorphically with a complex parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Basic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyChange

/-!
# Holomorphic families of pointed curves

A smooth family of pointed curves over an open set of the complex plane is holomorphic when its
points stand still, the Beltrami coefficients of its structures against a fixed one are
holomorphic in the parameter at each place, and so are the coordinates at the points.  In such a
family the functions regular off the points can move holomorphically, which makes the expansions
of motions analytic along real segments.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsHolomorphicFamily`: the holomorphic families.
* `FarTopology.ConformalBlocks.PointedCurve.IsHolomorphicInParameter`: families of functions
  holomorphic in the parameter at each point.
-/

noncomputable section

open BordismB Filter Set StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- A smooth family over `U` whose points are fixed and whose coefficients against `C₀` and
coordinates at the points are holomorphic in the parameter at each place. -/
structure IsHolomorphicFamily (c : ℂ → PointedCurve S m) (C₀ : ComplexStructure S.surface)
    (U : Set ℂ) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen U
  /-- The family is smooth. -/
  isSmoothFamily : IsSmoothFamily c
  /-- The points stand still. -/
  point_eq : ∀ s ∈ U, ∀ t ∈ U, ∀ i, (c s).point i = (c t).point i
  /-- The coefficients are holomorphic in the parameter. -/
  differentiableOn_coefficient : ∀ e : atlas ℂ C₀.Curve, ∀ z ∈ e.1.target,
    DifferentiableOn ℂ
      (fun s => Beltrami.coefficientOf (C₀.change (c s).complexStructure) e z) U
  /-- The coordinates at the points are holomorphic in the parameter. -/
  differentiableAt_coord : ∀ i, ∀ s ∈ U, ∀ᶠ q : ℂ × S.surface.carrier in
    𝓝 (s, (c s).point i), DifferentiableAt ℂ (fun t => (c t).coord i q.2) q.1

/-- At each point off the points of the curves the family is holomorphic in the parameter. -/
def IsHolomorphicInParameter (c : ℂ → PointedCurve S m) (U : Set ℂ)
    (f : ℂ → S.surface.carrier → ℂ) : Prop :=
  ∀ s ∈ U, ∀ y ∉ range (c s).point, DifferentiableAt ℂ (fun t => f t y) s

/-- A holomorphic family over a set is one over each smaller open set. -/
theorem IsHolomorphicFamily.mono {c : ℂ → PointedCurve S m} {C₀ : ComplexStructure S.surface}
    {U W : Set ℂ} (h : IsHolomorphicFamily c C₀ U) (hW : IsOpen W) (hWU : W ⊆ U) :
    IsHolomorphicFamily c C₀ W :=
  ⟨hW, h.isSmoothFamily, fun s hs t ht => h.point_eq s (hWU hs) t (hWU ht),
    fun e z hz => (h.differentiableOn_coefficient e z hz).mono hWU,
    fun i s hs => h.differentiableAt_coord i s (hWU hs)⟩

end FarTopology.ConformalBlocks.PointedCurve

end
