/-
Presentations of the group of a Seifert fibred manifold marked at a regular tube.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.Relators
import Canon.Manifold3.FibredTube
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Marked presentations

The generators of the group of a Seifert fibred manifold are loops off the core of a positive
regular tube, where the relators of the cone points already hold.  In the coordinates of the tube
the fibre `h` runs in the positive direction of the circle, and the relator of the base times
`h ^ (-b)` is the positive meridian of the tube.

## Main definitions

* `NormalSurfaces.SeifertClass.MarkedPresentation`: the data.

This file contains auxiliary definitions only.
-/

open Manifold3
open scoped Manifold unitInterval

noncomputable section

universe u

namespace NormalSurfaces.SeifertClass

/-- A presentation of the group of a Seifert fibred manifold by normalised invariants, marked at
a positive regular tube. -/
structure MarkedPresentation {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M) (ε : Bool) (g : ℕ) {r : ℕ}
    (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) where
  /-- The regular tube. -/
  tube : S.FibredTube
  α_eq : tube.α = 1
  isPositive : tube.IsPositive o
  /-- The base point, off the core. -/
  basePoint : ↥(tube.coreᶜ)
  /-- The point of the boundary torus with both coordinates one. -/
  torusPoint : ↥(tube.coreᶜ)
  torusPoint_eq : (torusPoint : M) = tube.boundaryPoint (1, 1)
  /-- The tether to the boundary torus. -/
  tether : Path basePoint torusPoint
  /-- The fibre on the torus. -/
  torusFibre : Path torusPoint torusPoint
  torusFibre_eq : ∀ t : I, (torusFibre t : M) = tube.boundaryPoint
    (Circle.exp (2 * Real.pi * (t : ℝ)) ^ tube.p, Circle.exp (2 * Real.pi * (t : ℝ)))
  /-- The positive meridian. -/
  meridian : Path torusPoint torusPoint
  meridian_eq : ∀ t : I, (meridian t : M) = tube.boundaryPoint
    (Circle.exp (2 * Real.pi * (t : ℝ)), 1)
  /-- The loops of the generators and of the fibre, as classes off the core. -/
  gen : Option (Gen ε g r) → FundamentalGroup ↥(tube.coreᶜ) basePoint
  gen_none : gen none = FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((tether.trans torusFibre).trans tether.symm))
  lift_conj : ∀ a : Gen ε g r, FreeGroup.lift gen (FreeGroup.of (some a) * fibreGen *
    (FreeGroup.of (some a))⁻¹ * fibreGen ^ (-(baseSign a : ℤ))) = 1
  lift_coneWord : ∀ i, FreeGroup.lift gen (liftWord (coneWord ε g α i) * fibreGen ^ β i) = 1
  lift_baseWord : FreeGroup.lift gen (liftWord (baseWord ε g r) * fibreGen ^ (-b)) =
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((tether.trans meridian).trans tether.symm))
  /-- The presentation. -/
  presentation : SeifertGroup ε g α β b ≃* FundamentalGroup M (basePoint : M)
  presentation_of : ∀ a, presentation (PresentedGroup.of a) =
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ basePoint (gen a)

end NormalSurfaces.SeifertClass
