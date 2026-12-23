import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Manifold.Isotopy

/-!
# Cables of knots in the three-sphere

The `(p, q)`-cable winds `q` times along the companion and `p` times around it, measured by the
preferred longitude.
-/

noncomputable section

namespace Canon

/-- A point of the boundary torus, pushed half-way towards the core circle. -/
def halfwayMap (x : Torus) : SolidTorus :=
  (x.1, ⟨midpoint ℝ 0 (x.2 : ℂ), by simp [midpoint_eq_smul_add, Circle.norm_coe]; norm_num⟩)

/-- The `(p, q)` curve on the concentric torus of radius one half in the solid torus: `q` times
along the core and `p` times around it.

-/
def cablePattern (p q : ℤ) : Set SolidTorus := halfwayMap '' Set.range (torusCurve p q)

/-- `K` is the `(p, q)`-cable of `C`: the image of the `(p, q)` curve under an
orientation-preserving tube about `C` whose longitude is the preferred one, up to ambient
isotopy.

-/
def IsCable (p q : ℤ) (C K : Set SphereThree) : Prop :=
  IsCoprime p q ∧ ∃ τ : SolidTorus → SphereThree, IsOrientationPreservingTube τ ∧
    IsSeifertFramed τ ∧ tubeCore τ = C ∧ AreAmbientIsotopic (τ '' cablePattern p q) K

end Canon
