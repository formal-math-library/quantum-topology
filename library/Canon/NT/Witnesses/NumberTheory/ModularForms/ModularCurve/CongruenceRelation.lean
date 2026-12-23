import Canon.NumberTheory.ModularForms.ModularCurve.CongruenceRelation
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace NT.Witnesses.NumberTheory.ModularForms.ModularCurve.CongruenceRelation

/-- The grading of `𝔽₂[x, y, z]` by total degree, whose `Proj` is `ℙ²_{𝔽₂}`, the ambient of the
first target curve `y²z + xyz = x³ + z³`. -/
abbrev planeGrading : ℕ → Submodule (ZMod 2) (MvPolynomial (Fin 3) (ZMod 2)) :=
  homogeneousSubmodule (Fin 3) (ZMod 2)

/-- The structure morphism `ℙ²_{𝔽₂} → Spec (𝒜 0)` of the probe. -/
def planeToSpecZero : Proj planeGrading ⟶ Spec (.of (planeGrading 0)) :=
  Proj.toSpecZero planeGrading

end NT.Witnesses.NumberTheory.ModularForms.ModularCurve.CongruenceRelation
