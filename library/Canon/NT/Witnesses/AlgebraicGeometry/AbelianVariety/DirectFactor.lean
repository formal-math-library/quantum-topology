import Canon.AlgebraicGeometry.AbelianVariety.DirectFactor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open CategoryTheory AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.DirectFactor

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective plane `Proj ℚ[X, Y, Z]` over `Spec ℚ`, the proper ambient of the Weierstrass
cubic: a carrier on which the group-object structure the model needs is not available. -/
noncomputable def planeQ : Over (Spec (.of ℚ)) :=
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ _)))

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.DirectFactor
