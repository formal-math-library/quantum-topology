import Canon.Other.Proofs.KnotPolynomial.JonesSlopes
import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Knot.Families.Montesinos
import Canon.Other.Proofs.Knot.Sphere.IteratedTorusKnot
import Canon.Other.Proofs.Lemmas.KnotPolynomial.IteratedTorusSlopes

/-!
# Proof of the slope conjectures for iterated torus knots
-/

noncomputable section

namespace Canon

/-- Iterated torus knots satisfy the slope conjecture and, with their mirror images, the strong
slope conjecture on every branch.

Route: induction on cablings. Formula for the cable:
`CableFormula.coloredJones_eq_of_represents_satellite`; degrees (Proposition 3.2, Theorems 3.4 and
3.9): `CableDegree.exists_branch` through `CableDegree.IsBranched.cable`; surfaces (Theorem 2.2,
Corollary 2.8): `CableSurface.StraightSurface.horizontal` and `CableSurface.cablingAnnulus`, built
and shown injective directly with no classification of surfaces in cable spaces; the first knotted
step uses a fibre of the torus knot exterior; adequacy is not used, the unknot starts the
induction. -/
theorem slopeConjecture_iteratedTorusKnot_proved (K : Knot)
    (hK : Knot.IsIteratedTorusKnot K) :
    K.SatisfiesSlopeConjecture ∧ K.HasMaxDegreeSurfaces ∧
      Knot.HasMaxDegreeSurfaces ⟨K.1.mirror, K.2⟩ :=
  hK.slopeConjectures

end Canon

end
