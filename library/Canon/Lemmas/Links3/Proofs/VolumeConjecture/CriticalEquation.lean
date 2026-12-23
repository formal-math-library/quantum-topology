import Canon.Lemmas.VolumeConjecture.SixjPhaseIdentity
import Canon.Published3.Hyperbolic.MurakamiYano

/-!
# The equation for the critical point of a quantum 6j-symbol

The proof of the growth rate of the quantum 6j-symbols names the function whose zeros are the
critical points of the exponent, for half the angles of a tetrahedron.  It is the official function
for the critical points of Murakami and Yano's potential.

## Main result

* `Published3.Links.CriticalEquation.critFun_eq`: the two functions agree.
-/

noncomputable section

namespace Published3.Links.CriticalEquation

/-- The function of the half angles `a, b, z, f, g, w`, with the triads `(a, b, z)`, `(a, f, g)`,
`(b, f, w)` and `(z, g, w)`, is the one of Murakami and Yano for the tetrahedron with these
angles. -/
theorem critFun_eq (a b z f g w y : ℝ) :
    VolumeConjecture.critFun a b z f g w y =
      murakamiYanoCritical ![2 * a, 2 * b, 2 * z, 2 * w, 2 * g, 2 * f] y := by
  simp only [VolumeConjecture.critFun, murakamiYanoCritical, Fin.prod_univ_succ, triangleHalfSum,
    quadrilateralHalfSum]
  simp
  ring_nf

end Published3.Links.CriticalEquation
