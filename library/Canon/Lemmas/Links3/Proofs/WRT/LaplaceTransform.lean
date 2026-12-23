import Canon.Lemmas.WRT.OhtsukiCongruence.Laplace
import Canon.Published3.WRT.OhtsukiCongruence

/-!
# The Gaussian transform of Laurent polynomials

`OhtsukiLaplace.laplace f` is an additive map from Laurent polynomials over the power series to
power series. The official Laplace transform for a surgery is this map as a linear map.

## Main results

* `Published3.Links.LaplaceTransform.laplace_eq`
-/

namespace Published3.Links.LaplaceTransform

/-- **The Gaussian transform** for the framing `f` is the official Laplace transform. -/
theorem laplace_eq (f : ℚ) :
    OhtsukiLaplace.laplace f = (surgeryLaplaceTransform f).toAddMonoidHom :=
  rfl

end Published3.Links.LaplaceTransform
