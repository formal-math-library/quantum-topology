/-
The two-sided polar collar of a round circle is a diffeomorphism onto an open annulus.
-/
import Canon.Lemmas.PlanarDomain.Region
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The polar collar as a diffeomorphism onto an annulus

The two-sided polar collar `(t, w) ↦ a + r κ(t) w` of the circle of centre `a` and radius `r > 0`
is a diffeomorphism of the cylinder `ℝ × S¹` onto the open annulus `r / 2 < ‖z - a‖ < 3 r / 2` of
the complex plane.  When two planar domains are glued along a round circle whose collars on the
two sides are the two halves of a polar collar, this is the smooth bicollar of the seam.

## Main definitions and results

* `PlanarDomain.polarPartialDiffeomorph a hr`: the polar collar as a partial diffeomorphism, with
  inverse `PlanarDomain.polarInv`.
* `PlanarDomain.isLocalDiffeomorph_polar`: the polar collar is a local diffeomorphism.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace PlanarDomain

/-- The open annulus `r / 2 < ‖z - a‖ < 3 r / 2` is open. -/
theorem isOpen_polarAnnulus (a : ℂ) (r : ℝ) :
    IsOpen {z : ℂ | r / 2 < ‖z - a‖ ∧ ‖z - a‖ < 3 * r / 2} := by
  have hc : Continuous fun z : ℂ => ‖z - a‖ := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- The two-sided polar collar of the circle of centre `a` and radius `r > 0`, as a partial
diffeomorphism from the cylinder `ℝ × S¹` to the complex plane: it is defined everywhere, its
image is the open annulus `r / 2 < ‖z - a‖ < 3 r / 2`, and its inverse is `polarInv a r`. -/
def polarPartialDiffeomorph (a : ℂ) {r : ℝ} (hr : 0 < r) :
    PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) (ℝ × Circle) ℂ ∞ where
  toFun := polar a r
  invFun := polarInv a r
  source := univ
  target := {z | r / 2 < ‖z - a‖ ∧ ‖z - a‖ < 3 * r / 2}
  map_source' p _ := norm_polar_sub_mem_Ioo a hr p
  map_target' _ _ := mem_univ _
  left_inv' p _ := polarInv_polar a hr p
  right_inv' _ hz := polar_polarInv a hr hz.1 hz.2
  open_source := isOpen_univ
  open_target := isOpen_polarAnnulus a r
  contMDiffOn_toFun := (contMDiff_polar a r).contMDiffOn
  contMDiffOn_invFun _ hz := (contMDiffAt_polarInv a hr hz.1 hz.2).contMDiffWithinAt

/-- The two-sided polar collar of a round circle is a local diffeomorphism of the cylinder
`ℝ × S¹` into the complex plane. -/
theorem isLocalDiffeomorph_polar (a : ℂ) {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (polar a r) := fun p =>
  ⟨polarPartialDiffeomorph a hr, mem_univ p, fun _ _ => rfl⟩

end PlanarDomain
