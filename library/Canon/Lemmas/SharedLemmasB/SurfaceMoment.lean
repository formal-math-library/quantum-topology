import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli

/-!
# The moment map of a closed surface and its comorphism

The map that sends a tuple of `2 g` elements of a group to the product of their commutators is
`LieGroup.surfaceMomentMap` for a surface with one boundary circle.  For an affine group, given by
its functions, `ChainFactorization.ClassicalCharacterVariety.momentMap` is the comorphism of this
map.  The two agree on the points of the group with values in any algebra.

## Main results

* `SharedLemmasB.SurfaceMoment.surfaceMomentMap_eq`: the value of the map at a tuple of points is the
  point of the comorphism.
-/

open AffineGroup ChainFactorization.ClassicalCharacterVariety

namespace SharedLemmasB.SurfaceMoment

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {A : Type*} [CommRing A] [Algebra ℂ A] {g : ℕ}

/-- **The two moment maps agree.**  At a tuple of points of an affine group, with values in any
algebra, the product of the commutators is the point given by the comorphism of the moment map. -/
theorem surfaceMomentMap_eq (ρ : Loops g → Points ℂ H A)
    (c : Fin 0 → Points ℂ H A × Points ℂ H A) :
    LieGroup.surfaceMomentMap (fun i => (ρ (.inl i), ρ (.inr i)), c) 0 =
      Points.of ((framedLift ρ).comp (momentMap H g)) := by
  rw [framedLift_comp_momentMap, Points.of_hom, LieGroup.surfaceMomentMap, Fin.cons_zero,
    List.ofFn_zero, List.prod_nil, one_mul, commutatorProduct]

end SharedLemmasB.SurfaceMoment
