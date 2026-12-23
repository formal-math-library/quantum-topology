import Canon.Lemmas.Soergel.Crossing
import Canon.Published3.Soergel.HochschildCongr

/-!
# Isomorphisms of Hochschild cohomology

A linear equivalence of the underlying modules of two complexes of graded bimodules that commutes
with both actions of the variables and has bidegree `(a, b)` is an isomorphism of graded bimodules
with shifts, and the equivalence of Hochschild cohomologies that the construction of the
invariants of crossings takes from it is the induced isomorphism.

## Main results

* `Published3.Links.IsBimodHom.of_forall_mem_iff`,
  `Published3.Links.IsBimodHom.symm_of_forall_mem_iff`: the equivalence and its inverse are maps of
  graded bimodules.
* `Published3.Links.Crossing.hochschildCohomologyEquiv_eq`: the two isomorphisms agree.
-/

namespace Published3.Links

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {e : M.carrier ≃ₗ[k] N.carrier}
  (hxl : ∀ i m, e (M.xl i m) = N.xl i (e m)) (hxr : ∀ i m, e (M.xr i m) = N.xr i (e m))
  {a b : ℤ} (hpiece : ∀ p q m, m ∈ M.piece p q ↔ e m ∈ N.piece (p + a) (q + b))

include hxl hxr hpiece

/-- An equivalence that commutes with the two actions and carries the pieces onto the pieces
shifted by `(a, b)` is a homomorphism of graded bimodules of bidegree `(a, b)`. -/
theorem IsBimodHom.of_forall_mem_iff : IsBimodHom M N a b e.toLinearMap where
  xl := hxl
  xr := hxr
  mem p q m := (hpiece p q m).1

/-- The inverse of an equivalence that commutes with the two actions and carries the pieces onto
the pieces shifted by `(a, b)` is a homomorphism of graded bimodules of bidegree `(-a, -b)`. -/
theorem IsBimodHom.symm_of_forall_mem_iff : IsBimodHom N M (-a) (-b) e.symm.toLinearMap where
  xl i m := by
    refine e.injective ?_
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hxl, LinearEquiv.apply_symm_apply]
  xr i m := by
    refine e.injective ?_
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hxr, LinearEquiv.apply_symm_apply]
  mem p q m hm := by
    rw [LinearEquiv.coe_coe, hpiece, LinearEquiv.apply_symm_apply, neg_add_cancel_right,
      neg_add_cancel_right]
    exact hm

/-- The equivalence of Hochschild cohomologies that an equivalence of the underlying modules
gives, in the construction of the invariants of crossings, is the isomorphism of Hochschild
cohomologies induced by an isomorphism of graded bimodules with shifts. -/
theorem Crossing.hochschildCohomologyEquiv_eq {p p' q q' : ℤ} (hp : p + a = p') (hq : q + b = q')
    (j : ℤ) :
    Soergel.Crossing.hochschildCohomologyEquiv e hxl hxr hpiece hp hq j =
      hochschildCohomologyCongr (IsBimodHom.of_forall_mem_iff hxl hxr hpiece)
        (IsBimodHom.symm_of_forall_mem_iff hxl hxr hpiece) hp hq j := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective p j q x
  rfl

end Published3.Links
