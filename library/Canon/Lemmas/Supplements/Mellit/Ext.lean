import Canon.Lemmas.Supplements.Mellit.AlternatingMaps
import Canon.Lemmas.Soergel.MellitExt

/-!
# Mellit's Hochschild cohomology as an `Ext` group

Let `A = R ⊗ R` be the tensor product over `k[x_1 + … + x_n]`. The complex with terms `Λ^p V ⊗ A`
is a resolution of `R`, so Mellit's Hochschild cohomology of a term of a complex `M` is the group
`Ext` of `R` by the balanced part of this term, over `A`.

## Main definitions

* `Supplements.Mellit.extEquiv M a j b`: the isomorphism with the group `Ext`.

## Main results

* `Supplements.Mellit.mellitExtMap_extEquiv`: it is compatible with the maps that the differential
  of `M` induces.
-/

open Soergel

noncomputable section

namespace Supplements.Mellit

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- Mellit's Hochschild cohomology is the group `Ext` of the polynomial ring by the balanced part of
the term, over the tensor product of the polynomial ring with itself over `k[x_1 + … + x_n]`. -/
def extEquiv (a j b : ℤ) : hochschildCohomology M a j b ≃ₗ[k] M.mellitExt a j b :=
  (cohomologyEquiv M a j b).symm.trans (M.mellitExtEquiv a j b)

/-- The isomorphism is compatible with the maps that the differential of `M` induces. -/
theorem mellitExtMap_extEquiv (a j b b' : ℤ) (h : b + 1 = b') (x : hochschildCohomology M a j b) :
    M.mellitExtMap a j b b' h (extEquiv M a j b x) =
      extEquiv M a j b' (hochschildMap M a j b b' h x) := by
  obtain ⟨y, rfl⟩ := (cohomologyEquiv M a j b).surjective x
  rw [hochschildMap_cohomologyEquiv, extEquiv, extEquiv, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    M.mellitExtMap_mellitExtEquiv]

end Supplements.Mellit

end
