import Canon.Lemmas.Soergel.BottSamelson
import Canon.Published3.Soergel.BottSamelsonCohomology

/-!
# The bimodule `B_i` and its Hochschild cohomology

The elements of the official bimodule `B_i` are the tensors with which the proofs compute, and the
isomorphism with which they compute its Hochschild cohomology is the inverse of the official one.
-/

open Soergel BimoduleComplex TensorProduct

namespace Published3.Links.BottSamelson

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- **The elements of `B_i`** are tensors of polynomials over the invariant ones: the identification
of the proofs is the identity. -/
theorem toTensor_apply (m : (soergel k n i).carrier) : Soergel.BottSamelson.toTensor k n i m = m :=
  rfl

/-- **The Hochschild cohomology of `B_i`**: the isomorphism of the proofs takes the class that the
official one attaches to a family of polynomials back to this family. -/
theorem hochschildCohomologyEquiv_bottSamelsonCohomology (a j : ℤ)
    (f : Published3.Soergel.BottSamelsonFamily k n i a j) :
    Soergel.BottSamelson.hochschildCohomologyEquiv k n i a j
      (Published3.Soergel.bottSamelsonCohomology k n i a j f) = f := by
  have h : Published3.Soergel.bottSamelsonCochain k n i f =
      Soergel.BottSamelson.lift k n i f.value := by
    funext S
    rw [Published3.Soergel.bottSamelsonCochain, Soergel.BottSamelson.lift]
    split_ifs
    · rfl
    · rfl
    · exact sub_zero _
  funext S
  refine Subtype.ext ?_
  have h1 := Soergel.BottSamelson.classMap_lift k n i f.value S.1
  rw [← h] at h1
  exact h1.trans (dif_pos S.2)

end Published3.Links.BottSamelson
