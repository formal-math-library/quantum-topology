import Canon.Lemmas.Soergel.HochschildHomology
import Canon.Published3.Soergel.SymmetricHomology

/-!
# The triply graded homology of a symmetric bimodule

The isomorphisms with which the proofs compute the triply graded homology of a symmetric bimodule
and of the polynomial ring are the inverses of the official one.
-/

open Soergel BimoduleComplex

namespace Published3.Links.SymmetricHomology

variable {k : Type} [CommRing k] {n : ℕ}

/-- **Symmetric bimodules**: the isomorphism of the proofs is the inverse of the official one. -/
theorem tripleHomologyEquivOfSymmetric_eq (M : BimoduleComplex k n) (hx : ∀ i, M.xl i = M.xr i)
    (hd : M.d = 0) (i p b : ℤ) :
    tripleHomologyEquivOfSymmetric M hx hd i p b =
      (Published3.Soergel.symmetricTripleHomology M (funext hx) hd i p b).symm := by
  refine LinearEquiv.ext fun y => ?_
  obtain ⟨m, rfl⟩ :=
    (Published3.Soergel.symmetricTripleHomology M (funext hx) hd i p b).surjective y
  rw [LinearEquiv.symm_apply_apply]
  exact funext fun I => Subtype.ext (dif_pos I.2)

/-- **The polynomial ring**: the isomorphism of the proofs takes the class that the official one
attaches to a family of polynomials back to this family. -/
theorem tripleHomologyRegularEquiv_symmetricTripleHomology (i p : ℤ)
    (m : {I : Finset (Fin n) // (I.card : ℤ) = i} → (regular k n).piece p 0)
    (I : {I : Finset (Fin n) // (I.card : ℤ) = i}) :
    (tripleHomologyRegularEquiv k n i p
      (Published3.Soergel.symmetricTripleHomology (regular k n) rfl rfl i p 0 m) I).1 =
        (m I).1 := by
  have h := tripleHomologyEquivOfSymmetric_eq (regular k n) (fun _ => rfl) rfl i p 0
  exact congrArg Subtype.val (congrFun ((LinearEquiv.congr_fun h _).trans
    (LinearEquiv.symm_apply_apply _ m)) I)

end Published3.Links.SymmetricHomology
