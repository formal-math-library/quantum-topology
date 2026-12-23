/-
The Schubert basis and the matrices of the nilHecke algebra.
-/
import Canon.Published3.NilHecke.SchubertBasis
import Canon.RingTheory.NilHecke.SchubertBasis

/-!
# The Schubert basis

The Schubert basis of the proofs is the official one.  The proofs map the free algebra on the
generators of the nilHecke algebra to matrices; this is the official homomorphism from the nilHecke
algebra after the projection.

## Main results

* `Published3.Links.schubertBasis_eq`, `Published3.Links.nilHeckeMatrix_mkAlgHom`.
-/

namespace Published3.Links

variable (R : Type*) [CommRing R] [IsDomain R] (n : ℕ)

/-- The Schubert basis of the proofs is the official one. -/
theorem schubertBasis_eq : schubertBasis R n = MvPolynomial.schubertBasis' R n :=
  Module.Basis.eq_of_apply_eq fun w => (Module.Basis.mk_apply _ _ w).trans
    ((congrFun (staircase_eq R n) w).trans (MvPolynomial.schubertBasis'_apply R n w).symm)

/-- The matrix of the class of a noncommutative polynomial in the generators is the matrix that the
proofs give to the polynomial. -/
theorem nilHeckeMatrix_mkAlgHom (a : FreeAlgebra R (Fin (n + 1) ⊕ Fin n)) :
    nilHeckeMatrix R n (RingQuot.mkAlgHom R (NilHeckeAlgebra.Rel R n) a) =
      MvPolynomial.nilHeckeMatrix' R n a := by
  refine DFunLike.congr_fun (f := (nilHeckeMatrix R n).comp (RingQuot.mkAlgHom R _))
    (FreeAlgebra.hom_ext (funext fun x => ?_)) a
  have h : MvPolynomial.nilHeckeMatrix' R n (FreeAlgebra.ι R x) =
      LinearMap.toMatrix (schubertBasis R n) (schubertBasis R n)
        (nilHeckeSymmetricAction R n (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R x))) := by
    rw [schubertBasis_eq]
    have hx (P : MvPolynomial (Fin (n + 1)) R) :
        MvPolynomial.nilHeckeAction R (FreeAlgebra.ι R x) P =
          NilHeckeAlgebra.polynomialRep R n (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R x)) P :=
      (DFunLike.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _) P).symm
    rw [MvPolynomial.nilHeckeAction, FreeAlgebra.lift_ι_apply] at hx
    let b := MvPolynomial.schubertBasis' R n
    refine (FreeAlgebra.lift_ι_apply _ x).trans ?_
    cases x with
    | inl k => exact congrArg (LinearMap.toMatrix b b) (LinearMap.ext fun P => hx P)
    | inr j => exact congrArg (LinearMap.toMatrix b b) (LinearMap.ext fun P => hx P)
  exact h.symm

end Published3.Links
