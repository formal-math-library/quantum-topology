import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Cohomology of roots of unity of affine spaces

## Main results

* `EtaleCohomology.UnitsResolution.isTorsionEquiv_mvPolynomial`: the projection from an affine space
  over a ring is an equivalence.
-/

universe u v

namespace StatementNotions.EtaleCohomology.UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {F : Type u} [Field F]
  [IsAlgClosed F] [Algebra k F] {N : ℕ}

/-- **Homotopy invariance**: an algebra over an algebraically closed field and the affine space over
it have the same cohomology of roots of unity. -/
theorem isTorsionEquiv_mvPolynomial (hN : (N : F) ≠ 0) (A : Type u) [CommRing A] [Algebra k A]
    [Algebra F A] [IsScalarTower k F A] (ι : Type u) [Finite ι] :
    J.IsTorsionEquiv N (IsScalarTower.toAlgHom k A (MvPolynomial ι A)) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e h =>
    convert (FlasqueComplex.isTorsionEquiv_algEquiv
      ((MvPolynomial.renameEquiv A e).restrictScalars k)).comp h
    exact AlgHom.ext fun a ↦ ((MvPolynomial.renameEquiv A e).commutes a).symm
  | h_empty =>
    convert FlasqueComplex.isTorsionEquiv_algEquiv
      ((MvPolynomial.isEmptyAlgEquiv A PEmpty).symm.restrictScalars k)
    exact AlgHom.ext fun a ↦ ((MvPolynomial.isEmptyAlgEquiv A PEmpty).symm.commutes a).symm
  | h_option h =>
    rename_i α _
    convert (FlasqueComplex.isTorsionEquiv_algEquiv
      ((MvPolynomial.optionEquivLeft A α).symm.restrictScalars k)).comp
        ((FlasqueComplex.isTorsionEquiv_restrictScalars_iff.1
          ((J.restrictScalars F).isTorsionEquiv_CAlgHom hN (MvPolynomial α A))).comp h)
    exact AlgHom.ext fun a ↦ ((MvPolynomial.optionEquivLeft A α).symm.commutes a).symm

end StatementNotions.EtaleCohomology.UnitsResolution
