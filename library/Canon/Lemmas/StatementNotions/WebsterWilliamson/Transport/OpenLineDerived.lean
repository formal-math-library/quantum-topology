import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenLine

/-!
# The affine line without the origin, in the derived category

## Main results

* `WebsterWilliamson.OpenLine.subsingleton_single_hom`: the extension by zero of a constant sheaf
  has no sections on the affine line.
* `WebsterWilliamson.OpenLine.nontrivial_derived_hom`: the constant sheaf has sections on the open
  part.
-/

open CategoryTheory DerivedCategory StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.OpenLine

open QuotientStack

variable (k : Type) [Field k] [Fintype k] {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
  (θ : Aut M) (m : ℕ)

/-- The extension by zero of a constant sheaf on the affine line without the origin has no sections
on the affine line. -/
theorem subsingleton_single_hom : Subsingleton ((Plus.singleFunctor _ 0).obj (freeSystem k R m) ⟶
    (Plus.singleFunctor _ 0).obj ((restriction k R).leftAdjoint.obj
      ((restriction k R).obj (Weil.constantSystem (baseLine k) k θ)))) := by
  have : Subsingleton (freeSystem k R m ⟶ (restriction k R).leftAdjoint.obj
      ((restriction k R).obj (Weil.constantSystem (baseLine k) k θ))) :=
    subsingleton_of_forall_eq 0 eq_zero_of_hom
  exact (Functor.FullyFaithful.ofFullyFaithful
    (Plus.singleFunctor _ 0)).homEquiv.symm.subsingleton

/-- The constant sheaf on the affine line without the origin has sections. -/
theorem nontrivial_derived_hom [Nontrivial (M.obj (.op m))] :
    Nontrivial ((restriction k R).mapDerivedPlus.obj
      ((Plus.singleFunctor _ 0).obj (freeSystem k R m)) ⟶ (Plus.singleFunctor _ 0).obj
        ((restriction k R).obj (Weil.constantSystem (baseLine k) k θ))) := by
  have := nontrivial_hom (k := k) (θ := θ) (m := m)
  exact (((singlePlusIso (restriction k R)).app _).homFromEquiv.trans
    (Functor.FullyFaithful.ofFullyFaithful (Plus.singleFunctor _ 0)).homEquiv.symm).nontrivial

end WebsterWilliamson.OpenLine
