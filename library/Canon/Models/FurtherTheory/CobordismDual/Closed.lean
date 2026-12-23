/-
Khovanov's field theory on the dual of a formal sum of closed smoothings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandTrace
import Canon.Models.FurtherTheory.CobordismDual.Complexes

/-!
# The field theory on duals

Khovanov's field theory is as large in the degree `q` on the dual of a formal sum of collections of
circles as it is in the degree `-q` on the sum.

## Main definitions

* `FurtherTheory.CobordismDual.dualPartEquiv`: this isomorphism.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan CategoryTheory Limits Opposite

variable {R : Type} [CommRing R]

/-- The complements of the states of degree `d` are the states of degree `-d`. -/
def complState (O : Smoothing 0) {d e : ℤ} (h : e = -d) : O.StatesOfDegree d ≃ O.StatesOfDegree e :=
  (compl_involutive.toPerm (α := Finset O.Loop)).subtypeEquiv fun T => by
    have hT := Finset.card_le_univ T
    change (Fintype.card O.Loop : ℤ) - 2 * T.card = d ↔
      (Fintype.card O.Loop : ℤ) - 2 * (Tᶜ).card = e
    rw [Finset.card_compl]
    omega

/-- The field theory on a formal sum is the product of its values on the summands. -/
noncomputable def partEquivPi (q : ℤ) (M : Mat_ (ShiftedDotted R 0)) :
    haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
    (Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)).obj M ≃ₗ[R]
      ∀ x : M.ι, (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).obj (M.X x) :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  (ModuleCat.biproductIsoPi fun x : M.ι =>
    (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q).obj (M.X x)).toLinearEquiv

/-- The field theory in the degree `q` on a dual is as large as in the degree `-q` on the sum. -/
noncomputable def dualPartEquiv (q : ℤ) (M : Mat_ (ShiftedDotted R 0)) :
    haveI : HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
    (Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval q)).obj
        ((dualMat 0 R).obj (op M)) ≃ₗ[R]
      (Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval (-q))).obj M :=
  (partEquivPi q _).trans ((LinearEquiv.piCongrRight fun x =>
    (ShiftedDotted.closedHomBasis R q (dualObj (M.X x))).equiv
      (ShiftedDotted.closedHomBasis R (-q) (M.X x)) (complState _ (by
        change -q - (M.X x).obj.shift = -(q - -(M.X x).obj.shift)
        ring))).trans (partEquivPi (-q) M).symm)

end CobordismDual

end FurtherTheory
