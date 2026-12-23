/-
The first twisted homology for trivial coefficients: the abelianised fundamental group tensored
with the coefficients.
-/
import Canon.Lemmas.TwistedAlexander.LiftedResolution
import Canon.Lemmas.TwistedAlexander.Circle
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# The first homology with trivial coefficients

For a pointed space `(X, x₀)` and a representation `A` of its fundamental group on which every
element acts as the identity, the first homology of `X` twisted by `A` is
`π₁(X, x₀)^{ab} ⊗_ℤ A` (`AlgebraicTopology.twistedHomologyOneAddEquivOfIsTrivial`).  For the
circle and the trivial representation on a module `V` this is `V`
(`AlgebraicTopology.circleTwistedHomologyOneAddEquivOfTrivial`).
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicTopology

/-- **The first homology with trivial coefficients.**  For a pointed space `(X, x₀)` and a
representation `A` of its fundamental group on which every element acts as the identity, the
first homology of `X` twisted by `A` is the abelianised fundamental group tensored with the
module of `A`. -/
def twistedHomologyOneAddEquivOfIsTrivial {X : Type u} [TopologicalSpace X] (x₀ : X)
    (k : Type u) [CommRing k] (A : Rep.{u} k (FundamentalGroup X x₀)) [A.IsTrivial] :
    ((universalCoverChains k X x₀).coinvariantsTensorObj A).homology 1 ≃+
      (Additive (Abelianization (FundamentalGroup X x₀))) ⊗[ℤ] A.V :=
  (groupHomologyIsoUniversalCoverHomology k A 1 le_rfl).toLinearEquiv.toAddEquiv.symm.trans
    (groupHomology.H1AddEquivOfIsTrivial A)

/-- The abelianised fundamental group of the circle is infinite cyclic. -/
def circleAbelianizationAddEquiv (z : Circle) :
    Additive (Abelianization (FundamentalGroup Circle z)) ≃+ ℤ :=
  MulEquiv.toAdditiveLeft ((Circle.fundamentalGroupEquiv z).abelianizationCongr.trans
    (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm)

/-- **The first homology of the circle with trivial coefficients.**  The first homology of the
circle twisted by the trivial representation of its fundamental group on a module `V` is `V`. -/
def circleTwistedHomologyOneAddEquivOfTrivial (z : Circle) (k : Type) [CommRing k] (V : Type)
    [AddCommGroup V] [Module k V] :
    ((universalCoverChains k Circle z).coinvariantsTensorObj
        (Rep.trivial k (FundamentalGroup Circle z) V)).homology 1 ≃+ V :=
  (twistedHomologyOneAddEquivOfIsTrivial z k (Rep.trivial k (FundamentalGroup Circle z) V)).trans
    ((TensorProduct.congr (circleAbelianizationAddEquiv z).toIntLinearEquiv
      (LinearEquiv.refl ℤ V)).trans (TensorProduct.lid ℤ V)).toAddEquiv

end AlgebraicTopology
