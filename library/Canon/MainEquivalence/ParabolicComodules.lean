import Canon.Lemmas.AffineGroup.Cohomological.Dimension
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.DerivedGeometry.Representation.CharacterLine
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Representations of a parabolic subgroup

Let `P` be the attractor of a one-parameter group `l` of a torus in an affine group `G`. The
representations of `P` have weights under `l`. Among them are those of `G`, twisted by powers of a
character `g` of `P`. They give all of them if `g` extends to a function on `G` that is invertible
exactly on the open cell `N P`, where `N` is the opposite subgroup.

## Main definitions

* `MainEquivalence.HasWeightsLE`: a bound on the weights of a representation.
* `MainEquivalence.parabolicCocharacter`: the one-parameter group `l`, in `P`.
* `MainEquivalence.twistedRestriction`: a representation of `G` as one of `P`, with a twist.
* `MainEquivalence.IsCellFunction`: functions that cut out the open cell.
* `MainEquivalence.IsKernelClass`: classes closed like the kernel of an exact functor.
-/

noncomputable section

universe u

open CategoryTheory Limits HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

/-- The weights of a comodule under the one-parameter group `ψ` are at most `w`. -/
def HasWeightsLE {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
    (ψ : A →ₐc[k] AddMonoidAlgebra k ℤ) (w : ℤ) (N : Comod.{u, u, u} k A) : Prop :=
  ∀ n, w < n → ∀ v : N, (FDComod.weightFunctional ψ n).lTensor N (N.coact v) = 0

/-- The closure properties of the objects killed by an exact functor to a triangulated category that
keeps coproducts: with two terms of a short exact sequence, the class contains the third. -/
structure IsKernelClass {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C]
    (Z : ObjectProperty C) : Prop where
  of_retract {M N : C} (h : Retract M N) (hN : Z N) : Z M
  of_shortExact₁ {S : ShortComplex C} (hS : S.ShortExact) (h₂ : Z S.X₂) (h₃ : Z S.X₃) : Z S.X₁
  of_shortExact₂ {S : ShortComplex C} (hS : S.ShortExact) (h₁ : Z S.X₁) (h₃ : Z S.X₃) : Z S.X₂
  of_shortExact₃ {S : ShortComplex C} (hS : S.ShortExact) (h₁ : Z S.X₁) (h₂ : Z S.X₂) : Z S.X₃
  sigma {ι : Type u} (F : ι → C) (hF : ∀ i, Z (F i)) : Z (∐ F)

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ)

/-- The functions on the attractor of a one-parameter group. -/
abbrev ParabolicFunctions : Type u := H ⧸ attractorIdeal (innerAction φ) l

/-- The one-parameter group `l`, in its attractor. -/
def parabolicCocharacter : ParabolicFunctions φ l →ₐc[k] AddMonoidAlgebra k ℤ :=
  (AddMonoidAlgebra.mapDomainBialgHom k l).comp ((leviTorus φ l).comp
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction φ) l)))

variable {φ l} in
/-- A representation of the group, restricted to the attractor and twisted by a character. -/
def twistedRestriction (V : Comod.{u, u, u} k H) (g : GroupLike k (ParabolicFunctions φ l)) :
    Comod.{u, u, u} k (ParabolicFunctions φ l) :=
  Comod.tensorObj
    (DerivedGeometry.ComoduleComplex.restrictComod (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction φ) l)) V)
    (DerivedGeometry.characterLine g.1 g.2 0).toComod

/-- A function `d` on the group that restricts to the character `g` of the attractor `P` of `l`, is
invariant under left translations by the subgroup `N` of the points with limit `1` for `-l`, and is
invertible only at the points of `N P`. -/
structure IsCellFunction (d : H) (g : GroupLike k (ParabolicFunctions φ l)) : Prop where
  mk_eq : Ideal.Quotient.mk (attractorIdeal (innerAction φ) l) d = g
  pointHom_mul {R : Type u} [CommRing R] [Algebra k R] {u p : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) :
    pointHom (u * p) d = pointHom p d
  exists_mul_eq {R : Type u} [CommRing R] [Algebra k R] {p : Points k H R}
    (hp : IsUnit (pointHom p d)) : ∃ u q : Points k H R,
      (∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) ∧
      (∀ a ∈ attractorIdeal (innerAction φ) l, pointHom q a = 0) ∧ u * q = p

end MainEquivalence

end
