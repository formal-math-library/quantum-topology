/-
Modules over differential operators on a space with an action of a reductive group.
-/
import Canon.Lemmas.MainEquivalence.Covectors.InverseImage
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields
import Canon.Lemmas.MainEquivalence.Irregular.FunctionRep
import Canon.MainEquivalence.IntegrableModule

/-!
# Irregular modules on a space with an action

A reductive group acts on a smooth affine variety, and with it the Lie algebra by vector fields. A
module over the differential operators is irregular if on each of its covectors some lowering vector
vanishes.

## Main definitions

* `HopfAlgebra.TriangularFrame.IsIrregular`
-/

noncomputable section

universe u

open scoped TensorProduct
open CategoryTheory RootPairing DerivedGeometry DerivedGeometry.SmoothCrystals

namespace HopfAlgebra.TriangularFrame

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : D.Base} (F : TriangularFrame φ b)
  {R : Type u} [CommRing R] [Algebra k R] {P : RightComodule k H R} (hP : P.IsAlgebraCoaction)

variable [CharZero k] {A : Type u} [CommRing A] [Algebra k A]

/-- **Irregular modules**: on every covector of the module the product of the fields of the lowering
vectors `F.f i` is zero. An algebra `A` acts on the module. Covectors are taken on the open sets
`Spec B` of the space with coordinates. -/
def IsIrregular [Fintype b.support] [Algebra.Smooth k R]
    {L : ModuleCat.{u} (differentialOperators k R)} (β : A →ₐ[k] End L) : Prop :=
  ∀ (g : R) (B : Type u) [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [IsLocalization.Away g B] (n : ℕ) (e : CoordinateSystem k B (Fin n))
    (β' : A →ₐ[k] End ((inverseImage k R B).obj L)) (v : b.support → Derivation k B B)
    (K : Type u) [Field K] (q : A ⊗[k] B →+* K) (η : Fin n → K),
    (∀ a, β' a = (inverseImage k R B).map (β a)) →
    (∀ i r, v i (algebraMap R B r) = algebraMap R B (hP.field (F.f i) r)) →
    e.IsCharacteristic β' q η → ∏ i, ∑ j, q (1 ⊗ₜ v i (e.coord j)) * η j = 0

end HopfAlgebra.TriangularFrame
