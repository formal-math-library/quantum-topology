import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.MainEquivalence.Frame.CharacteristicCone
import Canon.Lemmas.MainEquivalence.Frame.Coefficients
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Covectors of modules over the operators on which an algebra acts

A commutative algebra `A` acts on a module over the differential operators of a smooth algebra `R`,
for example by endomorphisms of a crystal. The module is then one over the operators with
coefficients in `A`, and its characteristic variety has points over `A` and `R`.

## Main definition

* `DerivedGeometry.CoordinateSystem.IsCharacteristic`: the covectors in coordinates.

## Main results

* `DerivedGeometry.CoordinateSystem.IsCharacteristic.smul`: multiples of covectors.
* `DerivedGeometry.CoordinateSystem.IsCharacteristic.comp_ringHom`: images under homomorphisms.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry

variable {k R A : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  {N : ModuleCat.{u} (differentialOperators k R)} (β : A →ₐ[k] End N)

/-- A module over the operators as a module over an algebra that acts on it. -/
@[reducible] def actionModule : Module A N :=
  Module.compHom N (N.endRingEquiv.toRingHom.comp β.toRingHom)

open ModuleCat in
/-- A module over the operators as a module over the operators with coefficients in an algebra that
acts on it. -/
@[reducible] def coefficientModule : Module (A ⊗[k] differentialOperators k R) N :=
  letI := actionModule β
  haveI : IsScalarTower k A N := ⟨fun a b x => by
    change (β (a • b)).hom x = a • (β b).hom x
    rw [map_smul]
    rfl⟩
  haveI : SMulCommClass A (differentialOperators k R) N := ⟨fun a P x => (β a).hom.map_smul P x⟩
  TensorProduct.Algebra.module

namespace CoordinateSystem

variable [CharZero k] {n : ℕ} {c : CoordinateSystem k R (Fin n)} {K L : Type*} [CommRing K]
  [IsDomain K] [CommRing L] [IsDomain L] {q : A ⊗[k] R →+* K} {η : Fin n → K}

variable (c q η) in
/-- **Covectors of a module over the operators on which an algebra acts**, at a point of the
spectrum of the algebra and the space: they belong to the characteristic variety of the module over
the operators with coefficients in the algebra. -/
def IsCharacteristic : Prop :=
  letI := coefficientModule β
  (c.differentialFrame.withCoefficients (fun a => (mulOperator (k := k)).commutes a)
    A).IsCharacteristic N q η

variable {β}

/-- **Multiples of covectors** belong to the module. -/
theorem IsCharacteristic.smul (h : c.IsCharacteristic β q η) (a : K) :
    c.IsCharacteristic β q (a • η) := by
  let := coefficientModule β
  exact DifferentialFrame.IsCharacteristic.smul h a

/-- **Images of covectors** under homomorphisms belong to the module. -/
theorem IsCharacteristic.comp_ringHom (h : c.IsCharacteristic β q η) (f : K →+* L) :
    c.IsCharacteristic β (f.comp q) fun l => f (η l) := by
  let := coefficientModule β
  exact DifferentialFrame.IsCharacteristic.comp_ringHom h f

end CoordinateSystem

end DerivedGeometry

end
