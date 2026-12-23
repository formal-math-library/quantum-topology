import Canon.Lemmas.MainEquivalence.Covectors.Modules
import Canon.Lemmas.MainEquivalence.Frame.CoefficientsPullback
import Canon.Lemmas.MainEquivalence.Frame.CoordinatePullback

/-!
# Covectors of inverse images along smooth maps of algebras

A commutative algebra `A` acts on a module over the differential operators of a smooth algebra. It
then acts on the inverse image along a smooth map, and the covectors of the inverse image are the
pullbacks of those of the module.

## Main results

* `DerivedGeometry.SmoothCrystals.isCharacteristic_withCoefficients_inverseImage_iff`
* `DerivedGeometry.SmoothCrystals.isCharacteristic_action_inverseImage_iff`: the same for algebras
  of endomorphisms.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule TensorProduct.Algebra.module

variable {k R S A : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R] [CommRing A] [Algebra k A]
  {n m : ℕ} (c : CoordinateSystem k R (Fin n)) (e : CoordinateSystem k S (Fin m))

/-- **The characteristic variety with coefficients of an inverse image** along a smooth map consists
of the pullbacks of the covectors in that of the module, for compatible actions of `A`. -/
theorem isCharacteristic_withCoefficients_inverseImage_iff [Algebra.Smooth R S]
    [IsNoetherianRing (A ⊗[k] S)] (M : ModuleCat.{u} (differentialOperators k R))
    [Module k M] [Module A M] [IsScalarTower k A M] [IsScalarTower k (differentialOperators k R) M]
    [SMulCommClass A (differentialOperators k R) M]
    [Module k ((inverseImage k R S).obj M)] [Module A ((inverseImage k R S).obj M)]
    [IsScalarTower k A ((inverseImage k R S).obj M)]
    [IsScalarTower k (differentialOperators k S) ((inverseImage k R S).obj M)]
    [SMulCommClass A (differentialOperators k S) ((inverseImage k R S).obj M)]
    (hA : ∀ (a : A) (x : M), inverseImageUnit S M (a • x) = a • inverseImageUnit S M x)
    {K : Type*} [CommRing K] [IsDomain K] (q : A ⊗[k] S →+* K) (ζ : Fin m → K) :
    (e.differentialFrame.withCoefficients (mulOperator (k := k)).commutes A).IsCharacteristic
      ((inverseImage k R S).obj M) q ζ ↔ ∃ η : Fin n → K,
        (∀ i, ζ i = ∑ l, q (1 ⊗ₜ e.deriv i (algebraMap R S (c.coord l))) * η l) ∧
        (c.differentialFrame.withCoefficients (mulOperator (k := k)).commutes A).IsCharacteristic M
          (q.comp (Algebra.TensorProduct.map (AlgHom.id k A)
            (IsScalarTower.toAlgHom k R S)).toRingHom) η := by
  obtain ⟨a, ha⟩ := c.exists_leftInverse_jacobian e
  let N := (inverseImage k R S).obj M
  let _ : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := ⟨fun r s y => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let ℓ : M →ₗ[R] N :=
    { inverseImageUnit S M with
      map_smul' := fun r x => Eq.trans (TensorProduct.tmul_smul r (1 : S) x) <| Eq.trans
        (algebraMap_smul S r ((1 : S) ⊗ₜ[R] x)).symm
        (inducedAction_mulOperator M (mulOperator_smul M) _ ((1 : S) ⊗ₜ[R] x)).symm }
  have hℓ : IsBaseChange S ℓ := .of_equiv (inverseImageFunctions M).symm fun x => rfl
  exact DifferentialFrame.isCharacteristic_withCoefficients_pullback_iff _ _
    (fun r x => rfl) (fun b y => rfl) hℓ hA (derivOperator_smul_inverseImageUnit c e M) ha q ζ

open ModuleCat in
/-- **Covectors of an inverse image along a smooth map on which an algebra acts** are the pullbacks
of the covectors of the module. -/
theorem isCharacteristic_action_inverseImage_iff [Algebra.Smooth R S] [IsNoetherianRing (A ⊗[k] S)]
    {M : ModuleCat.{u} (differentialOperators k R)} (α : A →ₐ[k] End M)
    (β : A →ₐ[k] End ((inverseImage k R S).obj M))
    (hβ : ∀ a, β a = (inverseImage k R S).map (α a)) {K : Type*} [CommRing K] [IsDomain K]
    (q : A ⊗[k] S →+* K) (ζ : Fin m → K) :
    e.IsCharacteristic β q ζ ↔ ∃ η : Fin n → K,
      (∀ i, ζ i = ∑ l, q (1 ⊗ₜ e.deriv i (algebraMap R S (c.coord l))) * η l) ∧
        c.IsCharacteristic α (q.comp (Algebra.TensorProduct.map (AlgHom.id k A)
          (IsScalarTower.toAlgHom k R S)).toRingHom) η := by
  let _ := actionModule α
  let _ := actionModule β
  have : IsScalarTower k A M := ⟨fun a b x => by
    change (α (a • b)).hom x = a • (α b).hom x
    rw [map_smul]
    rfl⟩
  have : IsScalarTower k A ((inverseImage k R S).obj M) := ⟨fun a b x => by
    change (β (a • b)).hom x = a • (β b).hom x
    rw [map_smul]
    rfl⟩
  have : SMulCommClass A (differentialOperators k R) M := ⟨fun a P x => (α a).hom.map_smul P x⟩
  have : SMulCommClass A (differentialOperators k S) ((inverseImage k R S).obj M) :=
    ⟨fun a P x => (β a).hom.map_smul P x⟩
  refine isCharacteristic_withCoefficients_inverseImage_iff c e M (fun a x => ?_) q ζ
  change _ = (β a).hom _
  rw [hβ]
  rfl

end DerivedGeometry.SmoothCrystals

end
