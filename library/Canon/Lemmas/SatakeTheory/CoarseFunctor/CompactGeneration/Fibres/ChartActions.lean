import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ConstantAction

/-!
# Actions of Lie algebras through Lie–Rinehart algebras

A Lie algebra `L` over `k` that maps to a Lie–Rinehart algebra `M` over `S` acts on `S` and on the
flat connections over `M`.  These actions satisfy the Leibniz rule over `S` and are linear over `k`.
A Lie algebra that acts on an algebra by derivations acts through its differential operators.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.trivialLieRingModule`: the trivial action on the scalars.
* `SatakeTheory.CoarseFunctor.Fibres.isFlatConnection_of_lieHom`,
  `SatakeTheory.CoarseFunctor.Fibres.isEquivariantModule_of_lieHom`: actions through a homomorphism.
* `SatakeTheory.CoarseFunctor.Fibres.ConstantAction.ofDerivations`: derivations as operators.
-/

noncomputable section

open ClassicalLanglands DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Fibres

section Trivial

variable (L N : Type*) [LieRing L] [AddCommGroup N]

/-- The trivial action of a Lie ring. -/
abbrev trivialLieRingModule : LieRingModule L N where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

variable {L} in
/-- A Lie algebra that acts trivially on the scalars is a Lie–Rinehart ring. -/
theorem lieRinehartRing_of_trivial {k : Type*} [CommRing k] [LieAlgebra k L] [LieRingModule L k]
    (hk : ∀ (x : L) (a : k), ⁅x, a⁆ = 0) : LieRinehartRing k L where
  lie_smul_eq_mul' a b x := by rw [hk, hk, mul_zero]
  leibniz_mul_right' x a b := by rw [hk, hk, hk, smul_zero, zero_mul, add_zero]
  leibniz_smul_right' x y a := by rw [hk, zero_smul, add_zero, lie_smul]

end Trivial

section LieHom

variable {k S L M E : Type*} [CommRing k] [CommRing S] [LieRing L] [LieAlgebra k L] [LieRing M]
  [LieAlgebra k M] [Module S M] [LieRingModule M S] [LieRinehartRing S M] [AddCommGroup E]
  [Module S E] [LieRingModule M E] [IsFlatConnection S M E] {φ : L →ₗ⁅k⁆ M} [LieRingModule L E]
  (hE : ∀ x (e : E), ⁅x, e⁆ = ⁅φ x, e⁆)

include hE

/-- An action through a homomorphism to a Lie–Rinehart algebra satisfies the Leibniz rule. -/
theorem isEquivariantModule_of_lieHom [LieRingModule L S] (hS : ∀ x (s : S), ⁅x, s⁆ = ⁅φ x, s⁆) :
    IsEquivariantModule S L E where
  lie_smul x s e := by rw [hE, hE, hS, IsFlatConnection.lie_smul]

/-- An action through a homomorphism to a Lie–Rinehart algebra is linear over the constants. -/
theorem isFlatConnection_of_lieHom [Algebra k S] [LieRinehartAlgebra k S M] [Module k E]
    [IsScalarTower k S E] [LieRingModule L k] [LieRinehartRing k L]
    (hk : ∀ (x : L) (a : k), ⁅x, a⁆ = 0) : IsFlatConnection k L E where
  smul_lie a x e := by
    rw [hE, hE, map_smul, ← algebraMap_smul S a (φ x), IsFlatConnection.smul_lie, algebraMap_smul]
  lie_smul x a e := by
    have h : ⁅φ x, algebraMap k S a⁆ = 0 := by
      have h := LieRinehartRing.leibniz_mul_right (φ x) (1 : S) 1
      rw [mul_one, one_smul, mul_one, left_eq_add] at h
      rw [Algebra.algebraMap_eq_smul_one, lie_smul, h, smul_zero]
    rw [hE, hE, hk, zero_smul, zero_add, ← algebraMap_smul S a e, IsFlatConnection.lie_smul, h,
      zero_smul, zero_add, algebraMap_smul]

end LieHom

section Derivations

variable {k A C L : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing C] [Algebra k C]
  [Algebra A C] [IsScalarTower k A C] [LieRing L] [LieAlgebra k L] [LieRingModule L k]
  [LieRinehartRing k L] [LieRingModule L A] [LieRingModule L C] [IsFlatConnection k L C]
  [IsEquivariantModule C L C]

/-- Equivariance of an algebra in terms of the structure map. -/
theorem isEquivariantModule_of_algebraMap
    (h : ∀ (x : L) (a : A), ⁅x, algebraMap A C a⁆ = algebraMap A C ⁅x, a⁆) :
    IsEquivariantModule A L C where
  lie_smul x a c := by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← h]
    exact IsEquivariantModule.lie_smul x (algebraMap A C a) c

variable (C) in
/-- An element of a Lie algebra that acts on an algebra by derivations. -/
def lieDerivation (hk : ∀ (x : L) (a : k), ⁅x, a⁆ = 0) (x : L) : Derivation k C C :=
  .mk' { toFun := fun c => ⁅x, c⁆
         map_add' := lie_add x
         map_smul' := fun a c => by
          rw [IsFlatConnection.lie_smul x a c, hk, zero_smul, zero_add, RingHom.id_apply] }
    fun a b => (IsEquivariantModule.lie_smul x a b).trans
      ((add_comm _ _).trans (congrArg _ (mul_comm _ _)))

variable (k A C L) in
/-- The functions of `A` and the derivations of a Lie algebra that acts on an `A`-algebra `C`, in
the differential operators of `C`. -/
def ConstantAction.ofDerivations (hk : ∀ (x : L) (a : k), ⁅x, a⁆ = 0) [IsEquivariantModule A L C] :
    ConstantAction k A L (differentialOperators k C) where
  coeff := (mulOperator (k := k)).toRingHom.comp (algebraMap A C)
  field := AddMonoidHom.mk'
    (fun x => (⟨(lieDerivation C hk x : C →ₗ[k] C), 1, Derivation.isDifferentialOperatorLE_one _⟩ :
      differentialOperators k C)) fun x y => Subtype.ext (LinearMap.ext fun c => add_lie x y c)
  field_smul a x := Subtype.ext (LinearMap.ext fun c =>
    (IsFlatConnection.smul_lie a x c).trans <| (Algebra.smul_def a ⁅x, c⁆).trans <|
      congrArg (· * ⁅x, c⁆) (IsScalarTower.algebraMap_apply k A C a))
  field_lie x y := Subtype.ext (LinearMap.ext fun c => lie_lie x y c)
  field_mul_coeff x a := Subtype.ext (LinearMap.ext fun c => by
    change ⁅x, algebraMap A C a * c⁆ = algebraMap A C a * ⁅x, c⁆ + algebraMap A C ⁅x, a⁆ * c
    rw [← Algebra.smul_def, IsEquivariantModule.lie_smul x a c, add_comm, Algebra.smul_def,
      Algebra.smul_def])

end Derivations

end SatakeTheory.CoarseFunctor.Fibres
