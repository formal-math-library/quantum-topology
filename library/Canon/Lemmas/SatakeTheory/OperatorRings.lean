/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.RingTheory.DifferentialFrame

/-!
# The two ring structures on differential operators

The operators on an open set carry the ring structure of a subalgebra and that of the value of a
sheaf of rings. They agree by definition, but a comparison of the two at a concrete open set takes
long. Here the comparison is made for a variable subalgebra, or in two short steps, and turned into
equations.

## Main results

* `SatakeTheory.toSemiring_toRing`, `SatakeTheory.commute_subalgebra`
* `SatakeTheory.toRing_operators`, `SatakeTheory.toSemiring_operators`
* `SatakeTheory.operators_add`, `SatakeTheory.operators_mul`
* `SatakeTheory.exists_frame_of_eq`
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

namespace SatakeTheory

section Subalgebra

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The semiring of a subalgebra is that of its ring. -/
theorem toSemiring_toRing (S : Subalgebra k A) : S.toSemiring = S.toRing.toSemiring :=
  rfl

/-- Elements that commute for the ring structure of a subalgebra commute. -/
theorem commute_subalgebra {S : Subalgebra k A} {a b : S}
    (h : @Commute S (@Distrib.toMul _ (@instDistribOfSemiring _ S.toRing.toSemiring)) a b) :
    Commute a b :=
  h

end Subalgebra

/-- A frame for one ring structure is one for an equal ring structure. -/
theorem exists_frame_of_eq {R D : Type*} [CommRing R] {n : ℕ} {I I' : Ring D} (h : I' = I)
    (Φ : @DifferentialFrame R D _ I' n) : ∃ Φ' : @DifferentialFrame R D _ I n,
      (∀ a, @DifferentialFrame.coeff R D _ I n Φ' a = @DifferentialFrame.coeff R D _ I' n Φ a) ∧
      ∀ i, @DifferentialFrame.op R D _ I n Φ' i = @DifferentialFrame.op R D _ I' n Φ i := by
  subst h
  exact ⟨Φ, fun _ => rfl, fun _ => rfl⟩

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

/-- The ring structures on operators from the algebra and from the sheaf of rings. -/
theorem toRing_operators (U : X.left.Opens) : (differentialOperatorsOn X U).toRing =
    RingCat.instRingObjForgetRingHomCarrier (R := (differentialOperatorSheaf X).obj.obj (op U)) :=
  (rfl : _ = ((differentialOperatorSheaf X).obj.obj (op U)).ring).trans rfl

/-- The semiring structures on operators from the algebra and from the sheaf of rings. -/
theorem toSemiring_operators (U : X.left.Opens) : (differentialOperatorsOn X U).toSemiring =
    (RingCat.instRingObjForgetRingHomCarrier
      (R := (differentialOperatorSheaf X).obj.obj (op U))).toSemiring :=
  (toSemiring_toRing (A := SectionwiseEnd X U) _).trans <|
    congrArg (fun r : Ring (differentialOperatorsOn X U) => r.toSemiring) (toRing_operators U)

theorem operators_add (P Q : differentialOperatorsOn X U) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from P + Q) =
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) +
        (show (differentialOperatorSheaf X).obj.obj (op U) from Q) :=
  congrArg (fun r : Semiring (differentialOperatorsOn X U) =>
    @HAdd.hAdd _ _ _ (@instHAdd _ (@Distrib.toAdd _ (@instDistribOfSemiring _ r))) P Q)
      (toSemiring_operators U)

theorem operators_mul (P Q : differentialOperatorsOn X U) :
    (show (differentialOperatorSheaf X).obj.obj (op U) from P * Q) =
      (show (differentialOperatorSheaf X).obj.obj (op U) from P) *
        (show (differentialOperatorSheaf X).obj.obj (op U) from Q) :=
  congrArg (fun r : Semiring (differentialOperatorsOn X U) =>
    @HMul.hMul _ _ _ (@instHMul _ (@Distrib.toMul _ (@instDistribOfSemiring _ r))) P Q)
      (toSemiring_operators U)

end SatakeTheory
