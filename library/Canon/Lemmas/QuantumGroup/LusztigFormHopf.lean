import Canon.Lemmas.QuantumGroup.IntegralHopfValues

/-!
# The Hopf algebra structure on Lusztig's integral form is that of the quantum group

## Main results

* `QuantumGroup.Uq.lusztigFormHopfAlgebra_eq_iff`: the coproduct, the counit and the antipode of the
  integral form are the only ones that the inclusion into the quantum group respects.
-/

open QuantumGroup.Uq

variable {I Λ : Type*} [AddCommGroup Λ] {C : QuantumGroup.CartanDatum I}

/-- **Lusztig's integral form is a Hopf algebra inside the quantum group**: the values of its
coproduct, counit and antipode are the only ones that go to those of the quantum group under the
inclusion, under its tensor square for the coproduct. -/
theorem QuantumGroup.Uq.lusztigFormHopfAlgebra_eq_iff (R : QuantumGroup.LatticeDatum C Λ)
    (F : Type*) [Field F]
    [IsScalarTower (laurentSubalgebra F F) (RatFunc F)
      (QuantumGroup.Uq (RatFunc F) (genericParameter F) R)] (x : lusztigForm F F R) :
    (∀ t, (lusztigFormHopfAlgebra R F).comul x = t ↔
        (lusztigForm F F R).tensorVal t =
          (hopfAlgebra (RatFunc F) (genericParameter F) R).comul x.1) ∧
      (∀ a, (lusztigFormHopfAlgebra R F).counit x = a ↔
        algebraMap _ (RatFunc F) a =
          (hopfAlgebra (RatFunc F) (genericParameter F) R).counit x.1) ∧
      ∀ y, (lusztigFormHopfAlgebra R F).antipode x = y ↔
        y.1 = (hopfAlgebra (RatFunc F) (genericParameter F) R).antipode x.1 := by
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc F) (lusztigForm F F R)
  refine ⟨fun t => ?_, fun a => ?_, fun y => ?_⟩
  · rw [← (lusztigForm F F R).tensorVal_injective (K := RatFunc F) |>.eq_iff, eq_comm]
    exact Eq.congr_right (tensorVal_comul_lusztigForm F R x)
  · rw [← (IsFractionRing.injective (laurentSubalgebra F F) (RatFunc F)).eq_iff, eq_comm]
    exact Eq.congr_right (algebraMap_counit_lusztigForm F R x)
  · rw [← Subtype.val_injective.eq_iff, eq_comm]
    rfl
