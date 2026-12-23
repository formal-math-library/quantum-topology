import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Inverting an element of a valuation ring

A valuation ring with the inverse of an element is a valuation ring.

## Main result

* `ValuationRing.exists_away`
-/

universe u

/-- **A valuation ring with the inverse of an element.** -/
theorem ValuationRing.exists_away {k V K : Type u} [Field k] [CommRing V] [IsDomain V]
    [ValuationRing V] [Algebra k V] [Field K] [Algebra V K] [IsFractionRing V K] [Algebra k K]
    [IsScalarTower k V K] {z : V} (hz : z ≠ 0) : ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S)
      (_ : ValuationRing S) (_ : Algebra k S) (_ : Algebra S K) (_ : IsFractionRing S K)
      (_ : IsScalarTower k S K) (j : V →ₐ[k] S) (y : S), j z * y = 1 ∧
      (∀ v, algebraMap S K (j v) = algebraMap V K v) ∧ ∀ s, ∃ m v, j v = j z ^ m * s := by
  have hz' : algebraMap V K z ≠ 0 := fun h ↦ hz (IsFractionRing.injective V K (by rw [h, map_zero]))
  let S : ValuationSubring K :=
    { carrier := {x | ∃ (m : ℕ) (v : V), algebraMap V K v = algebraMap V K z ^ m * x}
      mul_mem' := by
        rintro x y ⟨m, v, hv⟩ ⟨m', v', hv'⟩
        exact ⟨m + m', v * v', by rw [map_mul, hv, hv']; ring⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro x y ⟨m, v, hv⟩ ⟨m', v', hv'⟩
        exact ⟨m + m', z ^ m' * v + z ^ m * v', by
          rw [map_add, map_mul, map_mul, hv, hv', map_pow, map_pow]; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro x ⟨m, v, hv⟩
        exact ⟨m, -v, by rw [map_neg, hv, mul_neg]⟩
      mem_or_inv_mem' := fun x ↦ (ValuationRing.isInteger_or_isInteger V x).imp
        (fun ⟨v, hv⟩ ↦ ⟨0, v, by rw [hv, pow_zero, one_mul]⟩)
        fun ⟨v, hv⟩ ↦ ⟨0, v, by rw [hv, pow_zero, one_mul]⟩ }
  have hV (v : V) : algebraMap V K v ∈ S := ⟨0, v, by rw [pow_zero, one_mul]⟩
  let _ : Algebra k S := ((algebraMap k K).codRestrict S.toSubring fun r ↦
    IsScalarTower.algebraMap_apply k V K r ▸ hV _).toAlgebra
  have : IsScalarTower k S K := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, { (algebraMap V K).codRestrict S.toSubring hV with
      commutes' := fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply k V K r).symm },
    ⟨(algebraMap V K z)⁻¹, 1, 1, ?_⟩, Subtype.ext ?_, fun v ↦ rfl, fun ⟨x, m, v, hv⟩ ↦
      ⟨m, v, Subtype.ext hv⟩⟩
  · rw [map_one, pow_one, mul_inv_cancel₀ hz']
  · exact mul_inv_cancel₀ hz'
