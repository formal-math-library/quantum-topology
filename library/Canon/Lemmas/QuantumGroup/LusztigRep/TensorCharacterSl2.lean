/-
The tensor product of the vector representation of `SL₂` with a module carrying the trivial
action.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorSl2

/-!
# Tensoring the vector representation of `SL₂` with a trivial action

Let `V(1) = k²` be the vector representation of the quantum group of `SL₂` and let the quantum
group act on a second copy of `k²` through the character of the weight `0`: `K_μ` acts as the
identity and `E`, `F` act by zero.  Since `Δ E = E ⊗ K + 1 ⊗ E`, the element `E` acts on the
tensor product of the two through the factor `V(1)`:

* `RestrictedUq.tensorRep_sl2Vect_character_E_down_down`: on `V(1) ⊗ k²`,
  `E (e₁ ⊗ e₁) = e₀ ⊗ e₁`;
* `RestrictedUq.tensorRep_character_sl2Vect_E_down_down`: on `k² ⊗ V(1)`,
  `E (e₁ ⊗ e₁) = e₁ ⊗ e₀`.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace RestrictedUq

open ReductiveDatum

variable (k : Type u) [CommRing k] (q : kˣ)

/-- Through the character of the weight `0` of `SL₂` the element `E` kills every vector. -/
theorem sl2_characterRep_zero_E (M : Type*) [AddCommGroup M] [Module k M] (v : M) :
    sl2.characterRep k q (x := 0) (fun i => map_zero (sl2.coroot i)) M
      (E sl2.latticeDatum k q 0 1) v = 0 :=
  weightRep_E _ _ _ _ _ _ 0 one_ne_zero v

/-- Through the character of the weight `0` of `SL₂` every `K_μ` fixes every vector. -/
theorem sl2_characterRep_zero_K (M : Type*) [AddCommGroup M] [Module k M] (μ : ℤ →+ ℤ)
    (v : M) :
    sl2.characterRep k q (x := 0) (fun i => map_zero (sl2.coroot i)) M
      (K sl2.latticeDatum k q μ) v = v := by
  rw [characterRep, weightRep_K, AddMonoidHom.eval_apply_apply, map_zero, zpow_zero,
    Units.val_one, one_smul]

/-- On `V(1) ⊗ k²`, where the quantum group acts trivially on `k²`, `E (e₁ ⊗ e₁) = e₀ ⊗ e₁`:
`E` acts on the first factor. -/
theorem tensorRep_sl2Vect_character_E_down_down :
    tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl)
        (sl2.characterRep k q (x := 0) (fun i => map_zero (sl2.coroot i)) (Fin 2 → k))
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, E_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_E_single_one, sl2_characterRep_zero_E, sl2_characterRep_zero_K, tmul_zero, zero_add]

/-- On `k² ⊗ V(1)`, where the quantum group acts trivially on `k²`, `E (e₁ ⊗ e₁) = e₁ ⊗ e₀`:
`E` acts on the second factor. -/
theorem tensorRep_character_sl2Vect_E_down_down :
    tensorRep sl2.isFiniteType
        (sl2.characterRep k q (x := 0) (fun i => map_zero (sl2.coroot i)) (Fin 2 → k))
        (sl2.weylRep k q 1 1 rfl) (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [tsub_zero, tsub_self, mul_zero, pow_zero, one_smul, pow_one, one_mul, E_zero,
    map_one, mul_one, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
    sl2Vect_E_single_one, sl2_characterRep_zero_E, zero_tmul, add_zero]

end RestrictedUq

end QuantumGroup
