/-
The generators of quantum `SL₃` on the basis of the vector representation.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Sl3Vector

/-!
# The basis of the vector representation of `SL₃`

On the vector representation `QuantumGroup.LusztigRep.sl3Vector k q` of `SL₃`, with basis
`e₀, e₁, e₂` of the degrees `ε₀ = ϖ₁`, `ε₁ = ϖ₂ - ϖ₁`, `ε₂ = -ϖ₂`:

* `LusztigRep.sl3Vector_E_single`, `LusztigRep.sl3Vector_E_single_of_ne`: `E_i e_(i+1) = e_i`,
  and `E_i` kills the other basis vectors;
* `LusztigRep.sl3Vector_K_single`: `K_μ e_a = q ^ ⟨ε_a, μ⟩ • e_a`.
-/

universe u

namespace QuantumGroup

namespace LusztigRep

open ReductiveDatum RestrictedUq WeightData

variable (k : Type u) [CommRing k] (q : kˣ)

/-- In the vector representation of `SL₃`, `E_i e_(i+1) = e_i`. -/
theorem sl3Vector_E_single (i : Fin 2) :
    (sl3Vector k q).ρ (E sl3.latticeDatum k q i 1) (Pi.single i.succ 1 : Fin 3 → k) =
      (Pi.single i.castSucc 1 : Fin 3 → k) := by
  rw [sl3Vector_rho_E]
  funext c
  simp [nat3E, Matrix.toLinAlgEquiv'_apply, Matrix.single_apply, Pi.single_apply, eq_comm]

/-- In the vector representation of `SL₃`, `E_i e_a = 0` for `a ≠ i + 1`. -/
theorem sl3Vector_E_single_of_ne (i : Fin 2) {a : Fin 3} (h : a ≠ i.succ) :
    (sl3Vector k q).ρ (E sl3.latticeDatum k q i 1) (Pi.single a 1 : Fin 3 → k) = 0 := by
  rw [sl3Vector_rho_E]
  funext c
  change (Matrix.toLinAlgEquiv' (nat3E k i 1)) (Pi.single a 1) c = 0
  simp [nat3E, Matrix.toLinAlgEquiv'_apply, h.symm]

/-- In the vector representation of `SL₃`, `K_μ e_a = q ^ ⟨ε_a, μ⟩ • e_a`. -/
theorem sl3Vector_K_single (μ : (Fin 2 → ℤ) →+ ℤ) (a : Fin 3) :
    (sl3Vector k q).ρ (K sl3.latticeDatum k q μ) (Pi.single a 1 : Fin 3 → k) =
      ((q ^ μ (Sl3Vector.weightCoord a) : kˣ) : k) • (Pi.single a 1 : Fin 3 → k) :=
  (sl3Vector k q).K_apply μ _ _ (sl3Vector_single_mem k q a 1)

end LusztigRep

end QuantumGroup
