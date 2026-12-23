/-
The root vector of the non-simple root of a quantum group of type `A₂`.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.QuantumGroup.RootVector

/-!
# The root vector of the non-simple root in type `A₂`

* `QuantumGroup.rootVectorE_typeA_two`: the value of the braid operator of a simple root.
* `QuantumGroup.Uq.posRootVector_typeA_two`: for the reduced word `s₀ s₁ s₀` of the longest
  element, the root vector of the second position is `E₀ E₁ - q⁻¹ E₁ E₀`.
-/

namespace QuantumGroup

/-- In type `A₂` the braid operator of the first simple root sends `E₁` to `E₀ E₁ - v⁻¹ E₁ E₀`. -/
theorem rootVectorE_typeA_two {k B : Type*} [Field k] [Ring B] [Algebra k B] (v : kˣ)
    (e f g ginv : Fin 2 → B) :
    rootVectorE v (CartanDatum.typeA 2) e f g ginv [0, 1, 0] (1 : Fin 3) =
      e 0 * e 1 - ((v⁻¹ : kˣ) : k) • (e 1 * e 0) := by
  have h : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [sub_eq_add_neg]
  simp [rootVectorE, braidSubst, h, hd, Finset.sum_range_succ, dividedPower_zero,
    dividedPower_one]

namespace Uq

variable (k : Type*) [Field k] (q : kˣ)

/-- In type `A₂` with the reduced word `s₀ s₁ s₀` of the longest element, the root vector of the
second position, that of the non-simple root `α₀ + α₁`, is `E₀ E₁ - q⁻¹ E₁ E₀`. -/
theorem posRootVector_typeA_two :
    posRootVector k q (CartanDatum.typeA 2) [0, 1, 0] (1 : Fin 3) =
      E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0 *
          E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 -
        ((q⁻¹ : kˣ) : k) • (E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 1 *
          E k q (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) :=
  rootVectorE_typeA_two ..

end Uq

end QuantumGroup
