/-
The coproduct of the h-adic quantum group is determined by its values on the generators.
-/
import Canon.Lemmas.QuantumGroup.UhCoproductInv
import Canon.QuantumGroup.UhComulInv

/-!
# The coproduct of the h-adic quantum group

The coproduct `QuantumGroup.UhB.comul` is the only algebra map to the completed tensor square with
the values of Habiro and Lê on the generators.  At the opposite parameter, where the `K_i` become
their inverses, it is the coproduct of Lyubashenko.

## Main results

* `QuantumGroup.UhB.eq_comul_iff`
* `QuantumGroup.UhB.exists_algEquiv_comul_neg`
-/

open PowerSeries

namespace QuantumGroup.UhB

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}

/-- **The coproduct `QuantumGroup.UhB.comul` is the only algebra map with its values on the
generators.** -/
theorem eq_comul_iff {φ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t)} :
    φ = comul k C t ↔ ∀ i,
      φ (H k C t i) = Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i) ∧
      φ (E k C t i) =
        Hadic.tmul k (E k C t i) 1 + Hadic.tmul k (K k C t i : UhB k C t) (E k C t i) ∧
      φ (F k C t i) =
        Hadic.tmul k (F k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
          Hadic.tmul k 1 (F k C t i) := by
  have hc : ∀ i, comul k C t (H k C t i) = comulH k C t i ∧
      comul k C t (E k C t i) = comulE k C t i ∧ comul k C t (F k C t i) = comulF k C t i :=
    fun i => ⟨lift_H _ _ _ _ i, lift_E _ _ _ _ i, lift_F _ _ _ _ i⟩
  exact ⟨fun h => h ▸ hc, fun h => hom_ext (fun i => (h i).2.1.trans (hc i).2.1.symm)
    (fun i => (h i).2.2.trans (hc i).2.2.symm) fun i => (h i).1.trans (hc i).1.symm⟩

variable (k C t)

/-- **At the opposite parameter the coproduct `QuantumGroup.UhB.comul` is Lyubashenko's.**  The
algebras at the parameters `t` and `-t` have the same relations, and the isomorphism that keeps the
generators carries the coproduct with `Δ E_i = E_i ⊗̂ 1 + K_i⁻¹ ⊗̂ E_i` to it. -/
theorem exists_algEquiv_comul_neg : ∃ ν : UhB k C t ≃ₐ[k⟦X⟧] UhB k C (-t),
    (∀ i, ν (E k C t i) = E k C (-t) i ∧ ν (F k C t i) = F k C (-t) i ∧
      ν (H k C t i) = H k C (-t) i) ∧
    ∀ x, Hadic.completedTensorMap k ν.toAlgHom ν.toAlgHom (comulInv k C t x) =
      comul k C (-t) (ν x) :=
  ⟨.ofBijective (negHom k C t) (negHom_bijective k C t),
    fun i => ⟨negHom_E k C t i, negHom_F k C t i, negHom_H k C t i⟩,
    completedTensorMap_negHom_apply _ (lift_E _ _ _ _) (lift_F _ _ _ _) (lift_H _ _ _ _)⟩

end QuantumGroup.UhB
