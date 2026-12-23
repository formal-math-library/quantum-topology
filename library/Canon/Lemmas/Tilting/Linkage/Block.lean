/-
The linkage relation on the weights of a Cartan datum is symmetric.
-/
import Canon.Lemmas.Hopf.RepIso
import Canon.Lemmas.RootSystem.Voronoi
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.Summand
import Canon.Lemmas.Tilting.Linkage.Principle
import Canon.Lemmas.Tilting.TiltingIso

/-!
# Linkage is symmetric

Let `C` be a Cartan datum and `ℓ` a natural number.  Two weights are linked at `ℓ` when they
are conjugate under the Weyl group and the translations `∑ i, c i • α_i` with `ℓ ∣ c i * d i`,
for the action shifted by `ρ` (`QuantumGroup.CartanDatum.IsLinkedAt`).

* `QuantumGroup.CartanDatum.IsLinkedAt.symm`: linkage at `ℓ` is a symmetric relation on the
  weights.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable {C}

/-- Linkage is symmetric: the Weyl group preserves the lattice of translations. -/
theorem IsLinkedAt.symm {ℓ : ℕ} {x y : I → ℤ} (h : C.IsLinkedAt ℓ x y) : C.IsLinkedAt ℓ y x := by
  obtain ⟨w, hw, c, hc, h⟩ := h
  obtain ⟨c', hc', hwc'⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) hc
  refine ⟨w⁻¹, inv_mem hw, -c', fun i => ?_, ?_⟩
  · rw [Pi.neg_apply, neg_mul]
    exact (dvd_neg).2 (hc' i)
  · rw [h, map_add, hwc', toWeight_neg, ← LinearEquiv.mul_apply, inv_mul_cancel,
      add_neg_cancel_right]
    rfl

end QuantumGroup.CartanDatum
