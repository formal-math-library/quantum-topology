/-
Linked weights of the Weyl alcove are equal; the zero weight lies in the alcove of the highest
root.
-/
import Canon.Lemmas.RootSystem.AlcoveFree

/-!
# Linked weights of the Weyl alcove

Let `C` be the Cartan datum of a simple Lie algebra and `ℓ` a natural number.

* `QuantumGroup.CartanDatum.IsLinkedAt.eq_of_mem_alcove_of_mem_alcove`: two weights of the Weyl
  alcove `C.alcove ℓ` that are linked at `ℓ` are equal, for both cases of the alcove.  This is
  read off from `IsSimple.eq_one_and_toWeight_eq_zero_of_mem_alcove`: the element of the Weyl
  group and the translation that join the two weights are trivial.
* `QuantumGroup.CartanDatum.zero_mem_alcoveLong`: the weight `0` lies in the alcove
  `C.alcoveLong m` bounded by the highest root as soon as `m` is at least the dual Coxeter
  number.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- Two weights of the Weyl alcove at `ℓ` of the Cartan datum of a simple Lie algebra that are
linked at `ℓ` are equal.  Both cases of the alcove: bounded by the highest short root when `ℓ`
is prime to the lacing number, and by the highest root at `ℓ / d` when the lacing number `d`
divides `ℓ`. -/
theorem IsLinkedAt.eq_of_mem_alcove_of_mem_alcove (hC : C.IsSimple) {ℓ : ℕ} {x y : I → ℤ}
    (h : C.IsLinkedAt ℓ x y) (hx : x ∈ C.alcove ℓ) (hy : y ∈ C.alcove ℓ) : y = x := by
  obtain ⟨w, hw, c, hc, hxy⟩ := h
  obtain ⟨rfl, h0⟩ := hC.eq_one_and_toWeight_eq_zero_of_mem_alcove hw hc hxy hx hy
  rw [h0, add_zero, LinearEquiv.coe_one, id_eq] at hxy
  exact add_right_cancel hxy

/-- The weight `0` lies in the alcove bounded by the highest root at `m` of the Cartan datum of
a simple Lie algebra when `m` is at least the dual Coxeter number `⟨ρ, θ^∨⟩ + 1`: the alcove of
the level `m - h^∨ ≥ 0` is not empty. -/
theorem zero_mem_alcoveLong (hC : C.IsSimple) {m : ℕ} (hm : C.dualCoxeterNumber ≤ m) :
    (0 : I → ℤ) ∈ C.alcoveLong m := by
  refine ⟨hC.1, hC.2.1, fun _ => le_rfl, ?_⟩
  have h1 := Int.self_le_toNat (C.corootPairing C.highestRoot C.rho)
  have h2 : ((C.dualCoxeterNumber : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  rw [dualCoxeterNumber, Nat.cast_add, Nat.cast_one] at h2
  rw [zero_add]
  omega

end CartanDatum

end QuantumGroup
