/-
The origin lies in the Weyl alcove exactly under the level conditions on the Coxeter numbers.
-/
import Canon.RootSystem.Alcove
import Canon.Lemmas.RootSystem.LacingNumberOne

/-!
# The origin and the Weyl alcove

For the Cartan datum `C` of a simple Lie algebra with lacing number `d`, the weight `0` lies in
the Weyl alcove `C.alcove ℓ` when `ℓ` is at least the Coxeter number (if `d` does not divide
`ℓ`) or `ℓ / d` is at least the dual Coxeter number (if `d` divides `ℓ`):
`CartanDatum.IsSimple.zero_mem_alcove`.  These are the level conditions under which the
tilting modules at a root of unity `ζ` with `ζ ^ 2` of order `ℓ` have a semisimple quotient.
When `ℓ` is prime to `d` the first condition alone suffices
(`CartanDatum.IsSimple.zero_mem_alcove_of_coprime`): then `d` divides `ℓ` only if `d = 1`, and
the two Coxeter numbers agree.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable {C} in
/-- The weight `0` lies in the Weyl alcove at `ℓ` of the Cartan datum of a simple Lie algebra
when `ℓ` is at least the Coxeter number, if the lacing number `d` does not divide `ℓ`, and
`ℓ / d` is at least the dual Coxeter number, if it does. -/
theorem IsSimple.zero_mem_alcove (hC : C.IsSimple) {ℓ : ℕ}
    (h1 : ¬ C.lacingNumber ∣ ℓ → C.coxeterNumber ≤ ℓ)
    (h2 : C.lacingNumber ∣ ℓ → C.dualCoxeterNumber ≤ ℓ / C.lacingNumber) :
    (0 : I → ℤ) ∈ C.alcove ℓ := by
  rw [alcove]
  split_ifs with hd
  · refine ⟨hC.1, hC.2.1, fun _ => le_rfl, ?_⟩
    have h : ((C.dualCoxeterNumber : ℕ) : ℤ) ≤ ((ℓ / C.lacingNumber : ℕ) : ℤ) := by
      exact_mod_cast h2 hd
    have e := Int.self_le_toNat (C.corootPairing C.highestRoot C.rho)
    rw [dualCoxeterNumber, Nat.cast_add, Nat.cast_one] at h
    rw [zero_add]
    omega
  · refine ⟨hC.1, hC.2.1, fun _ => le_rfl, ?_⟩
    have h : ((C.coxeterNumber : ℕ) : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast h1 hd
    have e := Int.self_le_toNat (C.corootPairing C.highestShortRoot C.rho)
    rw [coxeterNumber, Nat.cast_add, Nat.cast_one] at h
    rw [zero_add]
    omega

variable {C} in
/-- The weight `0` lies in the Weyl alcove at `ℓ` of the Cartan datum of a simple Lie algebra
when `ℓ` is prime to the lacing number and at least the Coxeter number. -/
theorem IsSimple.zero_mem_alcove_of_coprime (hC : C.IsSimple) {ℓ : ℕ}
    (hh : C.coxeterNumber ≤ ℓ) (hd : ℓ.Coprime C.lacingNumber) :
    (0 : I → ℤ) ∈ C.alcove ℓ := by
  refine hC.zero_mem_alcove (fun _ => hh) fun hdvd => ?_
  have h1 : C.lacingNumber = 1 := Nat.Coprime.eq_one_of_dvd hd.symm hdvd
  rw [h1, Nat.div_one, hC.dualCoxeterNumber_eq_coxeterNumber C h1]
  exact hh

end CartanDatum

end QuantumGroup
