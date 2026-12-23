/-
Divided powers on highest weight vectors.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.Tilting.TrivialModule

/-!
# Divided powers on highest weight vectors

A highest weight vector on which `F_i` is nilpotent is killed by `F_i^(r)` as soon as `r` is larger
than its weight.

## Main results

* `Tilting.F_apply_eq_zero_of_highestWeight`: over a field, a vector `u` of weight `x` killed by
  the divided powers `E_i^(r)`, `r ≠ 0`, and by `F_i^(s)` for all large `s`, is killed by
  `F_i^(r)` as soon as `r > x i`.
-/

namespace Tilting

open QuantumGroup

section Vanishing

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- Over a field, let `u` be a vector of weight `x` killed by the divided powers `E_i^(r)`,
`r ≠ 0`, and by all `F_i^(s)` with `s` large.  Then `F_i^(r) u = 0` as soon as `r > x i`: a
highest weight vector of a module on which `F_i` is nilpotent generates no more than the Weyl
module does. -/
theorem F_apply_eq_zero_of_highestWeight
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} {x : I → ℤ} {u : V}
    (hu : u ∈ RestrictedUq.weightSpace ρ x) (i : I)
    (hE : ∀ r : ℕ, r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) k ζ i r) u = 0)
    (hF : ∃ S : ℕ, ∀ s : ℕ, S ≤ s → ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i s) u = 0)
    {r : ℕ} (hr : x i < r) :
    ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r) u = 0 := by
  obtain ⟨S, hS⟩ := hF
  obtain ⟨t, ht, hne⟩ := exists_qBinomial_add_ne_zero (ζ ^ C.d i) ((r : ℤ) - x i - 1).toNat S
  have h := RestrictedUq.E_apply_F_apply_of_highestWeight hu i hE t (r + t)
  rw [hS (r + t) (by omega), map_zero, if_pos (Nat.le_add_left t r), Nat.add_sub_cancel] at h
  have hq : qBinomialInt (ζ ^ C.d i) (x i + t - ((r + t : ℕ) : ℤ)) t ≠ 0 := by
    rw [qBinomialInt, if_neg (by push_cast; omega)]
    have e : (-(x i + t - ((r + t : ℕ) : ℤ))).toNat + t - 1 = ((r : ℤ) - x i - 1).toNat + t := by
      push_cast
      omega
    rw [e]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hne
  exact (smul_eq_zero.1 h.symm).resolve_left hq

end Vanishing

end Tilting
