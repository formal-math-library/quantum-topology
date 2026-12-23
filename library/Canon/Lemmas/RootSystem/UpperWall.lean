/-
The Weyl alcove under the hypotheses on the order of the fusion theorem.
-/
import Canon.Lemmas.RootSystem.CoxeterNumberBound
import Canon.Lemmas.RootSystem.TripleBond
import Canon.Lemmas.RootSystem.WallOrE8

/-!
# The Weyl alcove in both cases of the order

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `d`, and let `ℓ` be a
natural number which is at least the Coxeter number if `d` does not divide `ℓ`, and with `ℓ / d`
at least the dual Coxeter number if `d` divides `ℓ`.  The Weyl alcove `C.alcove ℓ` is bounded
by the highest short root at `ℓ` in the first case and by the highest root at `ℓ / d` in the
second; a simply laced datum is always in the second case.

The weight `0` lies in the alcove (`QuantumGroup.CartanDatum.IsSimple.zero_mem_alcove`, in
`Canon.Lemmas.RootSystem.AlcoveOrigin`).  Here:

* `QuantumGroup.CartanDatum.IsSimple.exists_isDominant_upperWall_or_E₈`: the upper wall of the
  alcove carries a dominant weight, unless the datum is of type `E₈` and `ℓ = 30`.
* `QuantumGroup.CartanDatum.IsSimple.exists_isDominant_upperWall_or_E₈_of_zero_mem_alcove`: the
  same from the hypothesis that `0` lies in the alcove, which is equivalent to the two
  conditions on `ℓ`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A natural number not divisible by the lacing number of a simple Cartan datum is prime to
it: the lacing number is `1`, `2` or `3`. -/
theorem IsSimple.coprime_lacingNumber_of_not_dvd (hC : C.IsSimple) {ℓ : ℕ}
    (h : ¬ C.lacingNumber ∣ ℓ) : ℓ.Coprime C.lacingNumber := by
  rcases hC.lacingNumber_eq with h1 | h2 | ⟨h3, -⟩
  · exact absurd (h1 ▸ one_dvd ℓ) h
  · rw [h2] at h ⊢
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h).symm
  · rw [h3] at h ⊢
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h).symm

/-- Let `ℓ` be at least the Coxeter number if the lacing number `d` does not divide `ℓ`, and
`ℓ / d` at least the dual Coxeter number if it does.  Then the upper wall of the Weyl alcove at
`ℓ` of a simple Cartan datum carries a dominant weight `y`, that is `⟨y + ρ, θ^∨⟩ = ℓ / d` for
the highest root `θ` if `d` divides `ℓ` and `⟨y + ρ, φ^∨⟩ = ℓ` for the highest short root `φ`
otherwise, unless the datum is of type `E₈` and `ℓ = 30`. -/
theorem IsSimple.exists_isDominant_upperWall_or_E₈ (hC : C.IsSimple) {ℓ : ℕ}
    (h1 : ¬ C.lacingNumber ∣ ℓ → C.coxeterNumber ≤ ℓ)
    (h2 : C.lacingNumber ∣ ℓ → C.dualCoxeterNumber ≤ ℓ / C.lacingNumber) :
    (∃ y : I → ℤ, C.IsDominant y ∧
        if C.lacingNumber ∣ ℓ then
          C.corootPairing C.highestRoot (y + C.rho) = (ℓ / C.lacingNumber : ℕ)
        else C.corootPairing C.highestShortRoot (y + C.rho) = ℓ) ∨
      ((∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) ∧ ℓ = 30) := by
  by_cases hd : C.lacingNumber ∣ ℓ
  · rcases C.exists_isDominant_corootPairing_highestRoot_add_rho_eq_or_E₈ hC (h2 hd) with
      ⟨y, hy, hyw⟩ | ⟨⟨e, he⟩, hm⟩
    · exact Or.inl ⟨y, hy, by rw [if_pos hd]; exact hyw⟩
    · rw [C.lacingNumber_eq_of_cartan_eq_E₈ e he, Nat.div_one] at hm
      exact Or.inr ⟨⟨e, he⟩, hm⟩
  · rcases C.exists_isDominant_corootPairing_highestShortRoot_add_rho_eq_or_E₈ hC (h1 hd)
      (hC.coprime_lacingNumber_of_not_dvd hd) with ⟨y, hy, hyw⟩ | h
    · exact Or.inl ⟨y, hy, by rw [if_neg hd]; exact hyw⟩
    · exact Or.inr h

/-- If the weight `0` lies in the Weyl alcove at `ℓ` of a simple Cartan datum, then the upper
wall of the alcove carries a dominant weight `y` (`⟨y + ρ, θ^∨⟩ = ℓ / d` for the highest root
`θ` if the lacing number `d` divides `ℓ`, and `⟨y + ρ, φ^∨⟩ = ℓ` for the highest short root
`φ` otherwise), unless the datum is of type `E₈` and `ℓ = 30`. -/
theorem IsSimple.exists_isDominant_upperWall_or_E₈_of_zero_mem_alcove (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) :
    (∃ y : I → ℤ, C.IsDominant y ∧
        if C.lacingNumber ∣ ℓ then
          C.corootPairing C.highestRoot (y + C.rho) = (ℓ / C.lacingNumber : ℕ)
        else C.corootPairing C.highestShortRoot (y + C.rho) = ℓ) ∨
      ((∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j)) ∧ ℓ = 30) := by
  refine hC.exists_isDominant_upperWall_or_E₈ (fun hd => ?_) fun hd => ?_
  · rw [alcove, if_neg hd] at h0
    have h1 := h0.2.2.2
    have h2 := hC.1.one_le_corootPairing_highestShortRoot_rho hC.2.1
    rw [zero_add] at h1
    rw [coxeterNumber]
    omega
  · rw [alcove, if_pos hd] at h0
    have h1 := h0.2.2.2
    have h2 := C.sum_comark
    rw [zero_add] at h1
    rw [dualCoxeterNumber]
    omega

end CartanDatum

end QuantumGroup
