/-
The Weyl alcove of a datum with lacing number one.
-/
import Canon.Lemmas.RootSystem.AlcoveFinite
import Canon.Lemmas.RootSystem.LacingNumberOne
import Canon.Lemmas.Tilting.LowRank.CartanData

/-!
# The Weyl alcove of a datum with lacing number one
-/

universe v

namespace QuantumGroup

namespace CartanDatum

section General

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- For a datum with lacing number `1` the Weyl alcove at `ℓ` is the alcove of the highest root
with bound `ℓ`. -/
theorem alcove_eq_alcoveOf_highestRoot (h : C.lacingNumber = 1) (ℓ : ℕ) :
    C.alcove ℓ = C.alcoveOf C.highestRoot ℓ := by
  rw [alcove, h, if_pos (one_dvd ℓ), Nat.div_one]

variable {C}

/-- In the Cartan datum of a simple Lie algebra with lacing number `1`, the pairing of a weight
`x` with the coroot of the highest root `θ` is `∑ i, θ i * x i`, for the coefficients `θ i` of
`θ` on the simple roots and the coordinates `x i` of `x` in the fundamental weights. -/
theorem IsSimple.corootPairing_highestRoot_of_lacingNumber_eq_one (hC : C.IsSimple)
    (h : C.lacingNumber = 1) (x : I → ℤ) :
    C.corootPairing C.highestRoot x = ∑ i, C.highestRoot i * x i := by
  have hθ : C.highestRoot ∈ C.roots := (hC.1.isGreatest_highestRoot hC.2.1).1
  have hform : C.form C.highestRoot x = ∑ i, C.highestRoot i * x i := by
    simp [form, hC.d_eq_one_of_lacingNumber_eq_one C h]
  rw [corootPairing, hC.rootNorm_eq_two_of_lacingNumber_eq_one C h hθ, hform,
    Int.mul_ediv_cancel_left _ two_ne_zero]

/-- In the Cartan datum of a simple Lie algebra with lacing number `1`, the Weyl alcove at `ℓ`
consists of the dominant weights `x` with `∑ i, θ i * (x i + 1) < ℓ`, for the coefficients
`θ i` of the highest root on the simple roots. -/
theorem IsSimple.mem_alcove_iff_of_lacingNumber_eq_one (hC : C.IsSimple)
    (h : C.lacingNumber = 1) (ℓ : ℕ) (x : I → ℤ) :
    x ∈ C.alcove ℓ ↔ C.IsDominant x ∧ ∑ i, C.highestRoot i * (x i + 1) < ℓ := by
  rw [alcove_eq_alcoveOf_highestRoot C h, alcoveOf, Set.mem_ofPred_eq,
    hC.corootPairing_highestRoot_of_lacingNumber_eq_one h]
  simp only [hC.1, hC.2.1, true_and, rho, Pi.add_apply]

end General

/-! ### Type `A` -/

/-- The Weyl alcove of type `A_n` at `ℓ`: the dominant weights `x` with `∑ i, x i + n < ℓ`. -/
theorem mem_alcove_typeA {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (x : Fin n → ℤ) :
    x ∈ (typeA n).alcove ℓ ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i + n < ℓ := by
  rw [(isSimple_typeA hn).mem_alcove_iff_of_lacingNumber_eq_one (typeA_lacingNumber hn),
    typeA_highestRoot]
  simp only [IsDominant, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

end CartanDatum

end QuantumGroup
