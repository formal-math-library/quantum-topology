/-
The framed state sum of a module of a quantum group on a braid word.
-/
import Canon.QuantumInvariant.Knot
import Canon.Braid.ExponentSum
import Canon.Lemmas.QuantumInvariant.WeightFormRing

/-!
# The framed state sum of a module on a braid word

For a module `ρ` of the quantum group of a Cartan datum, given by matrices, and a word `w₀` in
the index set, the trace over the `n`-fold tensor power of the braidings of `ρ` along a braid
word on `n` strands, followed by `K_{-2ρ}` on every factor, is the state sum of Reshetikhin and
Turaev for the closure of the word, coloured by `ρ` on every component.

## Main definitions

* `QuantumInvariant.wordWrithe w`: the writhe of the closure of a braid word.
* `QuantumInvariant.wordTrace C s ρ w₀ w`: the framed state sum of `ρ` on the braid word `w`.
-/

namespace QuantumInvariant

open IsLinkValue

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The writhe of the closure of a braid word: the exponent sum of its braid. -/
def wordWrithe {n : ℕ} (w : List (Fin (n - 1) × Bool)) : ℤ :=
  Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))

/-- The framed state sum of the module `ρ` on a braid word: the trace, over the tensor power, of
the braidings along the word followed by `K_{-2ρ}` on every factor. -/
noncomputable def wordTrace (w₀ : List I) {n : ℕ} (w : List (Fin (n - 1) × Bool)) : K :=
  (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
    wordOp (braiding C s ρ ρ w₀) w).trace

/-- The parameter of the quantum group is not a root of unity when `s` is not one and the
Cartan datum is of finite type. -/
theorem pow_index_pow_ne_one (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) (n : ℕ) (hn : n ≠ 0) :
    (s ^ C.index) ^ n ≠ 1 := by
  intro h1
  rw [← zpow_natCast, ← zpow_mul] at h1
  have hne : C.index * (n : ℤ) ≠ 0 := mul_ne_zero (C.index_ne_zero hC) (by exact_mod_cast hn)
  have hpow : ∀ k : ℕ, k ≠ 0 → s ^ k ≠ 1 := fun k hk h =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, h⟩)
  rcases Int.natAbs_eq (C.index * (n : ℤ)) with h | h
  · rw [h, zpow_natCast] at h1
    exact hpow _ (Int.natAbs_ne_zero.2 hne) h1
  · rw [h, zpow_neg, inv_eq_one, zpow_natCast] at h1
    exact hpow _ (Int.natAbs_ne_zero.2 hne) h1

end QuantumInvariant
