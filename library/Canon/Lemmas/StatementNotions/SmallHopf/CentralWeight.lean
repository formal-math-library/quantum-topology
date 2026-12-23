/-
Weights on which the coroots take multiples of the order of the root of unity.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.FundamentalWeights

/-!
# Weights that are central up to multiples of the order of `q`

Let a reductive group and a root of unity `q` of order `ℓ` satisfy the standing assumption.  If the
simple coroots take multiples of `ℓ` at a weight, then the weight is the sum of one on which they
vanish and of `ℓ` times a weight.

* `StatementNotions.SmallHopf.exists_central_weight`
-/

open QuantumGroup ChainFactorization

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- **Weights that the coroots see modulo `ℓ` only** are central up to multiples of `ℓ`. -/
theorem exists_central_weight (hGq : SatisfiesRootOfUnityAssumption G q) {y : Λ}
    (hy : ∀ i, (orderOf q : ℤ) ∣ G.coroot i y) :
    ∃ z y' : Λ, (∀ i, G.coroot i z = 0) ∧ y = z + orderOf q • y' := by
  obtain ⟨N, -, hN, hx⟩ := CommutingPairs.exists_coroot_eq_mul hGq
  choose u hu using hy
  obtain ⟨x, hx⟩ := hx u
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hN
  refine ⟨a • ((N : ℤ) • y - (orderOf q : ℤ) • x), a • x + b • y, fun i => ?_, ?_⟩
  · rw [map_zsmul, map_sub, map_zsmul, map_zsmul, hx, hu, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_left_comm, sub_self, mul_zero]
  · rw [← natCast_zsmul]
    nth_rw 1 [← one_smul ℤ y, ← hab]
    module

end StatementNotions.SmallHopf
