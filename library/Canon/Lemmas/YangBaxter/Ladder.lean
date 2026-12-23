/-
The Yang–Baxter equation for an operator on a tensor square that commutes with a ladder operator.
-/
import Canon.Lemmas.YangBaxter.Generator
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.LinearCombination

/-!
# The Yang–Baxter equation from a ladder operator

Let `B` be an operator on `V ⊗ V`.  On `V ⊗ (V ⊗ V)` write `B₂₃ = id ⊗ B` and let `B₁₂` be
`B ⊗ id` carried along the associator.  The Yang–Baxter equation is
`B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃`.

Suppose that `V` is spanned by vectors `v 0, v 1, …` with `Φ (v a) = v (a + 1)` for an operator
`Φ`, and that `κ` is a surjective operator on `V`.  The operator `T = Φ ⊗ κ + id ⊗ Φ` on `V ⊗ V`
is the shape of the action of a lowering generator `F` of a quantum group on a tensor product,
with `κ` the action of a group-like element.

## Main results

* `YangBaxter.yangBaxter_of_commute_ladder`: if `B` commutes with `T` and with `κ ⊗ κ`, and the
  Yang–Baxter equation holds on the vectors `v 0 ⊗ t`, then it holds.
* `YangBaxter.yangBaxter_of_ladder_basis`: the same for a basis `b 0, b 1, …` and an operator
  given by `B (b a ⊗ b c) = d a c • ∑ n ≤ a, γ a n • (b (c + n) ⊗ b (a - n))`, under identities
  between the scalars `d a c`, `γ a n` and the eigenvalues `κ a` of `κ`.
-/

open scoped TensorProduct

namespace YangBaxter

open TensorProduct

/-- Let `V` be spanned by vectors `v a` with `Φ (v a) = v (a + 1)`, let `κ` be a surjective
operator on `V`, and let `B` be an operator on `V ⊗ V` that commutes with
`T = Φ ⊗ κ + id ⊗ Φ` and with `κ ⊗ κ`.  If the Yang–Baxter equation
`B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `V ⊗ (V ⊗ V)` holds on all vectors `v 0 ⊗ t`, then it holds:
both sides commute with `Φ ⊗ (κ ⊗ κ) + id ⊗ T`, which sends `v a ⊗ t` to
`v (a + 1) ⊗ (κ ⊗ κ) t + v a ⊗ T t`. -/
theorem yangBaxter_of_commute_ladder {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (B : Module.End k (V ⊗[k] V)) (Φ κ : Module.End k V) (v : ℕ → V)
    (hv : Submodule.span k (Set.range v) = ⊤) (hΦ : ∀ a, Φ (v a) = v (a + 1))
    (hκ : Function.Surjective κ)
    (hT : B ∘ₗ (map Φ κ + Φ.lTensor V) = (map Φ κ + Φ.lTensor V) ∘ₗ B)
    (hK : B ∘ₗ map κ κ = map κ κ ∘ₗ B)
    (h0 : ∀ t : V ⊗[k] V,
      (TensorProduct.assoc k V V V).conj (B.rTensor V) (B.lTensor V
        ((TensorProduct.assoc k V V V).conj (B.rTensor V) (v 0 ⊗ₜ[k] t))) =
      B.lTensor V ((TensorProduct.assoc k V V V).conj (B.rTensor V)
        (B.lTensor V (v 0 ⊗ₜ[k] t)))) :
    (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V *
        (TensorProduct.assoc k V V V).conj (B.rTensor V) =
      B.lTensor V * (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V := by
  refine yangBaxter_of_commute (ι := Unit) (Φ := fun _ => Φ) (κ := fun _ => κ) (η := v 0)
    (fun S h h' => ?_) (fun _ => hκ) (fun _ => LinearMap.congr_fun hT)
    (fun _ => LinearMap.congr_fun hK) h0
  rw [eq_top_iff, ← hv, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  induction a with
  | zero => exact h
  | succ a ih => exact hΦ a ▸ h' () _ ih

/-- Let `b 0, b 1, …` be a basis of `V` and let `B` be the operator on `V ⊗ V` with
`B (b a ⊗ b c) = d a c • ∑ n ≤ a, γ a n • (b (c + n) ⊗ b (a - n))`.  Let `κ a` be non-zero
scalars and `ρ a` scalars with

* `γ a 0 = 1` and `γ a (a + 1) = 0`,
* `γ (a + 1) (n + 1) + ρ a * γ a n = κ (a - n) * γ a n + γ a (n + 1)` for `n ≤ a`,
* `κ c * d (a + 1) c = d a c` and `d a (c + 1) = ρ a * d a c`,
* `κ (c + n) * κ (a - n) = κ a * κ c` and `d 0 (c + n) * d 0 (a - n) = d 0 a * d 0 c` for
  `n ≤ a`.

Then `B` satisfies the Yang–Baxter equation `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `V ⊗ (V ⊗ V)`.  The
identities say that `B` commutes with `Φ ⊗ κ + id ⊗ Φ` and with `κ ⊗ κ`, where
`Φ (b a) = b (a + 1)` and `κ (b a) = κ a • b a`, and that the equation holds on `b 0 ⊗ t`. -/
theorem yangBaxter_of_ladder_basis {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (b : Module.Basis ℕ k V) (B : Module.End k (V ⊗[k] V))
    (d γ : ℕ → ℕ → k) (κ ρ : ℕ → k)
    (hB : ∀ a c, B (b a ⊗ₜ[k] b c) =
      d a c • ∑ n ∈ Finset.range (a + 1), γ a n • (b (c + n) ⊗ₜ[k] b (a - n)))
    (hκ : ∀ a, κ a ≠ 0)
    (hγ₀ : ∀ a, γ a 0 = 1) (hγ₁ : ∀ a, γ a (a + 1) = 0)
    (hγ : ∀ a n, n ≤ a → γ (a + 1) (n + 1) + ρ a * γ a n = κ (a - n) * γ a n + γ a (n + 1))
    (hd₁ : ∀ a c, κ c * d (a + 1) c = d a c) (hd₂ : ∀ a c, d a (c + 1) = ρ a * d a c)
    (hκκ : ∀ a c n, n ≤ a → κ (c + n) * κ (a - n) = κ a * κ c)
    (hd₀ : ∀ a c n, n ≤ a → d 0 (c + n) * d 0 (a - n) = d 0 a * d 0 c) :
    (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V *
        (TensorProduct.assoc k V V V).conj (B.rTensor V) =
      B.lTensor V * (TensorProduct.assoc k V V V).conj (B.rTensor V) * B.lTensor V := by
  let Φ : Module.End k V := b.constr k fun a => b (a + 1)
  let K : Module.End k V := b.constr k fun a => κ a • b a
  have hΦ : ∀ a, Φ (b a) = b (a + 1) := fun a => b.constr_basis k _ a
  have hK : ∀ a, K (b a) = κ a • b a := fun a => b.constr_basis k _ a
  have hKsurj : Function.Surjective K := by
    intro y
    have h : K ∘ₗ b.constr k (fun a => (κ a)⁻¹ • b a) = LinearMap.id := b.ext fun a => by
      rw [LinearMap.comp_apply, b.constr_basis, map_smul, hK, smul_smul, inv_mul_cancel₀ (hκ a),
        one_smul, LinearMap.id_apply]
    exact ⟨_, LinearMap.congr_fun h y⟩
  refine yangBaxter_of_commute_ladder B Φ K b b.span_eq hΦ hKsurj ?_ ?_ ?_
  · refine (b.tensorProduct b).ext fun p => ?_
    obtain ⟨a, c⟩ := p
    simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.add_apply,
      map_tmul, LinearMap.lTensor_tmul, hΦ, hK, map_add, tmul_smul, map_smul, hB, map_sum,
      smul_smul, hd₁, hd₂]
    rw [mul_comm (ρ a), mul_smul, ← smul_add]
    congr 1
    have h₁ : ∑ n ∈ Finset.range (a + 1 + 1), γ (a + 1) n • b (c + n) ⊗ₜ[k] b (a + 1 - n) =
        ∑ n ∈ Finset.range (a + 1), γ (a + 1) (n + 1) • b (c + n + 1) ⊗ₜ[k] b (a - n) +
          b c ⊗ₜ[k] b (a + 1) := by
      rw [Finset.sum_range_succ']
      simp [hγ₀, add_assoc]
    have h₂ : ∑ n ∈ Finset.range (a + 1), γ a n • b (c + n) ⊗ₜ[k] b (a - n + 1) =
        ∑ n ∈ Finset.range (a + 1), γ a (n + 1) • b (c + n + 1) ⊗ₜ[k] b (a - n) +
          b c ⊗ₜ[k] b (a + 1) := by
      rw [Finset.sum_range_succ' (fun n => γ a n • b (c + n) ⊗ₜ[k] b (a - n + 1)),
        Finset.sum_range_succ (fun n => γ a (n + 1) • b (c + n + 1) ⊗ₜ[k] b (a - n)), hγ₁, hγ₀]
      simp only [zero_smul, add_zero, one_smul, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_range.mp hn
      rw [show a - (n + 1) + 1 = a - n by omega]
      rfl
    simp only [smul_add, Finset.sum_add_distrib, h₁, h₂, Finset.smul_sum, smul_smul]
    rw [add_right_comm, ← Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [show c + 1 + n = c + n + 1 by omega, ← add_smul, ← add_smul, hγ a n hn', mul_comm]
  · refine (b.tensorProduct b).ext fun p => ?_
    obtain ⟨a, c⟩ := p
    simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, map_tmul, hK, tmul_smul,
      ← smul_tmul', map_smul, hB, map_sum, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    congr 1
    linear_combination (-(d a c * γ a n)) * hκκ a c n hn'
  · have hB₁ : ∀ x y z : V,
        (TensorProduct.assoc k V V V).conj (B.rTensor V) (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
          TensorProduct.assoc k V V V (B (x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
      intro x y z
      simp [LinearEquiv.conj_apply]
    have hB₀ : ∀ c, B (b 0 ⊗ₜ[k] b c) = d 0 c • b c ⊗ₜ[k] b 0 := by
      intro c
      rw [hB]
      simp [hγ₀]
    have h : ((TensorProduct.assoc k V V V).conj (B.rTensor V) ∘ₗ B.lTensor V ∘ₗ
          (TensorProduct.assoc k V V V).conj (B.rTensor V)) ∘ₗ
          TensorProduct.mk k V (V ⊗[k] V) (b 0) =
        (B.lTensor V ∘ₗ (TensorProduct.assoc k V V V).conj (B.rTensor V) ∘ₗ B.lTensor V) ∘ₗ
          TensorProduct.mk k V (V ⊗[k] V) (b 0) := by
      refine (b.tensorProduct b).ext fun p => ?_
      obtain ⟨a, c⟩ := p
      simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, mk_apply, hB₁, hB₀,
        LinearMap.lTensor_tmul, hB, map_smul, map_sum, tmul_smul, ← smul_tmul', tmul_sum,
        sum_tmul, assoc_tmul, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      congr 1
      linear_combination (-(d a c * γ a n)) * hd₀ a c n hn'
    exact fun t => LinearMap.congr_fun h t

end YangBaxter
