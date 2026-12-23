/-
The restricted quantum group at the parameter one.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCharacter

/-!
# The restricted quantum group at the parameter one

At `ζ = 1` the elements `K_μ` of the restricted quantum group are central, and the square of every
`K_i` is `1`.

## Main results

* `QuantumGroup.RestrictedUq.commute_K_one`
* `QuantumGroup.RestrictedUq.K_root_mul_self_one`
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B]

/-- At the parameter one every `K_μ` is central. -/
theorem commute_K_one (μ : Λ) (x : RestrictedUq R B 1) : Commute (K R B 1 μ) x := by
  have h : Algebra.adjoin B (Set.range (fun p : I × ℕ => E R B 1 p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F R B 1 p.1 p.2) ∪ Set.range (K R B 1)) ≤
        Subalgebra.centralizer B {K R B 1 μ} := by
    refine Algebra.adjoin_le ?_
    rintro y hy _ rfl
    rcases hy with (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨ν, rfl⟩
    · simp [K_mul_E]
    · simp [K_mul_F]
    · simp [K_mul_K, add_comm]
  rw [adjoin_generators] at h
  exact h Algebra.mem_top _ rfl

/-- At the parameter one every `K_i` has square `1`. -/
theorem K_root_mul_self_one (i : I) : K R B 1 (R.root i) * K R B 1 (R.root i) = 1 := by
  nth_rewrite 2 [K_root_eq_K_neg_root R B 1 i (by simp)]
  rw [K_mul_K, add_neg_cancel, K_zero]

end QuantumGroup.RestrictedUq
