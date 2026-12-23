import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.FusionRules
import Canon.RingTheory.Sl2VerlindeRing

/-!
# The fusion rules of quantum `sl₂` at a level

`Canon.Sl2Level.fusionVector k a b c` is the coefficient of the weight `c` in the product of the
weights `a` and `b` at the level `k`, computed by a recursion in `a`. It is `1` or `0` by the
truncated Clebsch–Gordan rule, so these numbers are the structure constants of the official
Verlinde ring, `IsSl2VerlindeRing`.

## Main results

* `Published3.Links.LevelFusion.fusionVector_eq`: the coefficients in closed form.
* `Published3.Links.LevelFusion.isSl2VerlindeRing_iff`: the official ring is the one with these
  structure constants.
-/

open Canon.Sl2Level Module

namespace Published3.Links.LevelFusion

variable {k : ℕ}

/-- The weight `c` occurs in the product of the weights `a` and `b`, once, exactly when the sum of
the three is even and at most `2 k` and none of them exceeds the sum of the other two. -/
theorem fusionVector_eq : ∀ (a : ℕ) {b : ℕ} (c : ℕ), a ≤ k + 1 → b ≤ k → fusionVector k a b c =
    if (a + b + c) % 2 = 0 ∧ a + b + c ≤ 2 * k ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b then 1 else 0
  | 0, b, c, _, hb => by
    rw [fusionVector]
    split_ifs <;> omega
  | 1, b, c, ha, hb => by
    rw [fusionVector, stepVector]
    split_ifs <;> omega
  | a + 2, b, c, ha, hb => by
    rw [fusionVector, stepVector, fusionVector_eq a c (by omega) hb,
      fusionVector_eq (a + 1) (c - 1) (by omega) hb, fusionVector_eq (a + 1) (c + 1) (by omega) hb]
    split_ifs <;> omega

/-- **The fusion rules.** A ring with a basis `V 0, …, V k` and a duality of the indices is the
official Verlinde ring of `sl₂` at the level `k` if and only if `V 0` is one, every basis element
is its own dual, and the numbers `fusionVector` are the structure constants. -/
theorem isSl2VerlindeRing_iff {A : Type*} [Ring A] (V : Basis (Fin (k + 1)) ℤ A)
    (dual : Fin (k + 1) → Fin (k + 1)) : IsSl2VerlindeRing k V dual ↔
      V 0 = 1 ∧ (∀ i, dual i = i) ∧
        ∀ i j : Fin (k + 1), V i * V j = ∑ c : Fin (k + 1), fusionVector k i j c • V c := by
  have h : ∀ i j : Fin (k + 1), (∑ c : Fin (k + 1), fusionVector k i j c • V c) =
      ∑ l ∈ Finset.Icc ((i : ℕ) + j - k) (min (i : ℕ) j),
        if h : (i : ℕ) + j - 2 * l < k + 1 then V ⟨i + j - 2 * l, h⟩ else 0 := fun i j => by
    have hi := i.2
    have hj := j.2
    simp only [fusionVector_eq (i : ℕ) _ hi.le (Nat.lt_succ_iff.1 hj), ite_smul, one_smul,
      zero_smul, ← Finset.sum_filter]
    have hlt : ∀ l ∈ Finset.Icc ((i : ℕ) + j - k) (min (i : ℕ) j), (i : ℕ) + j - 2 * l < k + 1 :=
      fun l hl => by
        rw [Finset.mem_Icc] at hl
        omega
    refine Finset.sum_bij' (fun c _ => ((i : ℕ) + j - c) / 2)
      (fun l hl => ⟨i + j - 2 * l, hlt l hl⟩) (fun c hc => ?_) (fun l hl => ?_) (fun c hc => ?_)
      (fun l hl => ?_) fun c hc => ?_
    · rw [Finset.mem_filter] at hc
      rw [Finset.mem_Icc]
      omega
    · rw [Finset.mem_Icc] at hl
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only
      omega
    · rw [Finset.mem_filter] at hc
      refine Fin.ext ?_
      simp only
      omega
    · rw [Finset.mem_Icc] at hl
      simp only
      omega
    · rw [Finset.mem_filter] at hc
      have h1 : (i : ℕ) + j - 2 * (((i : ℕ) + j - c) / 2) = c := by omega
      rw [dif_pos (by rw [h1]; exact c.2)]
      exact congrArg V (Fin.ext h1.symm)
  simp only [IsSl2VerlindeRing, h]

end Published3.Links.LevelFusion
