/-
Translations of space along one coordinate, cut off to a compact set.
-/
import Canon.Lemmas.Skein.SlideShear

/-!
# Cut-off translations

For a smooth function `b` of compact support there is a compactly supported isotopy of `ℝ³` in
the direction of one coordinate which fixes the zeros of `b` and ends by translating a point by
`δ`, whenever `b` is `δ` on the segment that this translation sweeps.

## Main statement

* `Skein.RogerYang.Quantum.exists_shift`.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

/-- **A cut-off translation.**  The isotopy along the `k`-th coordinate of a smooth function `b`
supported in a compact set. -/
theorem exists_shift {b : EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hb : ContDiff ℝ ∞ b) (hK : IsCompact K) (hsupp : ∀ p, p ∉ K → b p = 0) (k : Fin 3) :
    ∃ D : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Fibred.IsCompactIsotopy D K ∧ (∀ s p, ∀ i, i ≠ k → D s p i = p i) ∧
      (∀ s p, b p = 0 → D s p = p) ∧
      ∀ p δ, (∀ τ ∈ uIcc 0 δ, b (p + τ • EuclideanSpace.single k 1) = δ) →
        D 1 p = p + δ • EuclideanSpace.single k 1 := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single k 1 with he
  have hcs : HasCompactSupport b := HasCompactSupport.intro hK hsupp
  obtain ⟨C, hC⟩ := (hcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|C| * ‖e‖))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun s p => p + (Real.smoothTransition s / N * b p) • e with hF
  have hiso : Fibred.IsCompactIsotopy F K := by
    refine Fibred.isCompactIsotopy_add_smul ?_ (fun x => by simp [Real.smoothTransition.zero])
      (fun s x t => ?_) hK fun s x hx => by simp [hsupp x hx]
    · exact ((Real.smoothTransition.contDiff.comp contDiff_fst).div_const _).mul
        (hb.comp contDiff_snd)
    · have h1 : HasDerivAt (fun τ : ℝ => b (x + τ • e)) (fderiv ℝ b (x + t • e) e) t :=
        (hb.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (by simpa using ((hasDerivAt_id t).smul_const e).const_add x)
      refine ⟨_, h1.const_mul _, ?_⟩
      have h2 : |fderiv ℝ b (x + t • e) e| ≤ |C| * ‖e‖ :=
        ((fderiv ℝ b (x + t • e)).le_opNorm e).trans
          (mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self C)) (norm_nonneg _))
      rw [abs_mul, abs_div, abs_of_pos hN0, abs_of_nonneg (Real.smoothTransition.nonneg s),
        div_mul_eq_mul_div, div_le_iff₀ hN0]
      nlinarith [Real.smoothTransition.le_one s, Real.smoothTransition.nonneg s,
        abs_nonneg (fderiv ℝ b (x + t • e) e)]
  refine ⟨fun s => (F s)^[N], hiso.iterate N, fun s p i hi => ?_,
    fun s p hp => Function.iterate_fixed (by simp [hF, hp]) N, fun p δ hp => ?_⟩
  · suffices h : ∀ j : ℕ, (F s)^[j] p i = p i from h N
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      simp [hF, he, hi]
  · have key : ∀ j : ℕ, j ≤ N → (F 1)^[j] p = p + ((j : ℝ) / N * δ) • e := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have hmem : (j : ℝ) / N * δ ∈ uIcc 0 δ := by
          have h0 : 0 ≤ (j : ℝ) / N := by positivity
          have h1 : (j : ℝ) / N ≤ 1 :=
            (div_le_one hN0).2 (by exact_mod_cast (Nat.le_of_succ_le hj))
          rcases le_total 0 δ with h | h
          · exact mem_uIcc.2 (Or.inl ⟨mul_nonneg h0 h, mul_le_of_le_one_left h h1⟩)
          · exact mem_uIcc.2 (Or.inr ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h0 h⟩)
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
        simp only [hF, Real.smoothTransition.one, hp _ hmem]
        rw [add_assoc, ← add_smul]
        congr 2
        push_cast
        ring
    simpa [hN0.ne'] using key N le_rfl

end Skein.RogerYang.Quantum
