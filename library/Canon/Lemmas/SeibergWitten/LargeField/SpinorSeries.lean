/-
Series of spinors and one-forms which solve the Seiberg-Witten equations order by order.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The algebra of series of spinors

The Seiberg-Witten equations with a large perturbation `r` are solved by series in `r⁻¹`. The vector
of a spinor determines the next term of the series of spinors, and the Dirac equation determines the
next one-form, if the rest of the equation is orthogonal to `φ n`.

## Main results

* `SeibergWitten.LargeField.inner_imQ_mul_imQ_mul`: the correction of a spinor with a given vector.
* `SeibergWitten.LargeField.inner_sub_sum_eq_zero`: the rest of the Dirac equation.
* `SeibergWitten.LargeField.exists_seq_of_next`: sequences given by the terms before.
-/

open scoped Quaternion RealInnerProductSpace Matrix
open Finset MonopoleFloer

noncomputable section

namespace SeibergWitten.LargeField

/-- The product with a vector is skew. -/
theorem inner_imQ_mul (v : Fin 3 → ℝ) (a b : ℍ[ℝ]) : ⟪imQ v * a, b⟫ = -⟪a, imQ v * b⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The product with `n` is an isometry. -/
theorem inner_mul_imQ_mul_imQ {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (p q : ℍ[ℝ]) :
    ⟪p * imQ n, q * imQ n⟫ = ⟪p, q⟫ := by
  rw [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_right,
    neg_neg]

/-- The products of a series of vectors with a series of spinors are orthogonal to the spinors. -/
theorem sum_inner_sum_imQ_mul (a : ℕ → Fin 3 → ℝ) (φ : ℕ → ℍ[ℝ]) (m : ℕ) :
    ∑ p ∈ antidiagonal m, ⟪∑ i ∈ (antidiagonal p.1).filter (·.1 ≠ 0),
      imQ (a i.1) * φ i.2, φ p.2⟫ = 0 := by
  simp only [sum_inner, Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨(x.2.1 + x.1.2, x.2.2), (x.2.1, x.1.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, q⟩, i, j⟩ h
    dsimp only
    rw [inner_imQ_mul, real_inner_comm]
    exact neg_add_cancel _
  · rintro ⟨⟨p, q⟩, i, j⟩ h h0 h1
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h1
    obtain rfl : j = q := h1.1.2
    have := inner_imQ_mul (a i) (φ j) (φ j)
    rw [real_inner_comm] at this
    refine h0 ?_
    dsimp only
    rw [real_inner_comm]
    exact self_eq_neg.1 this
  · rintro ⟨⟨p, q⟩, i, j⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_filter] at h ⊢
    exact ⟨by omega, trivial, h.2.2⟩
  · rintro ⟨⟨p, q⟩, i, j⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_filter] at h
    obtain ⟨rfl, rfl, -⟩ := h
    rfl

/-- If the divergence of the vector of a series of spinors vanishes to some order, and the Dirac
equation holds to the order before, then its next term is orthogonal to `φ n`. -/
theorem inner_sub_sum_eq_zero {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {a : ℕ → Fin 3 → ℝ}
    {φ D : ℕ → ℍ[ℝ]} {m : ℕ} (hD : ∀ p ≤ m, D p = ∑ i ∈ (antidiagonal p).filter (·.1 ≠ 0),
      (1 / 2 : ℝ) • (imQ (a i.1) * φ i.2 * imQ n))
    (h0 : ∑ p ∈ antidiagonal (m + 1), ⟪D p.1, φ p.2 * imQ n⟫ = 0) :
    ⟪D (m + 1) - ∑ i ∈ (antidiagonal (m + 1)).filter (·.1 ≠ 0),
      (1 / 2 : ℝ) • (imQ (a i.1) * φ i.2 * imQ n), φ 0 * imQ n⟫ = 0 := by
  have h1 : ∑ p ∈ antidiagonal (m + 1), ⟪∑ i ∈ (antidiagonal p.1).filter (·.1 ≠ 0),
      (1 / 2 : ℝ) • (imQ (a i.1) * φ i.2 * imQ n), φ p.2 * imQ n⟫ = 0 := by
    simp only [← Finset.smul_sum, ← Finset.sum_mul, real_inner_smul_left, inner_mul_imQ_mul_imQ hn,
      ← Finset.mul_sum, sum_inner_sum_imQ_mul, mul_zero]
  have h2 := congrArg₂ (· - ·) h0 h1
  simp only [← Finset.sum_sub_distrib, ← inner_sub_left, sub_zero] at h2
  rwa [Finset.sum_eq_single (m + 1, 0) (fun p hp hp0 => ?_) (by simp)] at h2
  have h3 : p.1 ≤ m := by
    rw [mem_antidiagonal] at hp
    by_contra h
    exact hp0 (Prod.ext (by simp only; omega) (by simp only; omega))
  rw [hD _ h3, sub_self, inner_zero_left]

/-- The vector of two spinors is symmetric. -/
theorem inner_imQ_mul_comm (v n : Fin 3 → ℝ) (φ ψ : ℍ[ℝ]) :
    ⟪imQ v * φ, ψ * imQ n⟫ = ⟪imQ v * ψ, φ * imQ n⟫ := by
  rw [inner_imQ_mul, ← mul_assoc, ← real_inner_comm, inner_mul_imQ, neg_neg]

/-- The correction of a unit spinor whose vector has given components. -/
theorem inner_imQ_mul_imQ_mul {n c : Fin 3 → ℝ} {φ : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1) (hφ : ‖φ‖ = 1)
    (k : Fin 3) : ⟪imQ (Pi.single k 1) * (imQ c * φ * imQ n), φ * imQ n⟫ = -c k := by
  have h (x : ℍ[ℝ]) : ⟪x * φ, φ⟫ = x.re := by
    have h1 : φ * star φ = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hφ]
      simp
    rw [Quaternion.inner_def, mul_assoc, h1, mul_one]
  rw [← mul_assoc, ← mul_assoc, inner_mul_imQ_mul_imQ hn, h]
  fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- A symmetric sum over the pairs of a given sum. -/
theorem sum_antidiagonal_succ_eq {f : ℕ × ℕ → ℝ} (hf : ∀ p q, f (p, q) = f (q, p)) (m : ℕ) :
    ∑ p ∈ antidiagonal (m + 1), f p =
      2 * f (m + 1, 0) + ∑ p ∈ (antidiagonal (m + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0), f p := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 ≠ 0 ∧ p.2 ≠ 0), add_comm]
  congr 1
  have h : (antidiagonal (m + 1)).filter (fun p : ℕ × ℕ => ¬ (p.1 ≠ 0 ∧ p.2 ≠ 0)) =
      {(m + 1, 0), (0, m + 1)} := by
    ext p
    simp only [mem_filter, mem_antidiagonal, mem_insert, mem_singleton, Prod.ext_iff]
    omega
  rw [h, Finset.sum_pair (by simp), hf 0]
  ring

/-- A sequence given by a recursion in which each term depends on the terms before it. -/
theorem exists_seq_of_next {α : Type*} (x : α) {F : (ℕ → α) → ℕ → α}
    (hF : ∀ s s' n, (∀ p ≤ n, s p = s' p) → F s n = F s' n) :
    ∃ s : ℕ → α, s 0 = x ∧ ∀ n, s (n + 1) = F s n := by
  let S : ℕ → ℕ → α := Nat.rec (fun _ => x) fun n t => Function.update t (n + 1) (F t n)
  have hS (n : ℕ) : S (n + 1) = Function.update (S n) (n + 1) (F (S n) n) := rfl
  have h (p n : ℕ) (hp : p ≤ n) : S n p = S p p := by
    induction n, hp using Nat.le_induction with
    | base => rfl
    | succ n hp ih => rw [hS, Function.update_of_ne (by omega), ih]
  refine ⟨fun n => S n n, rfl, fun n => ?_⟩
  beta_reduce
  rw [hS, Function.update_self]
  exact hF _ _ _ fun p hp => h p n hp

end SeibergWitten.LargeField
