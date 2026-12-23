import Canon.Lemmas.QuantumSl2.HabiroPProduct
import Canon.Lemmas.QuantumSl2.HabiroPFiltration

/-!
# The filtration of Habiro's `P` is separated

For a unit `v` of a field that is not a root of unity, the points `v^{2i+1} + v^{-2i-1}` are
pairwise distinct, so a polynomial of `P_k` of degree less than `k`, which vanishes at `k` of
them, is `0`. Hence the intersection of the `P_k` is `0`.
-/

noncomputable section

open Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ)

/-- A unit that is not a root of unity has no positive power equal to `1`. -/
theorem val_pow_ne_one (hv : ¬IsOfFinOrder v) {n : ℕ} (hn : n ≠ 0) : (v : 𝕜) ^ n ≠ 1 := fun h =>
  hv (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, Units.ext (by simpa using h)⟩)

/-- For `v` not a root of unity the points `v^{2i+1} + v^{-2i-1}` are pairwise distinct. -/
theorem habiroRoot_injective (hv : ¬IsOfFinOrder v) :
    Function.Injective fun i : ℕ => (v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1) := by
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have aux : ∀ i j : ℕ, i < j →
      (v : 𝕜) ^ (2 * i + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * i + 1) ≠
        (v : 𝕜) ^ (2 * j + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * j + 1) := by
    intro i j hij h
    rw [Units.val_inv_eq_inv_val, inv_pow, inv_pow] at h
    have ha : (v : 𝕜) ^ (2 * i + 1) ≠ 0 := pow_ne_zero _ hv0
    have hb : (v : 𝕜) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hv0
    have key : ((v : 𝕜) ^ (2 * i + 1) - (v : 𝕜) ^ (2 * j + 1)) *
        ((v : 𝕜) ^ (2 * i + 1) * (v : 𝕜) ^ (2 * j + 1) - 1) = 0 := by
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.1 key with h1 | h1
    · have e : (v : 𝕜) ^ (2 * j + 1) = (v : 𝕜) ^ (2 * i + 1) * (v : 𝕜) ^ (2 * (j - i)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [sub_eq_zero, e] at h1
      exact val_pow_ne_one v hv (n := 2 * (j - i)) (by omega)
        (mul_left_cancel₀ ha (by rw [← h1, mul_one]))
    · rw [sub_eq_zero, ← pow_add] at h1
      exact val_pow_ne_one v hv (n := 2 * i + 1 + (2 * j + 1)) (by omega) h1
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (aux i j hij h).elim
  · exact hij
  · exact (aux j i hij h.symm).elim

/-- For `v` not a root of unity no `P̃_n'` is `0`. -/
theorem habiroPTilde_ne_zero (hv : ¬IsOfFinOrder v) (n : ℕ) : habiroPTilde v n ≠ 0 := by
  induction n with
  | zero =>
    rw [habiroPTilde, habiroPPrime, habiroP]
    simp [balancedFallingProd]
  | succ n ih =>
    rw [habiroPTilde_succ]
    exact mul_ne_zero (C_ne_zero.2 (mul_ne_zero v.ne_zero (inv_ne_zero (qNum_sq_ne_zero v hv n))))
      (mul_ne_zero ih (X_sub_C_ne_zero _))

/-- `P̃_n'` has degree at most `n`. -/
theorem natDegree_habiroPTilde_le (n : ℕ) : (habiroPTilde v n).natDegree ≤ n := by
  have h : (habiroP v n).natDegree = n := by
    rw [habiroP, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [habiroPTilde, habiroPPrime]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans h.le)

/-- For `v` not a root of unity, a polynomial of `P_k` of degree less than `k` is `0`: it vanishes
at the `k` distinct points `v^{2i+1} + v^{-2i-1}`, `i < k`. In particular the intersection of the
`P_k` is `0`. -/
theorem eq_zero_of_mem_pFiltration_of_natDegree_lt (hv : ¬IsOfFinOrder v) {k : ℕ} {p : 𝕜[X]}
    (hp : p ∈ pFiltration v k) (hdeg : p.natDegree < k) : p = 0 :=
  eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun i : Fin k => (v : 𝕜) ^ (2 * (i : ℕ) + 1) + ((v⁻¹ : 𝕜ˣ) : 𝕜) ^ (2 * (i : ℕ) + 1))
    (fun i j h => Fin.ext (habiroRoot_injective v hv h))
    (fun i => eval_root_eq_zero_of_mem_pFiltration v i.2 hp) (by simpa using hdeg)

end QuantumSl2

end
