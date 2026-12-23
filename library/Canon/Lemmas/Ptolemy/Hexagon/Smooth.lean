/-
Determinants, corner frames and prescribed minors, depending smoothly on parameters.
-/
import Canon.Lemmas.Ptolemy.GenericConnected
import Canon.Lemmas.Ptolemy.Hexagon.PairFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Smooth families of columns

Route: prescribed minors are reached column by column as in `Ptolemy.exists_triple`; every step
only divides by a minor that does not vanish, so smooth data give smooth columns.

## Main results

* `Ptolemy.contDiff_pairFrame`: corner frames depend smoothly on representatives.
* `Ptolemy.exists_contDiff_triple`: a smooth third sequence with prescribed smooth minors.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff

namespace Ptolemy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma contDiff_colSeq {M : E → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i k, ContDiff ℝ ∞ fun x => M x i k) (k : ℕ) (i : Fin n) :
    ContDiff ℝ ∞ fun x => colSeq (M x) k i := by
  by_cases h : k < n
  · simp only [colSeq_apply _ h]; exact hM _ _
  · simp only [colSeq, dif_neg h, Pi.zero_apply]; exact contDiff_const

lemma contDiff_blockCol {A B C : E → ℕ → Fin n → ℂ}
    (hA : ∀ k i, ContDiff ℝ ∞ fun x => A x k i) (hB : ∀ k i, ContDiff ℝ ∞ fun x => B x k i)
    (hC : ∀ k i, ContDiff ℝ ∞ fun x => C x k i) (t : Fin 4 → ℕ) (k : ℕ) (i : Fin n) :
    ContDiff ℝ ∞ fun x => blockCol ![A x, B x, C x, 0] t k i := by
  simp only [blockCol]
  split_ifs
  · simpa using hA _ _
  · simpa using hB _ _
  · simpa using hC _ _
  · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : E => (0 : ℂ))

lemma contDiff_consDet (hn : 0 < n) {U : E → ℕ → Fin n → ℂ} {v : E → Fin n → ℂ}
    (hU : ∀ k i, ContDiff ℝ ∞ fun x => U x k i) (hv : ∀ i, ContDiff ℝ ∞ fun x => v x i) :
    ContDiff ℝ ∞ fun x => consDet hn (U x) (v x) := by
  simp only [consDet_apply, seqDet]
  refine contDiff_det fun i k => ?_
  simp only [of_apply, insertSeq]
  split_ifs <;> first | exact hv _ | exact hU _ _

/-- Corner frames depend smoothly on the two matrices. -/
theorem contDiff_pairFrame {A B : E → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiff ℝ ∞ fun x => A x i k) (hB : ∀ i k, ContDiff ℝ ∞ fun x => B x i k)
    (hgen : ∀ x a b, a + b = n → pairDet (A x) (B x) a b ≠ 0) (i r : Fin n) :
    ContDiff ℝ ∞ fun x => pairFrame (A x) (B x) i r := by
  have hU : ∀ i k, ContDiff ℝ ∞ fun x => pairBasis (A x) (B x) r i k := fun i k => by
    have h0 : ∀ k i, ContDiff ℝ ∞ fun _ : E => (0 : ℕ → Fin n → ℂ) k i := fun _ _ =>
      contDiff_const
    exact contDiff_blockCol (contDiff_colSeq hA) (contDiff_colSeq hB) h0 _ _ _
  simp only [pairFrame, of_apply]
  refine (hA i r).sub (ContDiff.sum fun l _ => ?_)
  by_cases hl : l < r
  · simp only [if_pos hl, cramer_apply, div_eq_mul_inv]
    refine ContDiff.mul (ContDiff.mul (contDiff_det fun i k => ?_) ((contDiff_det hU).inv
      fun x => by rw [det_pairBasis]; exact hgen x _ _ (by have := r.2; omega))) (hA i l)
    simp only [updateCol_apply]
    split_ifs
    · exact hA _ _
    · exact hU _ _
  · simp only [if_neg hl]; exact contDiff_const

lemma exists_contDiff_right_next (hn : 0 < n) {A B C : E → ℕ → Fin n → ℂ}
    (hA : ∀ k i, ContDiff ℝ ∞ fun x => A x k i) (hB : ∀ k i, ContDiff ℝ ∞ fun x => B x k i)
    (hC : ∀ k i, ContDiff ℝ ∞ fun x => C x k i) {m : ℕ}
    (hgen : ∀ x a b, a + b + m = n → tripleDet (A x) (B x) (C x) a b m ≠ 0) (val : E → ℕ → ℂ)
    (hval : ∀ b, ContDiff ℝ ∞ fun x => val x b) :
    ∃ v : E → Fin n → ℂ, (∀ i, ContDiff ℝ ∞ fun x => v x i) ∧ ∀ x a b, a + b + m + 1 = n →
      consDet hn (blockCol ![A x, B x, C x, 0] ![a, b, m, 0]) (v x) = val x b := by
  suffices ∀ j, ∃ v : E → Fin n → ℂ, (∀ i, ContDiff ℝ ∞ fun x => v x i) ∧
      ∀ x a b, a + b + m + 1 = n → a < j →
        consDet hn (blockCol ![A x, B x, C x, 0] ![a, b, m, 0]) (v x) = val x b by
    obtain ⟨v, hv, hv'⟩ := this n
    exact ⟨v, hv, fun x a b h => hv' x a b h (by omega)⟩
  intro j
  induction j with
  | zero => exact ⟨0, fun i => contDiff_const, fun _ a b _ h => absurd h (Nat.not_lt_zero a)⟩
  | succ j ih =>
    obtain ⟨v, hvs, hv⟩ := ih
    by_cases hj : j + m + 1 ≤ n
    swap
    · exact ⟨v, hvs, fun x a b h ha => hv x a b h (by omega)⟩
    set b₀ := n - (j + m + 1) with hb₀
    let φ : E → (Fin n → ℂ) →ₗ[ℂ] ℂ := fun x =>
      consDet hn (blockCol ![A x, B x, C x, 0] ![j, b₀, m, 0])
    have hpivot : ∀ x, φ x (B x b₀) ≠ 0 := fun x h0 => hgen x j (b₀ + 1) (by omega) (by
      rw [tripleDet_succ_middle (A x) (B x) (C x) hn (by omega)]
      simp only [φ] at h0
      rw [h0, mul_zero])
    refine ⟨fun x => v x + ((val x b₀ - φ x (v x)) / φ x (B x b₀)) • B x b₀, fun i => ?_,
      fun x a b h ha => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      have hφ : ∀ w : E → Fin n → ℂ, (∀ i, ContDiff ℝ ∞ fun x => w x i) →
          ContDiff ℝ ∞ fun x => φ x (w x) := fun w hw =>
        contDiff_consDet hn (contDiff_blockCol hA hB hC _) hw
      exact (hvs i).add ((((hval b₀).sub (hφ v hvs)).mul
        ((hφ _ (hB b₀)).inv hpivot)).mul (hB b₀ i))
    rw [map_add, map_smul, smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
    · rw [hv x a b h ha, consDet_middle_eq_zero _ _ _ hn h (j := b₀) (by omega), mul_zero, add_zero]
    · subst ha
      obtain rfl : b = b₀ := by omega
      exact (congrArg _ (div_mul_cancel₀ _ (hpivot x))).trans (add_sub_cancel _ _)

/-- A smooth third sequence with prescribed smooth minors. -/
theorem exists_contDiff_triple {A B : E → ℕ → Fin n → ℂ}
    (hA : ∀ k i, ContDiff ℝ ∞ fun x => A x k i) (hB : ∀ k i, ContDiff ℝ ∞ fun x => B x k i)
    (val : E → ℕ → ℕ → ℕ → ℂ) (hvs : ∀ a b m, ContDiff ℝ ∞ fun x => val x a b m)
    (hval : ∀ x a b m, a + b + m = n → val x a b m ≠ 0)
    (hAB : ∀ x a b, a + b = n → tripleDet (A x) (B x) 0 a b 0 = val x a b 0) :
    ∃ C : E → ℕ → Fin n → ℂ, (∀ k i, ContDiff ℝ ∞ fun x => C x k i) ∧
      ∀ x a b m, a + b + m = n → tripleDet (A x) (B x) (C x) a b m = val x a b m := by
  suffices ∀ j, ∃ C : E → ℕ → Fin n → ℂ, (∀ k i, ContDiff ℝ ∞ fun x => C x k i) ∧
      ∀ x a b m, a + b + m = n → m ≤ j → tripleDet (A x) (B x) (C x) a b m = val x a b m by
    obtain ⟨C, hC, hC'⟩ := this n
    exact ⟨C, hC, fun x a b m h => hC' x a b m h (by omega)⟩
  intro j
  induction j with
  | zero =>
    exact ⟨0, fun k i => contDiff_const, fun x a b m h hm => by
      obtain rfl := Nat.le_zero.1 hm
      exact hAB x a b h⟩
  | succ j ih =>
    obtain ⟨C, hCs, hC⟩ := ih
    by_cases hj : j + 1 ≤ n
    swap
    · exact ⟨C, hCs, fun x a b m h hm => hC x a b m h (by omega)⟩
    have hn : 0 < n := by omega
    obtain ⟨v, hv', hv⟩ := exists_contDiff_right_next hn hA hB hCs (m := j)
      (fun x a b h => hC x a b j h le_rfl ▸ hval x a b j h)
      (fun x b => (-1) ^ (n - 1) * val x (n - (b + j + 1)) b (j + 1))
      (fun b => contDiff_const.mul (hvs _ _ _))
    refine ⟨fun x => Function.update (C x) j (v x), fun k i => ?_, fun x a b m h hm => ?_⟩
    · by_cases hk : k = j
      · subst hk; simpa using hv' i
      · simpa [Function.update_of_ne hk] using hCs k i
    rcases lt_or_eq_of_le hm with hm | rfl
    · rw [tripleDet_congr (C' := C x) h (fun _ _ => rfl) (fun _ _ => rfl)
        (fun l hl => Function.update_of_ne (Nat.ne_of_lt (by omega)) _ _), hC x a b m h (by omega)]
    · rw [tripleDet_succ_right _ _ _ hn (by omega)]
      simp only [Function.update_self]
      have e : consDet hn (blockCol ![A x, B x, Function.update (C x) j (v x), 0] ![a, b, j, 0])
          (v x) = consDet hn (blockCol ![A x, B x, C x, 0] ![a, b, j, 0]) (v x) := by
        refine seqDet_congr fun k hk => ?_
        simp only [insertSeq, Nat.not_lt_zero, if_false]
        split_ifs with hk0
        · rfl
        obtain ⟨i, l, hl, hkl⟩ := exists_start_add (t := ![a, b, j, 0]) (k := k - 1)
          (by simp [Fin.sum_univ_four]; omega)
        rw [hkl, blockCol_start_add _ hl, blockCol_start_add _ hl]
        fin_cases i <;> simp_all [Function.update_of_ne, Nat.ne_of_lt]
      rw [e, hv x a b (by omega), show n - (b + j + 1) = a by omega,
        show a + b + j = n - 1 by omega, ← mul_assoc, ← mul_pow]
      simp

end Ptolemy

end
