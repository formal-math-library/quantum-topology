/-
Racah's formula at the multiples of six spins, and the asymptotics of its triangle coefficients.
-/
import Canon.Lemmas.SixJ.EdgeAlgebra
import Canon.Lemmas.SixJ.Integrand
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Racah's formula along the multiples of six spins

With face sums `T` and pair sums `Q` the Wigner symbol of `k a` is the product of the triangle
coefficients `√(∏ (k (Q - T))! / ∏ (k T + 1)!)` times Racah's sum.  Stirling's formula gives the
asymptotics of the product.
-/

noncomputable section

open Filter Topology Real QuantumGroup SixJ
open scoped Nat

namespace SharedLemmas.PonzanoRegge

/-- The exponential rate of the product of the four triangle coefficients of the multiples of six
lengths. -/
def triangleRate (l : Fin 6 → ℝ) : ℝ :=
  ((∑ a, ∑ b, (pairSum l b - faceSum l a) * log (pairSum l b - faceSum l a)) -
    ∑ a, faceSum l a * log (faceSum l a)) / 2

variable (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ)

/-- The product of the four triangle coefficients of the multiple `k`. -/
def triangleProduct (k : ℕ) : ℝ :=
  √((∏ a, ∏ b, ((k * Q b - k * T a)! : ℝ)) / ∏ a, ((k * T a + 1)! : ℝ))

/-- The face sums and pair sums of admissible spins are natural numbers. -/
theorem exists_natCast_sums {a : Fin 6 → ℚ} (ha : IsAdmissibleSpinTuple a) :
    ∃ T : Fin 4 → ℕ, ∃ Q : Fin 3 → ℕ, (∀ i, faceSum a i = T i) ∧ (∀ b, pairSum a b = Q b) ∧
      ∀ i b, T i ≤ Q b := by
  obtain ⟨⟨⟨n0, n1, n2, e0, e1, e2⟩, a1, a2, a3, s0, hs0⟩, ⟨-, b1, b2, b3, s1, hs1⟩,
    ⟨-, c1, c2, c3, s2, hs2⟩, ⟨-, d1, d2, d3, s3, hs3⟩⟩ := ha
  have hle : ∀ i b, faceSum a i ≤ pairSum a b := fun i b => by
    fin_cases i <;> fin_cases b <;> simp [faceSum, pairSum] <;> linarith
  have hT : ∀ i, ∃ n : ℕ, faceSum a i = n := fun i => by
    fin_cases i
    · exact ⟨s0, by simpa [faceSum] using hs0⟩
    · exact ⟨s1, by simpa [faceSum] using hs1⟩
    · exact ⟨s2, by simpa [faceSum] using hs2⟩
    · exact ⟨s3, by simpa [faceSum] using hs3⟩
  have hQ : ∀ b, ∃ n : ℕ, pairSum a b = n := fun b => by
    have key : ∀ n : ℤ, pairSum a b = n → ∃ m : ℕ, pairSum a b = m := fun n hn => by
      refine ⟨n.toNat, ?_⟩
      have h0 : (0 : ℚ) ≤ n := by
        rw [← hn]
        obtain ⟨m, hm⟩ := hT 0
        exact le_trans (hm ▸ m.cast_nonneg) (hle 0 b)
      rw [hn, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast h0)]
    fin_cases b
    · refine key ((s0 : ℤ) + s3 - n2) ?_
      simp [pairSum]; linarith
    · refine key ((s0 : ℤ) + s2 - n1) ?_
      simp [pairSum]; linarith
    · refine key ((s0 : ℤ) + (s1 : ℤ) - n0) ?_
      simp [pairSum]; linarith
  choose T hT using hT
  choose Q hQ using hQ
  refine ⟨T, Q, hT, hQ, fun i b => ?_⟩
  have := hle i b
  rw [hT, hQ] at this
  exact_mod_cast this

variable {T Q}

/-- Racah's formula at a multiple of admissible spins, for any ordering of the sums. -/
theorem wignerSixJ_multiple {a : Fin 6 → ℚ} (hT : ∀ i, faceSum a i = T i)
    (hQ : ∀ b, pairSum a b = Q b) (hle : ∀ i b, T i ≤ Q b) (k : ℕ) {σ : Equiv.Perm (Fin 4)}
    {τ : Equiv.Perm (Fin 3)} (hσ : Monotone (T ∘ σ)) (hτ : Monotone (Q ∘ τ)) :
    wignerSixJ (fun i => k * a i) =
      triangleProduct T Q k * SixJ.racahSum (T ∘ σ) (Q ∘ τ) k := by
  have hface : ∀ (x : ℚ) i, x = faceSum a i → ⌊(k : ℚ) * x⌋₊ = k * T i := fun x i h => by
    rw [h, hT, ← Nat.cast_mul, Nat.floor_natCast]
  have hpair : ∀ (x : ℚ) b, x = pairSum a b → ⌊(k : ℚ) * x⌋₊ = k * Q b := fun x b h => by
    rw [h, hQ, ← Nat.cast_mul, Nat.floor_natCast]
  have hslot : ∀ (x : ℚ) i b, x = pairSum a b - faceSum a i →
      ⌊(k : ℚ) * x⌋₊ = k * Q b - k * T i := fun x i b h => by
    rw [h, hT, hQ, ← Nat.cast_sub (hle i b), ← Nat.cast_mul, Nat.floor_natCast, Nat.mul_sub]
  have htr : ∀ x y z : ℚ, k * x + k * y - k * z = k * (x + y - z) ∧
      k * x - k * y + k * z = k * (x - y + z) ∧ -(k * x) + k * y + k * z = k * (-x + y + z) ∧
      k * x + k * y + k * z = k * (x + y + z) := fun x y z => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hfour : ∀ x y z u : ℚ, k * (x + y + z) + k * u = k * (x + y + z + u) := fun x y z u => by
    ring
  have hmax : max (max (k * T 0) (k * T 1)) (max (k * T 2) (k * T 3)) = k * T (σ 3) := by
    have h : ∀ i, T i ≤ T (σ 3) := fun i => by
      simpa using hσ (Fin.le_last (σ.symm i))
    have h' : ∀ i, T i ≤ max (max (T 0) (T 1)) (max (T 2) (T 3)) := fun i => by
      fin_cases i <;> simp
    rw [Nat.mul_max_mul_left, Nat.mul_max_mul_left, Nat.mul_max_mul_left]
    congr 1
    exact le_antisymm (max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))) (h' _)
  have hmin : min (k * Q 0) (min (k * Q 1) (k * Q 2)) = k * Q (τ 0) := by
    have h : ∀ b, Q (τ 0) ≤ Q b := fun b => by
      simpa using hτ (Fin.zero_le (τ.symm b))
    have h' : ∀ b, min (Q 0) (min (Q 1) (Q 2)) ≤ Q b := fun b => by
      fin_cases b <;> simp
    rw [Nat.mul_min_mul_left, Nat.mul_min_mul_left]
    congr 1
    exact le_antisymm (h' _) (le_min (h 0) (le_min (h 1) (h 2)))
  unfold wignerSixJ racahFormula
  simp only [(htr _ _ _).1, (htr _ _ _).2.1, (htr _ _ _).2.2.1, (htr _ _ _).2.2.2, hfour]
  rw [hslot (a 0 + a 1 - a 2) 3 0 (by simp [faceSum, pairSum]; ring),
    hslot (a 0 - a 1 + a 2) 2 1 (by simp [faceSum, pairSum]; ring),
    hslot (-a 0 + a 1 + a 2) 1 2 (by simp [faceSum, pairSum]; ring),
    hslot (a 0 + a 4 - a 5) 2 0 (by simp [faceSum, pairSum]; ring),
    hslot (a 0 - a 4 + a 5) 3 1 (by simp [faceSum, pairSum]; ring),
    hslot (-a 0 + a 4 + a 5) 0 2 (by simp [faceSum, pairSum]; ring),
    hslot (a 3 + a 1 - a 5) 1 0 (by simp [faceSum, pairSum]; ring),
    hslot (a 3 - a 1 + a 5) 0 1 (by simp [faceSum, pairSum]; ring),
    hslot (-a 3 + a 1 + a 5) 3 2 (by simp [faceSum, pairSum]; ring),
    hslot (a 3 + a 4 - a 2) 0 0 (by simp [faceSum, pairSum]; ring),
    hslot (a 3 - a 4 + a 2) 1 1 (by simp [faceSum, pairSum]; ring),
    hslot (-a 3 + a 4 + a 2) 2 2 (by simp [faceSum, pairSum]; ring),
    hface (a 0 + a 1 + a 2) 0 (by simp [faceSum]), hface (a 0 + a 4 + a 5) 1 (by simp [faceSum]),
    hface (a 3 + a 1 + a 5) 2 (by simp [faceSum]), hface (a 3 + a 4 + a 2) 3 (by simp [faceSum]),
    hpair (a 0 + a 1 + a 3 + a 4) 0 (by simp [pairSum]),
    hpair (a 0 + a 2 + a 3 + a 5) 1 (by simp [pairSum]),
    hpair (a 1 + a 2 + a 4 + a 5) 2 (by simp [pairSum])]
  congr 1
  · rw [triangleProduct, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [Fin.prod_univ_four, Fin.prod_univ_three, div_mul_div_comm]
    congr 1
    ring
  · simp only [Matrix.cons_val, hmax, hmin, SixJ.racahSum, Function.comp_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Equiv.prod_comp σ (fun i => ((z - k * T i)! : ℝ)),
      Equiv.prod_comp τ (fun b => ((k * Q b - z)! : ℝ))]
    simp [Fin.prod_univ_four, Fin.prod_univ_three]

/-- Stirling's formula for the product of the triangle coefficients. -/
theorem tendsto_triangleProduct {l : Fin 6 → ℝ} (hT : ∀ i, faceSum l i = T i)
    (hQ : ∀ b, pairSum l b = Q b) (hpos : ∀ i, 0 < T i) (hlt : ∀ i b, T i < Q b) :
    Tendsto (fun k : ℕ => triangleProduct T Q k * exp (-(k * triangleRate l))) atTop
      (𝓝 (exp (2 * log π + 2 * log 2 + 1 / 4 * ∑ i, ∑ b, log (pairSum l b - faceSum l i) -
        3 / 4 * ∑ i, log (faceSum l i)))) := by
  have hE : ∀ i b, ((Q b - T i : ℕ) : ℝ) = pairSum l b - faceSum l i := fun i b => by
    rw [hT, hQ, Nat.cast_sub (hlt i b).le]
  have hseq : ∀ n : ℕ, 0 < n → log (n ! : ℝ) =
      log (Stirling.stirlingSeq n) + (log 2 + log n) / 2 + n * (log n - 1) := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [Stirling.stirlingSeq, log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_sqrt (by positivity),
      log_mul two_ne_zero hn'.ne', log_div hn'.ne' (exp_pos 1).ne', log_exp]
    ring
  have hlim : ∀ n : ℕ, 0 < n →
      Tendsto (fun k : ℕ => log (Stirling.stirlingSeq (k * n))) atTop (𝓝 (log π / 2)) :=
          fun n hn => by
    rw [← log_sqrt pi_pos.le]
    exact ((continuousAt_log (by positivity)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
        (tendsto_id.atTop_mul_const' hn)))
  have hone : ∀ n : ℕ, 0 < n →
      Tendsto (fun k : ℕ => log (1 + 1 / ((k : ℝ) * n))) atTop (𝓝 0) := fun n hn => by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (Nat.cast_pos.2 hn : (0 : ℝ) < n))
    simpa [Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp
      (by simpa using h.const_add 1)
  have hmain : Tendsto (fun k : ℕ => ((∑ i, ∑ b, log (Stirling.stirlingSeq (k * (Q b - T i)))) -
      (∑ i, log (Stirling.stirlingSeq (k * T i))) - (∑ i, log (1 + 1 / ((k : ℝ) * T i))) +
      4 * log 2 + (∑ i, ∑ b, log (pairSum l b - faceSum l i)) / 2 -
      3 / 2 * ∑ i, log (faceSum l i)) / 2) atTop (𝓝 (2 * log π + 2 * log 2 +
        1 / 4 * ∑ i, ∑ b, log (pairSum l b - faceSum l i) - 3 / 4 * ∑ i, log (faceSum l i))) := by
    have h := ((((tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun b _ =>
      hlim (Q b - T i) (Nat.sub_pos_of_lt (hlt i b))).sub
      (tendsto_finsetSum Finset.univ fun i _ => hlim (T i) (hpos i))).sub
      (tendsto_finsetSum Finset.univ fun i _ => hone (T i) (hpos i))).add_const (4 * log 2)
      |>.add_const ((∑ i, ∑ b, log (pairSum l b - faceSum l i)) / 2)).sub_const
      (3 / 2 * ∑ i, log (faceSum l i))
    convert h.div_const 2 using 2
    simp
    ring
  refine ((continuous_exp.tendsto _).comp hmain).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [Function.comp_apply, triangleProduct, sqrt_eq_rpow, rpow_def_of_pos (by positivity),
      ← exp_add]
  congr 1
  rw [log_div (by positivity) (by positivity), log_prod fun i _ => by positivity,
    log_prod fun i _ => by positivity]
  have h1 : ∀ i b, log ((k * Q b - k * T i)! : ℝ) = log (Stirling.stirlingSeq (k * (Q b - T i))) +
      (log 2 + log k + log (pairSum l b - faceSum l i)) / 2 +
      k * (pairSum l b - faceSum l i) * (log k + log (pairSum l b - faceSum l i) - 1) :=
          fun i b => by
    have hn := Nat.mul_pos hk (Nat.sub_pos_of_lt (hlt i b))
    rw [← Nat.mul_sub, hseq _ hn, Nat.cast_mul, hE,
      log_mul hk'.ne' (by rw [← hE]; exact_mod_cast (Nat.sub_pos_of_lt (hlt i b)).ne')]
    ring
  have h2 : ∀ i, log ((k * T i + 1)! : ℝ) = log (Stirling.stirlingSeq (k * T i)) +
      log (1 + 1 / ((k : ℝ) * T i)) + (log k + log (faceSum l i)) +
      (log 2 + log k + log (faceSum l i)) / 2 +
      k * faceSum l i * (log k + log (faceSum l i) - 1) := fun i => by
    have hn := Nat.mul_pos hk (hpos i)
    have hn' : (0 : ℝ) < T i := Nat.cast_pos.2 (hpos i)
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), hseq _ hn,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one, hT,
      show (k : ℝ) * T i + 1 = k * T i * (1 + 1 / (k * T i)) by field_simp,
      log_mul (by positivity) (by positivity), log_mul hk'.ne' hn'.ne']
    ring
  simp only [log_prod fun b _ => (Nat.cast_ne_zero (R := ℝ)).2 (Nat.factorial_ne_zero _), h1, h2,
    triangleRate, Fin.sum_univ_four, Fin.sum_univ_three]
  have hs : faceSum l 0 + faceSum l 1 + faceSum l 2 + faceSum l 3 =
      pairSum l 0 + pairSum l 1 + pairSum l 2 := by
    simpa [Fin.sum_univ_four, Fin.sum_univ_three] using sum_faceSum l
  linear_combination (-2 * k * (1 - log k)) * hs

end SharedLemmas.PonzanoRegge
