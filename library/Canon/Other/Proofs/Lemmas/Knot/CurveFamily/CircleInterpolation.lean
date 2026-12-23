import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Reparametrisations of the circle through given points

Finitely many parameters in cyclic order are taken to any others in the same order by a smooth
direction-preserving change of parameter: a line of small slope plus one smooth staircase for
each interval.

## Main result

* `Canon.CircleReparam.exists_through`.
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Canon

/-- A smooth staircase: it rises by one on each interval `[k, k + l]` and is constant up to the
next whole number. -/
def smoothStep (l u : ℝ) : ℝ := ⌊u⌋ + Real.smoothTransition (Int.fract u / l)

variable {l : ℝ}

/-- Near a whole number the staircase is a sum of two transitions. -/
theorem smoothStep_eq (hl : 0 < l) (hl1 : l ≤ 1) {k : ℤ} {u : ℝ} (h₁ : (k : ℝ) - 1 < u)
    (h₂ : u < k + 1) : smoothStep l u =
      k - 1 + Real.smoothTransition ((u - k + 1) / l) + Real.smoothTransition ((u - k) / l) := by
  rcases lt_or_ge u k with hu | hu
  · rw [smoothStep, Int.fract, (Int.floor_eq_iff (z := k - 1)).2 (by push_cast; constructor <;> linarith),
      Real.smoothTransition.zero_of_nonpos (x := (u - k) / l)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)]
    push_cast
    ring_nf
  · rw [smoothStep, Int.fract, (Int.floor_eq_iff (z := k)).2 (by constructor <;> linarith),
      Real.smoothTransition.one_of_one_le (x := (u - k + 1) / l)
        (by rw [le_div_iff₀ hl]; linarith)]
    ring

/-- The staircase is smooth. -/
theorem contDiff_smoothStep (hl : 0 < l) (hl1 : l ≤ 1) : ContDiff ℝ ∞ (smoothStep l) :=
  contDiff_iff_contDiffAt.2 fun x => by
    refine ContDiffAt.congr_of_eventuallyEq (f := fun u : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ℝ) - 1 +
      Real.smoothTransition ((u - ⌊x + 1 / 2⌋ + 1) / l) +
      Real.smoothTransition ((u - ⌊x + 1 / 2⌋) / l)) ?_ ?_
    · exact ((contDiff_const.add (Real.smoothTransition.contDiff.comp (by fun_prop))).add
        (Real.smoothTransition.contDiff.comp (by fun_prop))).contDiffAt
    · have h₁ := Int.floor_le (x + 1 / 2)
      have h₂ := Int.lt_floor_add_one (x + 1 / 2)
      filter_upwards [Ioo_mem_nhds (show ((⌊x + 1 / 2⌋ : ℤ) : ℝ) - 1 < x by linarith)
        (show x < (⌊x + 1 / 2⌋ : ℤ) + 1 by linarith)] with u hu
      exact smoothStep_eq hl hl1 hu.1 hu.2

/-- The staircase is monotone. -/
theorem monotone_smoothStep (hl : 0 < l) : Monotone (smoothStep l) := fun u v huv => by
  unfold smoothStep
  rcases (Int.floor_le_floor huv).eq_or_lt with h | h
  · rw [Int.fract, Int.fract, h]
    have := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (show u - ⌊v⌋ ≤ v - ⌊v⌋ by linarith) hl.le)
    linarith
  · have h' : (⌊u⌋ : ℝ) + 1 ≤ ⌊v⌋ := by exact_mod_cast h
    linarith [Real.smoothTransition.le_one (Int.fract u / l),
      Real.smoothTransition.nonneg (Int.fract v / l)]

/-- The staircase commutes with the shift by one. -/
theorem smoothStep_add_one (l u : ℝ) : smoothStep l (u + 1) = smoothStep l u + 1 := by
  simp [smoothStep]; ring

/-- The staircase vanishes on `[l - 1, 0]`. -/
theorem smoothStep_eq_zero (hl : 0 < l) (hl1 : l ≤ 1) {u : ℝ} (h₁ : l - 1 ≤ u) (h₂ : u ≤ 0) :
    smoothStep l u = 0 := by
  rw [smoothStep_eq hl hl1 (k := 0) (by simp; linarith) (by simp; linarith)]
  simp [Real.smoothTransition.one_of_one_le
    (show 1 ≤ (u + 1) / l by rw [le_div_iff₀ hl]; linarith),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h₂ hl.le)]

/-- Finitely many parameters in cyclic order are carried to any others in the same order by a
change of parameter of the circle. -/
theorem CircleReparam.exists_through {n : ℕ} {t p : ℕ → ℝ} (ht : StrictMonoOn t (Iic n))
    (hp : StrictMonoOn p (Iic n)) (htn : t n = t 0 + 1) (hpn : p n = p 0 + 1) :
    ∃ h : CircleReparam, ∀ k ≤ n, h.toFun (t k) = p k := by
  classical
  have hlt : ∀ i < n, t i < t (i + 1) ∧ p i < p (i + 1) := fun i hi =>
    ⟨ht (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.lt_succ_self,
      hp (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.lt_succ_self⟩
  have hn : (Finset.range n).Nonempty := by
    rcases n with _ | n
    · linarith
    · exact ⟨0, Finset.mem_range.2 n.succ_pos⟩
  have hle : ∀ i ≤ n, t 0 ≤ t i ∧ t i ≤ t 0 + 1 := fun i hi =>
    ⟨ht.monotoneOn (mem_Iic.2 (Nat.zero_le n)) (mem_Iic.2 hi) (Nat.zero_le i),
      htn ▸ ht.monotoneOn (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi⟩
  set c := (Finset.range n).inf' hn fun i => (p (i + 1) - p i) / 2
  have hc : 0 < c := (Finset.lt_inf'_iff hn).2 fun i hi => by
    linarith [(hlt i (Finset.mem_range.1 hi)).2]
  set l : ℕ → ℝ := fun i => t (i + 1) - t i
  have hl : ∀ i < n, 0 < l i ∧ l i ≤ 1 := fun i hi =>
    ⟨by simp only [l]; linarith [(hlt i hi).1],
      by simp only [l]; linarith [(hle i hi.le).1, (hle (i + 1) hi).2]⟩
  set a : ℕ → ℝ := fun i => p (i + 1) - p i - c * l i
  have ha : ∀ i < n, 0 ≤ a i := fun i hi => by
    have h₁ : c ≤ (p (i + 1) - p i) / 2 :=
      Finset.inf'_le (fun i => (p (i + 1) - p i) / 2) (Finset.mem_range.2 hi)
    have h₂ : c * l i ≤ c := mul_le_of_le_one_right hc.le (hl i hi).2
    simp only [a]
    linarith [(hlt i hi).2]
  set f : ℝ → ℝ := fun x => p 0 + c * (x - t 0) +
    ∑ i ∈ Finset.range n, a i * (smoothStep (l i) (x - t i) - smoothStep (l i) (t 0 - t i))
  have hsum : ∑ i ∈ Finset.range n, a i = 1 - c := by
    simp only [a, l, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub p, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub t, hpn, htn]
    ring
  have hfs : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add
      (ContDiff.sum fun i hi => contDiff_const.mul
        (((contDiff_smoothStep (hl i (Finset.mem_range.1 hi)).1
          (hl i (Finset.mem_range.1 hi)).2).comp (contDiff_id.sub contDiff_const)).sub
            contDiff_const))
  have hfd : ∀ x, 0 < deriv f x := fun x => by
    have hm : Monotone fun y => f y - c * y := fun y z hyz => by
      simp only [f]
      have := Finset.sum_le_sum (s := Finset.range n) fun i hi =>
        mul_le_mul_of_nonneg_left (sub_le_sub_right (monotone_smoothStep
          (hl i (Finset.mem_range.1 hi)).1 (sub_le_sub_right hyz (t i)))
            (smoothStep (l i) (t 0 - t i))) (ha i (Finset.mem_range.1 hi))
      linarith
    have h₁ : HasDerivAt (fun y => f y - c * y) (deriv f x - c * 1) x :=
      ((hfs.differentiable (by simp)) x).hasDerivAt.sub ((hasDerivAt_id x).const_mul c)
    rw [mul_one] at h₁
    linarith [h₁.deriv ▸ hm.deriv_nonneg (x := x)]
  refine ⟨⟨f, hfs, hfd, fun x => ?_⟩, fun k hk => ?_⟩
  · simp only [f, add_sub_right_comm x 1, smoothStep_add_one, mul_sub, Finset.sum_sub_distrib,
      mul_add, mul_one, Finset.sum_add_distrib, hsum]
    ring
  · show f (t k) = p k
    have hterm : ∀ i ∈ Finset.range n,
        a i * (smoothStep (l i) (t k - t i) - smoothStep (l i) (t 0 - t i)) =
          if i < k then a i else 0 := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      obtain ⟨hl₀, hl₁⟩ := hl i hi
      have h0 : smoothStep (l i) (t 0 - t i) = 0 := smoothStep_eq_zero hl₀ hl₁
        (by simp only [l]; linarith [(hle (i + 1) hi).2]) (by linarith [(hle i hi.le).1])
      rw [h0, sub_zero]
      split_ifs with hik
      · have h1 : t (i + 1) ≤ t k := ht.monotoneOn (mem_Iic.2 hi) (mem_Iic.2 hk) hik
        rw [show t k - t i = (t k - t i - 1) + 1 by ring, smoothStep_add_one,
          smoothStep_eq_zero hl₀ hl₁ (by simp only [l]; linarith)
            (by linarith [(hle i hi.le).1, (hle k hk).2])]
        ring
      · have h1 : t k ≤ t i := ht.monotoneOn (mem_Iic.2 hk) (mem_Iic.2 hi.le) (not_lt.1 hik)
        rw [smoothStep_eq_zero hl₀ hl₁
          (by simp only [l]; linarith [(hle k hk).1, (hle (i + 1) hi).2]) (by linarith), mul_zero]
    simp only [f]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      show (Finset.range n).filter (· < k) = Finset.range k from by ext; simp; omega]
    simp only [a, l, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub p, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub t]
    ring

end Canon

end
