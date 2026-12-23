/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Order.Field
import Canon.Lemmas.Skein.EndGluing.Itinerary

/-!
# Chains of strips run through at constant speed

Strips `S δ`, one for each directed piece `δ`, which depend on a parameter `u`, are put one after
the other along a walk `w 0, …, w (K - 1)` or round a cycle `c 0, …, c (K - 1)`, each strip
taking the length `1 / K` of the lengthwise variable.  When each strip runs on into the next
(`S (w (k + 1)) (u, x, t) = S (w k) (u, 1 + x, t)` near `x = 0` on the closed strip), the chain
is, near every point, one of its strips up to an affine change of the lengthwise variable.

## Main definitions and results

* `Skein.EndGluing.walkMap S w K`, `Skein.EndGluing.cycleMap S c K`: the chains.
* `Skein.EndGluing.eventually_walkMap_eq`, `Skein.EndGluing.eventually_cycleMap_eq`: their local
  form.
* `Skein.EndGluing.walkMap_window`, `Skein.EndGluing.cycleMap_window`: every strip of the chain
  is a lengthwise window of it.
* `Skein.EndGluing.cycleMap_add_one`: the chain of a cycle has period `1`.
-/

open Set Function

open scoped Topology

noncomputable section

namespace Skein

namespace EndGluing

variable {V : Type*} {P : Type*}

/-- Two consecutive strips of a chain give the same point near their junction: if the
lengthwise parameter `y` is within `ρ ≤ 1` of a parameter `y₀` of the `k`-th strip, and `y` lies
in the `i`-th strip, then `i` is `k - 1`, `k` or `k + 1` and the `i`-th strip at `y` is the `k`-th
strip at `y`, provided the strips run on into each other where this is used. -/
theorem strip_eq_of_near {S : P × Bool → ℝ × ℝ × ℝ → V} {d : ℤ → P × Bool} {ρ : ℝ} (hρ : ρ ≤ 1)
    {k i : ℤ} {y y₀ u t : ℝ} (hk1 : (k : ℝ) ≤ y₀) (hk2 : y₀ ≤ k + 1) (hy : |y - y₀| < ρ)
    (hi1 : (i : ℝ) ≤ y) (hi2 : y ≤ i + 1)
    (hnext : i = k + 1 → ∀ x, |x| < ρ → S (d (k + 1)) (u, x, t) = S (d k) (u, 1 + x, t))
    (hprev : i + 1 = k → ∀ x, |x| < ρ → S (d (i + 1)) (u, x, t) = S (d i) (u, 1 + x, t)) :
    S (d i) (u, y - i, t) = S (d k) (u, y - k, t) := by
  have hy' := abs_lt.1 hy
  have h1 : i < k + 2 := by exact_mod_cast (show (i : ℝ) < k + 2 by linarith)
  have h2 : k < i + 2 := by exact_mod_cast (show (k : ℝ) < i + 2 by linarith)
  rcases (show i = k ∨ i = k + 1 ∨ i + 1 = k by omega) with rfl | h | h
  · rfl
  · subst h
    have hx : |y - ((k + 1 : ℤ) : ℝ)| < ρ := by
      push_cast at hi1 ⊢
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [hnext rfl _ hx]
    congr 2
    push_cast
    ring_nf
  · subst h
    have hx : |y - ((i + 1 : ℤ) : ℝ)| < ρ := by
      push_cast at hk1 ⊢
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    rw [hprev rfl _ hx]
    congr 2
    push_cast
    ring_nf

/-! ### Walks -/

/-- The chain of the strips of a walk of `K` directed pieces: on the `k`-th interval of length
`1 / K` of `[0, 1]` it is the strip of the `k`-th piece. -/
def walkMap (S : P × Bool → ℝ × ℝ × ℝ → V) (w : ℕ → P × Bool) (K : ℕ) (u : ℝ) (q : ℝ × ℝ) : V :=
  S (w (min ⌊(K : ℝ) * q.1⌋₊ (K - 1))) (u, K * q.1 - (min ⌊(K : ℝ) * q.1⌋₊ (K - 1) : ℕ), q.2)

/-- The index of the strip of a walk at the lengthwise parameter `s` of `[0, 1]`. -/
theorem walkIndex_spec {K : ℕ} (hK : 0 < K) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((min ⌊(K : ℝ) * s⌋₊ (K - 1) : ℕ) : ℝ) ≤ K * s ∧
      (K : ℝ) * s ≤ (min ⌊(K : ℝ) * s⌋₊ (K - 1) : ℕ) + 1 ∧ min ⌊(K : ℝ) * s⌋₊ (K - 1) < K := by
  have hy0 : 0 ≤ (K : ℝ) * s := by positivity
  have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = K := by
    rw [Nat.cast_sub hK]
    simp
  refine ⟨(Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hy0), ?_,
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK one_pos)⟩
  rcases le_total ⌊(K : ℝ) * s⌋₊ (K - 1) with h | h
  · rw [min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · rw [min_eq_right h, hK1]
    have : (K : ℝ) * s ≤ K * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    linarith

/-- **The local form of the chain of a walk.**  Near a parameter of the closed interval of the
`k`-th strip, the chain of a walk is the `k`-th strip, on `[0, 1]` and on the closed strip. -/
theorem eventually_walkMap_eq {S : P × Bool → ℝ × ℝ × ℝ → V} {w : ℕ → P × Bool} {K : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (w (k + 1)) (u, x, t) = S (w k) (u, 1 + x, t))
    {k : ℕ} (hk : k < K) {s₀ : ℝ} (h1 : (k : ℝ) ≤ K * s₀) (h2 : (K : ℝ) * s₀ ≤ k + 1) :
    ∀ᶠ s in 𝓝 s₀, 0 ≤ s → s ≤ 1 → ∀ u t, |t| ≤ 1 →
      walkMap S w K u (s, t) = S (w k) (u, K * s - k, t) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  filter_upwards [Metric.ball_mem_nhds s₀ (div_pos hρ hKpos)] with s hs h0 h1' u t ht
  have hs' : |(K : ℝ) * s - K * s₀| < ρ := by
    rw [← mul_sub, abs_mul, abs_of_pos hKpos]
    have : |s - s₀| < ρ / K := by simpa [Real.dist_eq] using hs
    calc (K : ℝ) * |s - s₀| < K * (ρ / K) := mul_lt_mul_of_pos_left this hKpos
      _ = ρ := by field_simp
  obtain ⟨hi1, hi2, hiK⟩ := walkIndex_spec hK h0 h1'
  set i : ℕ := min ⌊(K : ℝ) * s⌋₊ (K - 1) with hi
  have key := strip_eq_of_near (S := S) (d := fun n : ℤ => w n.toNat) (k := (k : ℤ)) (i := (i : ℤ))
    (u := u) (t := t) hρ1 (by exact_mod_cast h1) (by exact_mod_cast h2) hs'
    (by exact_mod_cast hi1) (by exact_mod_cast hi2)
    (fun hik x hx => by
      have hik' : i = k + 1 := by exact_mod_cast hik
      have := hjoin k (by omega) u x t hx ht
      simpa using this)
    (fun hik x hx => by
      have hik' : i + 1 = k := by exact_mod_cast hik
      have := hjoin i (by omega) u x t hx ht
      simpa using this)
  simpa [walkMap, ← hi] using key

/-- **The strips of a walk are windows of its chain.** -/
theorem walkMap_window {S : P × Bool → ℝ × ℝ × ℝ → V} {w : ℕ → P × Bool} {K : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (w (k + 1)) (u, x, t) = S (w k) (u, 1 + x, t))
    {k : ℕ} (hk : k < K) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (u : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    walkMap S w K u ((k + x) / K, t) = S (w k) (u, x, t) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKs : (K : ℝ) * ((k + x) / K) = k + x := by field_simp
  have hkK : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  have h := (eventually_walkMap_eq hρ hρ1 hK hjoin hk (s₀ := (k + x) / K)
    (by rw [hKs]; linarith) (by rw [hKs]; linarith)).self_of_nhds
    (div_nonneg (by positivity) hKpos.le) ((div_le_one hKpos).2 (by linarith)) u t ht
  rw [h, hKs, add_sub_cancel_left]

/-- Every point of the chain of a walk over the rectangle is a point of one of its strips. -/
theorem walkMap_eq_strip (S : P × Bool → ℝ × ℝ × ℝ → V) (w : ℕ → P × Bool) {K : ℕ} (hK : 0 < K)
    (u : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (t : ℝ) :
    ∃ k < K, ∃ x ∈ Icc (0 : ℝ) 1, s = (k + x) / K ∧ walkMap S w K u (s, t) = S (w k) (u, x, t) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  obtain ⟨hi1, hi2, hiK⟩ := walkIndex_spec hK h0 h1
  refine ⟨_, hiK, K * s - (min ⌊(K : ℝ) * s⌋₊ (K - 1) : ℕ), ⟨by linarith, by linarith⟩, ?_, rfl⟩
  field_simp
  ring

/-! ### Cycles -/

/-- The chain of the strips of a cycle of `K` directed pieces, with period `1`: on the `k`-th
interval of length `1 / K` of `[0, 1]` it is the strip of the `k`-th piece. -/
def cycleMap (S : P × Bool → ℝ × ℝ × ℝ → V) (c : ℕ → P × Bool) (K : ℕ) (u : ℝ) (q : ℝ × ℝ) : V :=
  S (c (⌊(K : ℝ) * q.1⌋ % K).toNat) (u, K * q.1 - ⌊(K : ℝ) * q.1⌋, q.2)

/-- The chain of a cycle has period `1`. -/
theorem cycleMap_add_one (S : P × Bool → ℝ × ℝ × ℝ → V) (c : ℕ → P × Bool) (K : ℕ) (u s t : ℝ) :
    cycleMap S c K u (s + 1, t) = cycleMap S c K u (s, t) := by
  have h1 : ⌊(K : ℝ) * (s + 1)⌋ = ⌊(K : ℝ) * s⌋ + K := by
    rw [mul_add, mul_one]
    exact_mod_cast Int.floor_add_intCast ((K : ℝ) * s) (K : ℤ)
  simp only [cycleMap, h1, Int.add_emod_right]
  congr 2
  push_cast
  ring_nf

/-- The strips of a cycle run on into each other, all round the cycle. -/
theorem cycle_join {S : P × Bool → ℝ × ℝ × ℝ → V} {c : ℕ → P × Bool} {K : ℕ} {ρ : ℝ} (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (c (k + 1)) (u, x, t) = S (c k) (u, 1 + x, t))
    (hwrap : ∀ u x t, |x| < ρ → |t| ≤ 1 → S (c 0) (u, x, t) = S (c (K - 1)) (u, 1 + x, t))
    (m : ℤ) (u x t : ℝ) (hx : |x| < ρ) (ht : |t| ≤ 1) :
    S (c ((m + 1) % K).toNat) (u, x, t) = S (c (m % K).toNat) (u, 1 + x, t) := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have ha0 : 0 ≤ m % K := Int.emod_nonneg m hK'.ne'
  have haK : m % K < K := Int.emod_lt_of_pos m hK'
  have hstep : (m + 1) % K = (m % K + 1) % K := (Int.emod_add_emod m K 1).symm
  rcases lt_or_eq_of_le (show m % K + 1 ≤ K by omega) with h | h
  · rw [hstep, Int.emod_eq_of_lt (by omega) h]
    have e : (m % K + 1).toNat = (m % K).toNat + 1 := by omega
    rw [e]
    exact hjoin _ (by omega) u x t hx ht
  · rw [hstep, h, Int.emod_self]
    have e : (m % K).toNat = K - 1 := by omega
    rw [e]
    exact hwrap u x t hx ht

/-- **The local form of the chain of a cycle.**  Near a parameter of the closed interval
`[n / K, (n + 1) / K]` the chain of a cycle is the strip of the piece `n` modulo `K`, on the
closed strip. -/
theorem eventually_cycleMap_eq {S : P × Bool → ℝ × ℝ × ℝ → V} {c : ℕ → P × Bool} {K : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (c (k + 1)) (u, x, t) = S (c k) (u, 1 + x, t))
    (hwrap : ∀ u x t, |x| < ρ → |t| ≤ 1 → S (c 0) (u, x, t) = S (c (K - 1)) (u, 1 + x, t))
    {n : ℤ} {s₀ : ℝ} (h1 : (n : ℝ) ≤ K * s₀) (h2 : (K : ℝ) * s₀ ≤ n + 1) :
    ∀ᶠ s in 𝓝 s₀, ∀ u t, |t| ≤ 1 →
      cycleMap S c K u (s, t) = S (c (n % K).toNat) (u, K * s - n, t) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  filter_upwards [Metric.ball_mem_nhds s₀ (div_pos hρ hKpos)] with s hs u t ht
  have hs' : |(K : ℝ) * s - K * s₀| < ρ := by
    rw [← mul_sub, abs_mul, abs_of_pos hKpos]
    have : |s - s₀| < ρ / K := by simpa [Real.dist_eq] using hs
    calc (K : ℝ) * |s - s₀| < K * (ρ / K) := mul_lt_mul_of_pos_left this hKpos
      _ = ρ := by field_simp
  exact strip_eq_of_near (S := S) (d := fun m : ℤ => c (m % K).toNat) (k := n)
    (i := ⌊(K : ℝ) * s⌋) (u := u) (t := t) hρ1 h1 h2 hs' (Int.floor_le _)
    (Int.lt_floor_add_one _).le
    (fun _ x hx => cycle_join hK hjoin hwrap n u x t hx ht)
    (fun _ x hx => cycle_join hK hjoin hwrap _ u x t hx ht)

/-- **The strips of a cycle are windows of its chain.** -/
theorem cycleMap_window {S : P × Bool → ℝ × ℝ × ℝ → V} {c : ℕ → P × Bool} {K : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : 0 < K)
    (hjoin : ∀ k, k + 1 < K → ∀ u x t, |x| < ρ → |t| ≤ 1 →
      S (c (k + 1)) (u, x, t) = S (c k) (u, 1 + x, t))
    (hwrap : ∀ u x t, |x| < ρ → |t| ≤ 1 → S (c 0) (u, x, t) = S (c (K - 1)) (u, 1 + x, t))
    {k : ℕ} (hk : k < K) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (u : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    cycleMap S c K u ((k + x) / K, t) = S (c k) (u, x, t) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKs : (K : ℝ) * ((k + x) / K) = k + x := by field_simp
  have h := (eventually_cycleMap_eq hρ hρ1 hK hjoin hwrap (n := (k : ℤ)) (s₀ := (k + x) / K)
    (by rw [hKs]; push_cast; linarith) (by rw [hKs]; push_cast; linarith)).self_of_nhds u t ht
  have e : ((k : ℤ) % K).toNat = k := by
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)]
    simp
  rw [h, hKs, e]
  congr 2
  push_cast
  ring_nf

/-- Every point of the chain of a cycle is a point of one of its strips, and its lengthwise
parameter is determined modulo `1` by the strip and the parameter on it. -/
theorem cycleMap_eq_strip (S : P × Bool → ℝ × ℝ × ℝ → V) (c : ℕ → P × Bool) {K : ℕ} (hK : 0 < K)
    (u s t : ℝ) :
    ∃ k < K, ∃ x ∈ Ico (0 : ℝ) 1, ∃ z : ℤ, s = (k + x) / K + z ∧
      cycleMap S c K u (s, t) = S (c k) (u, x, t) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  set n : ℤ := ⌊(K : ℝ) * s⌋ with hn
  have ha0 : 0 ≤ n % K := Int.emod_nonneg n hK'.ne'
  have haK : n % K < K := Int.emod_lt_of_pos n hK'
  refine ⟨(n % K).toNat, by omega, K * s - n, ⟨by linarith [Int.floor_le ((K : ℝ) * s)],
    by linarith [Int.lt_floor_add_one ((K : ℝ) * s)]⟩, n / K, ?_, rfl⟩
  have h1 : ((n % K).toNat : ℝ) = ((n % K : ℤ) : ℝ) := by
    have : ((n % K).toNat : ℤ) = n % K := Int.toNat_of_nonneg ha0
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  have h2 : ((n % K : ℤ) : ℝ) + K * ((n / K : ℤ) : ℝ) = n := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv n K)
  rw [h1]
  field_simp
  linarith

end EndGluing

end Skein
