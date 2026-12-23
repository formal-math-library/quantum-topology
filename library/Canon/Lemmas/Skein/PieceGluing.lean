/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandPatching
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Gluing pieces of bands

Finitely many smooth strips `R p : ℝ × ℝ → V`, of lengths `ℓ p`, each continued at its end by
the next strip `R (ν p)` for a permutation `ν` of the pieces, are swept out by a family of bands:
one band for each cycle of `ν`, run through at constant speed along its pieces.

## Main results

* `Skein.exists_isBandFamily_of_pieces_bandMap`: the family of bands, each of which is on the
  closed strip the band `Skein.PieceGluing.bandMap` of the chain of pieces starting at a
  representative of a cycle of `ν`, and the set it sweeps out.
* `Skein.exists_isBandFamily_of_pieces`: the family of bands, the set it sweeps out, its cores,
  its local form (near each point of a core a band is one of the pieces, up to an affine change
  of the lengthwise parameter), and the integrals along the cores of a density which is multiplied
  by the speed under such changes.
* `Skein.exists_isBandFamily_of_pieces_of_windows`: the same family, of which every piece is a
  lengthwise piece on the closed strip.
-/

open Set Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace PieceGluing

variable {V : Type*} {P : Type*} (R : P → ℝ × ℝ → V) (ℓ : P → ℝ) (ν : Equiv.Perm P)

/-- The lengthwise parameter at which the `k`-th piece of the chain of pieces starting at `p₀`
begins: the sum of the lengths of the pieces `p₀, ν p₀, …, ν^(k-1) p₀`. -/
def offset (p₀ : P) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ℓ (ν^[j] p₀)

/-- The first piece begins at the parameter `0`. -/
@[simp]
theorem offset_zero (p₀ : P) : offset ℓ ν p₀ 0 = 0 := by
  simp [offset]

/-- The piece `k + 1` begins where the piece `k` ends. -/
theorem offset_succ (p₀ : P) (k : ℕ) :
    offset ℓ ν p₀ (k + 1) = offset ℓ ν p₀ k + ℓ (ν^[k] p₀) := by
  simp [offset, Finset.sum_range_succ]

variable {ℓ}

/-- The pieces having positive lengths, their beginnings increase. -/
theorem offset_strictMono (hℓ : ∀ p, 0 < ℓ p) (p₀ : P) : StrictMono (offset ℓ ν p₀) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [offset_succ]
    linarith [hℓ (ν^[k] p₀)]

/-- The pieces begin at nonnegative parameters. -/
theorem offset_nonneg (hℓ : ∀ p, 0 < ℓ p) (p₀ : P) (k : ℕ) : 0 ≤ offset ℓ ν p₀ k :=
  Finset.sum_nonneg fun _ _ => (hℓ _).le

/-- Finitely many pieces of positive lengths have a positive lower bound of their lengths. -/
theorem exists_pos_forall_le_length [Finite P] (hℓ : ∀ p, 0 < ℓ p) :
    ∃ m : ℝ, 0 < m ∧ ∀ p, m ≤ ℓ p := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨1, one_pos, fun p => isEmptyElim p⟩
  · obtain ⟨p₁, hp₁⟩ := Finite.exists_min ℓ
    exact ⟨ℓ p₁, hℓ p₁, hp₁⟩

/-- The `k`-th piece begins after `k` times a lower bound of the lengths. -/
theorem mul_le_offset {m : ℝ} (hm : ∀ p, m ≤ ℓ p) (p₀ : P) (k : ℕ) :
    k * m ≤ offset ℓ ν p₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [offset_succ]
    push_cast
    linarith [hm (ν^[k] p₀)]

/-- After a period of the starting piece, the beginnings of the pieces are shifted by the length
of the period. -/
theorem offset_add_of_isPeriodicPt {p₀ : P} {K : ℕ} (hK : IsPeriodicPt ν K p₀) (k : ℕ) :
    offset ℓ ν p₀ (k + K) = offset ℓ ν p₀ k + offset ℓ ν p₀ K := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_right_comm, offset_succ, offset_succ, ih, iterate_add_apply, hK.eq]
    ring

variable (ℓ) in
/-- The index of the piece containing the lengthwise parameter `x ≥ 0` of the chain of pieces
starting at `p₀`: the least `k` with `x < offset (k + 1)`. -/
def index (p₀ : P) (x : ℝ) : ℕ :=
  sInf {k : ℕ | x < offset ℓ ν p₀ (k + 1)}

/-- A nonnegative parameter lies in the half-open interval of the piece of its index. -/
theorem index_spec {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p) (p₀ : P) {x : ℝ} (hx : 0 ≤ x) :
    offset ℓ ν p₀ (index ℓ ν p₀ x) ≤ x ∧ x < offset ℓ ν p₀ (index ℓ ν p₀ x + 1) := by
  have hne : {k : ℕ | x < offset ℓ ν p₀ (k + 1)}.Nonempty := by
    obtain ⟨k, hk⟩ := exists_nat_gt (x / m)
    refine ⟨k, ?_⟩
    have h1 := mul_le_offset ν hm p₀ (k + 1)
    have h2 : x < k * m := (div_lt_iff₀ hm0).1 hk
    push_cast at h1
    show x < offset ℓ ν p₀ (k + 1)
    nlinarith
  refine ⟨?_, Nat.sInf_mem hne⟩
  rcases Nat.eq_zero_or_pos (index ℓ ν p₀ x) with h0 | hpos
  · rw [h0, offset_zero]
    exact hx
  · have h1 : index ℓ ν p₀ x - 1 ∉ {k : ℕ | x < offset ℓ ν p₀ (k + 1)} :=
      Nat.notMem_of_lt_sInf (Nat.sub_lt hpos one_pos)
    have h2 : index ℓ ν p₀ x - 1 + 1 = index ℓ ν p₀ x := Nat.sub_add_cancel hpos
    simp only [mem_ofPred_eq, not_lt, h2] at h1
    exact h1

/-- The index of a parameter of the half-open interval of the `k`-th piece is `k`. -/
theorem index_eq (hℓ : ∀ p, 0 < ℓ p) (p₀ : P) {x : ℝ} {k : ℕ} (h1 : offset ℓ ν p₀ k ≤ x)
    (h2 : x < offset ℓ ν p₀ (k + 1)) : index ℓ ν p₀ x = k := by
  have hmem : k ∈ {k : ℕ | x < offset ℓ ν p₀ (k + 1)} := h2
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra hlt
  rw [not_le] at hlt
  have h3 : x < offset ℓ ν p₀ (index ℓ ν p₀ x + 1) := Nat.sInf_mem ⟨k, hmem⟩
  have h4 : offset ℓ ν p₀ (index ℓ ν p₀ x + 1) ≤ offset ℓ ν p₀ k :=
    (offset_strictMono ν hℓ p₀).monotone hlt
  linarith

variable (ℓ) in
/-- The chain of pieces starting at `p₀`, unrolled along the half-line: at the lengthwise
parameter `x` it is the piece `ν^k p₀`, `k = index x`, at its own parameter `x - offset k`. -/
def unroll (p₀ : P) (q : ℝ × ℝ) : V :=
  R (ν^[index ℓ ν p₀ q.1] p₀) (q.1 - offset ℓ ν p₀ (index ℓ ν p₀ q.1), q.2)

variable {R}

/-- On the half-open interval of the `k`-th piece the unrolled chain is the `k`-th piece. -/
theorem unroll_eq (hℓ : ∀ p, 0 < ℓ p) (p₀ : P) {x : ℝ} {k : ℕ} (h1 : offset ℓ ν p₀ k ≤ x)
    (h2 : x < offset ℓ ν p₀ (k + 1)) (t : ℝ) :
    unroll R ℓ ν p₀ (x, t) = R (ν^[k] p₀) (x - offset ℓ ν p₀ k, t) := by
  simp only [unroll, index_eq ν hℓ p₀ h1 h2]

/-- The unrolled chain is periodic, with period the length of a period of the starting piece. -/
theorem unroll_add_period {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p) {p₀ : P} {K : ℕ}
    (hK : IsPeriodicPt ν K p₀) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    unroll R ℓ ν p₀ (x + offset ℓ ν p₀ K, t) = unroll R ℓ ν p₀ (x, t) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  obtain ⟨h1, h2⟩ := index_spec ν hm0 hm p₀ hx
  rw [unroll_eq ν hℓ p₀ (k := index ℓ ν p₀ x + K)
      (by rw [offset_add_of_isPeriodicPt ν hK]; linarith)
      (by rw [add_right_comm, offset_add_of_isPeriodicPt ν hK]; linarith),
    unroll_eq ν hℓ p₀ h1 h2, iterate_add_apply, hK.eq, offset_add_of_isPeriodicPt ν hK]
  congr 2
  ring

/-- The unrolled chain does not change under a shift by a multiple of the length of a period. -/
theorem unroll_add_nat_mul {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p) {p₀ : P} {K : ℕ}
    (hK : IsPeriodicPt ν K p₀) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) (j : ℕ) :
    unroll R ℓ ν p₀ (x + j * offset ℓ ν p₀ K, t) = unroll R ℓ ν p₀ (x, t) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 : 0 ≤ x + j * offset ℓ ν p₀ K :=
      add_nonneg hx (mul_nonneg (Nat.cast_nonneg j) (offset_nonneg ν hℓ p₀ K))
    rw [← ih, ← unroll_add_period ν hm0 hm hK h0 t]
    congr 2
    push_cast
    ring

/-- Near the junction of the pieces `j` and `j + 1` of a chain, the unrolled chain is given by
either piece. -/
theorem unroll_junction {ρ : ℝ} (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P) (j : ℕ)
    {x t : ℝ} (hx1 : offset ℓ ν p₀ j < x) (hx2 : x < offset ℓ ν p₀ (j + 2))
    (hxρ : |x - offset ℓ ν p₀ (j + 1)| < ρ) (ht : |t| ≤ 1) :
    unroll R ℓ ν p₀ (x, t) = R (ν^[j] p₀) (x - offset ℓ ν p₀ j, t) ∧
      unroll R ℓ ν p₀ (x, t) = R (ν^[j + 1] p₀) (x - offset ℓ ν p₀ (j + 1), t) := by
  have hj : R (ν^[j + 1] p₀) (x - offset ℓ ν p₀ (j + 1), t) =
      R (ν^[j] p₀) (x - offset ℓ ν p₀ j, t) := by
    rw [iterate_succ_apply', hjoin _ _ _ hxρ ht, offset_succ]
    congr 2
    ring
  rcases lt_or_ge x (offset ℓ ν p₀ (j + 1)) with h | h
  · have h1 := unroll_eq (R := R) ν hℓ p₀ hx1.le h t
    exact ⟨h1, h1.trans hj.symm⟩
  · have h1 := unroll_eq (R := R) ν hℓ p₀ h hx2 t
    exact ⟨h1.trans hj, h1⟩

/-- Near a point of the closed interval of the `k`-th piece, the unrolled chain is the `k`-th
piece. -/
theorem eventually_unroll_eq {ρ : ℝ} (hρ : 0 < ρ) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P) {k : ℕ}
    {x₀ : ℝ} (h1 : offset ℓ ν p₀ k ≤ x₀) (h2 : x₀ ≤ offset ℓ ν p₀ (k + 1)) (hx₀ : 0 < x₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ t, |t| ≤ 1 →
      unroll R ℓ ν p₀ (x, t) = R (ν^[k] p₀) (x - offset ℓ ν p₀ k, t) := by
  have hmono := offset_strictMono ν hℓ p₀
  rcases eq_or_lt_of_le h1 with h1e | h1l
  · -- the left end: the junction with the piece before
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, offset_zero] at h1e
        exact absurd h1e hx₀.ne
      · exact ⟨k - 1, (Nat.sub_add_cancel hpos).symm⟩
    have hj1 : offset ℓ ν p₀ j < x₀ := by rw [← h1e]; exact hmono (Nat.lt_succ_self j)
    have hj2 : x₀ < offset ℓ ν p₀ (j + 2) := by rw [← h1e]; exact hmono (Nat.lt_succ_self _)
    filter_upwards [Ioo_mem_nhds hj1 hj2,
      Ioo_mem_nhds (sub_lt_self x₀ hρ) (lt_add_of_pos_right x₀ hρ)] with x hx hx' t ht
    exact (unroll_junction ν hℓ hjoin p₀ j hx.1 hx.2
      (by rw [h1e]; exact abs_lt.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩) ht).2
  · rcases eq_or_lt_of_le h2 with h2e | h2l
    · -- the right end: the junction with the next piece
      have hj2 : x₀ < offset ℓ ν p₀ (k + 2) := by rw [h2e]; exact hmono (Nat.lt_succ_self _)
      filter_upwards [Ioo_mem_nhds h1l hj2,
        Ioo_mem_nhds (sub_lt_self x₀ hρ) (lt_add_of_pos_right x₀ hρ)] with x hx hx' t ht
      exact (unroll_junction ν hℓ hjoin p₀ k hx.1 hx.2
        (by rw [← h2e]; exact abs_lt.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩) ht).1
    · filter_upwards [Ioo_mem_nhds h1l h2l] with x hx t _
      exact unroll_eq ν hℓ p₀ hx.1.le hx.2 t

variable (R ℓ) in
/-- The band of the chain of pieces starting at `p₀`, on the closed strip: the unrolled chain,
run through once over a period. -/
def bandMap (p₀ : P) (q : ℝ × ℝ) : V :=
  unroll R ℓ ν p₀ (offset ℓ ν p₀ (minimalPeriod ν p₀) * (q.1 - ⌊q.1⌋), q.2)

/-- The band of a chain has period `1`. -/
theorem bandMap_add_one (p₀ : P) (s t : ℝ) :
    bandMap R ℓ ν p₀ (s + 1, t) = bandMap R ℓ ν p₀ (s, t) := by
  simp only [bandMap, Int.floor_add_one]
  congr 3
  push_cast
  ring

/-- For `m ≤ s` the band at `s` is the unrolled chain at the parameter `Λ (s - m)`. -/
theorem bandMap_eq_unroll {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p) (p₀ : P) {z : ℤ} {s : ℝ}
    (hz : (z : ℝ) ≤ s) (t : ℝ) :
    bandMap R ℓ ν p₀ (s, t) =
      unroll R ℓ ν p₀ (offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - z), t) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hK := isPeriodicPt_minimalPeriod ν p₀
  have hzs : z ≤ ⌊s⌋ := Int.le_floor.2 hz
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hzs)
  have hx : 0 ≤ offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - ⌊s⌋) :=
    mul_nonneg (offset_nonneg ν hℓ p₀ _) (sub_nonneg.2 (Int.floor_le s))
  rw [bandMap, ← unroll_add_nat_mul ν hm0 hm hK hx t j]
  congr 2
  have hj' : ((⌊s⌋ : ℤ) : ℝ) - z = j := by exact_mod_cast hj
  linear_combination -offset ℓ ν p₀ (minimalPeriod ν p₀) * hj'

/-- Every point is periodic for a permutation of a finite type. -/
theorem minimalPeriod_pos [Finite P] (p₀ : P) : 0 < minimalPeriod ν p₀ := by
  refine minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts (orderOf_pos ν) ?_)
  show ν^[orderOf ν] p₀ = p₀
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  rfl

/-- Near a point `s₀` whose parameter `Λ (s₀ - z)`, `z < s₀`, lies in the closed interval of the
`k`-th piece, the band is the `k`-th piece. -/
theorem eventually_bandMap_eq {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) {z : ℤ} {s₀ : ℝ} (hz : (z : ℝ) < s₀) {k : ℕ}
    (h1 : offset ℓ ν p₀ k ≤ offset ℓ ν p₀ (minimalPeriod ν p₀) * (s₀ - z))
    (h2 : offset ℓ ν p₀ (minimalPeriod ν p₀) * (s₀ - z) ≤ offset ℓ ν p₀ (k + 1)) :
    ∀ᶠ s in 𝓝 s₀, ∀ t, |t| ≤ 1 → bandMap R ℓ ν p₀ (s, t) =
      R (ν^[k] p₀) (offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - z) - offset ℓ ν p₀ k, t) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hΛ : 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    have := offset_strictMono ν hℓ p₀ hK
    rwa [offset_zero] at this
  have hx₀ : 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) * (s₀ - z) := mul_pos hΛ (sub_pos.2 hz)
  have hev := eventually_unroll_eq (R := R) ν hρ hℓ hjoin p₀ h1 h2 hx₀
  have hcont : ContinuousAt (fun s : ℝ => offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - z)) s₀ := by
    fun_prop
  filter_upwards [hcont.eventually hev, Ioi_mem_nhds hz] with s hs hzs t ht
  rw [bandMap_eq_unroll ν hm0 hm p₀ (le_of_lt hzs) t]
  exact hs t ht

/-- Every value of the band is a value of one of the pieces of the chain, at a parameter of its
half-open interval. -/
theorem bandMap_eq_piece {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) (s t : ℝ) :
    ∃ k < minimalPeriod ν p₀, ∃ y, 0 ≤ y ∧ y < ℓ (ν^[k] p₀) ∧
      offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - ⌊s⌋) = offset ℓ ν p₀ k + y ∧
      bandMap R ℓ ν p₀ (s, t) = R (ν^[k] p₀) (y, t) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hΛ : 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    have := offset_strictMono ν hℓ p₀ hK
    rwa [offset_zero] at this
  have hx0 : 0 ≤ offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - ⌊s⌋) :=
    mul_nonneg hΛ.le (sub_nonneg.2 (Int.floor_le s))
  have hx1 : offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - ⌊s⌋) <
      offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    have : s - ⌊s⌋ < 1 := by linarith [Int.lt_floor_add_one s]
    nlinarith
  obtain ⟨h1, h2⟩ := index_spec ν hm0 hm p₀ hx0
  refine ⟨index ℓ ν p₀ (offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - ⌊s⌋)), ?_,
    offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - ⌊s⌋) -
      offset ℓ ν p₀ (index ℓ ν p₀ (offset ℓ ν p₀ (minimalPeriod ν p₀) * (s - ⌊s⌋))),
    by linarith, ?_, by ring, rfl⟩
  · by_contra hcon
    have := (offset_strictMono ν hℓ p₀).monotone (not_lt.1 hcon)
    linarith
  · rw [offset_succ] at h2
    linarith

/-- Every value of a piece of the chain at a parameter of its half-open interval is a value of
the band. -/
theorem bandMap_of_piece {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p) (p₀ : P) {k : ℕ}
    (hk : k < minimalPeriod ν p₀) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < ℓ (ν^[k] p₀)) (t : ℝ) :
    bandMap R ℓ ν p₀ ((offset ℓ ν p₀ k + y) / offset ℓ ν p₀ (minimalPeriod ν p₀), t) =
      R (ν^[k] p₀) (y, t) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hmono := offset_strictMono ν hℓ p₀
  have hΛ : 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    have := hmono (lt_of_le_of_lt (Nat.zero_le k) hk)
    rwa [offset_zero] at this
  have h0 : 0 ≤ offset ℓ ν p₀ k := offset_nonneg ν hℓ p₀ k
  have h1 : offset ℓ ν p₀ k + y < offset ℓ ν p₀ (k + 1) := by
    rw [offset_succ]
    linarith
  have h2 : offset ℓ ν p₀ (k + 1) ≤ offset ℓ ν p₀ (minimalPeriod ν p₀) :=
    hmono.monotone (Nat.succ_le_of_lt hk)
  have hfl : ⌊(offset ℓ ν p₀ k + y) / offset ℓ ν p₀ (minimalPeriod ν p₀)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    exact ⟨div_nonneg (by linarith) hΛ.le, (div_lt_one hΛ).2 (by linarith)⟩
  have hx : offset ℓ ν p₀ (minimalPeriod ν p₀) *
      ((offset ℓ ν p₀ k + y) / offset ℓ ν p₀ (minimalPeriod ν p₀) - ((0 : ℤ) : ℝ)) =
      offset ℓ ν p₀ k + y := by
    push_cast
    field_simp
    ring
  rw [bandMap, hfl, hx, unroll_eq ν hℓ p₀ (by linarith) h1]
  congr 2
  ring

/-- Every value of a piece of the chain at a parameter of its closed interval is a value of the
band, on the closed strip. -/
theorem bandMap_of_piece_closed {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P) {k : ℕ}
    (hk : k < minimalPeriod ν p₀) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ ℓ (ν^[k] p₀)) {t : ℝ}
    (ht : |t| ≤ 1) :
    bandMap R ℓ ν p₀ ((offset ℓ ν p₀ k + y) / offset ℓ ν p₀ (minimalPeriod ν p₀), t) =
      R (ν^[k] p₀) (y, t) := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
    have hΛ : 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
      have := offset_strictMono ν hℓ p₀ (lt_of_le_of_lt (Nat.zero_le k) hk)
      rwa [offset_zero] at this
    have hj := hjoin (ν^[k] p₀) 0 t (by simpa using hρ) ht
    rw [add_zero, ← Function.iterate_succ_apply' ν k p₀] at hj
    rw [← hj, ← offset_succ]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hK | hK
    · have hK' : k + 1 = minimalPeriod ν p₀ := hK
      have hper : ν^[k + 1] p₀ = p₀ := by
        rw [hK']
        exact isPeriodicPt_minimalPeriod ν p₀
      have h0 := bandMap_of_piece (R := R) ν hm0 hm p₀ (lt_of_le_of_lt (Nat.zero_le k) hk)
        le_rfl (hℓ _) t
      rw [offset_zero, add_zero, zero_div, Function.iterate_zero, id] at h0
      change _ = R (ν^[k + 1] p₀) (0, t)
      rw [hper, hK', div_self hΛ.ne', ← h0, ← bandMap_add_one ν p₀ 0 t, zero_add]
    · have h0 := bandMap_of_piece (R := R) ν hm0 hm p₀ hK le_rfl (hℓ _) t
      rwa [add_zero] at h0
  · exact bandMap_of_piece ν hm0 hm p₀ hk hy0 hlt t

/-- The integral over a period of a density along the core of a band which is the band of a chain
of pieces on the closed strip is the sum of the integrals along the pieces, if the density is
multiplied by the speed under affine changes of the lengthwise parameter. -/
theorem integral_eq_sum {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p)
    [TopologicalSpace V] (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t))
    (p₀ : P) (hK : 0 < minimalPeriod ν p₀) {β : ℝ × ℝ → V}
    (hβ : ∀ s t, |t| ≤ 1 → β (s, t) = bandMap R ℓ ν p₀ (s, t)) (tw : (ℝ × ℝ → V) → ℝ → ℝ)
    (hc : ∀ k, Continuous (tw (R (ν^[k] p₀))))
    (htw : ∀ (k : ℕ) (a w s : ℝ), 0 < w →
      (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = R (ν^[k] p₀) (a + w * q.1, q.2)) →
      tw β s = w * tw (R (ν^[k] p₀)) (a + w * s)) :
    ∫ s in (0 : ℝ)..1, tw β s =
      ∑ k ∈ Finset.range (minimalPeriod ν p₀), ∫ x in (0 : ℝ)..ℓ (ν^[k] p₀),
        tw (R (ν^[k] p₀)) x := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hmono := offset_strictMono ν hℓ p₀
  have hper := isPeriodicPt_minimalPeriod ν p₀
  set K := minimalPeriod ν p₀ with hKdef
  set Λ := offset ℓ ν p₀ K with hΛdef
  have hΛ : 0 < Λ := by
    have := hmono hK
    rwa [offset_zero] at this
  have hle : ∀ k, offset ℓ ν p₀ k / Λ ≤ offset ℓ ν p₀ (k + 1) / Λ := fun k =>
    div_le_div_of_nonneg_right (hmono (Nat.lt_succ_self k)).le hΛ.le
  have hpt : ∀ k, EqOn (tw β) (fun s => Λ * tw (R (ν^[k] p₀)) (-offset ℓ ν p₀ k + Λ * s))
      (uIcc (offset ℓ ν p₀ k / Λ) (offset ℓ ν p₀ (k + 1) / Λ)) := by
    intro k s hs
    have hle := hle k
    rw [uIcc_of_le hle] at hs
    have hs1 : offset ℓ ν p₀ k ≤ Λ * s := by
      have := (div_le_iff₀ hΛ).1 hs.1
      linarith
    have hs2 : Λ * s ≤ offset ℓ ν p₀ (k + 1) := by
      have := (le_div_iff₀ hΛ).1 hs.2
      linarith
    have hs0 : 0 ≤ s := le_trans (div_nonneg (offset_nonneg ν hℓ p₀ k) hΛ.le) hs.1
    refine htw k (-offset ℓ ν p₀ k) Λ s hΛ ?_
    have hz : (((-1 : ℤ) : ℤ) : ℝ) < s := by
      push_cast
      linarith
    have h1 : offset ℓ ν p₀ (k + K) ≤ Λ * (s - ((-1 : ℤ) : ℝ)) := by
      rw [offset_add_of_isPeriodicPt ν hper]
      push_cast
      linarith
    have h2 : Λ * (s - ((-1 : ℤ) : ℝ)) ≤ offset ℓ ν p₀ (k + K + 1) := by
      rw [add_right_comm, offset_add_of_isPeriodicPt ν hper]
      push_cast
      linarith
    have hev := eventually_bandMap_eq (R := R) ν hρ hm0 hm hjoin p₀ hK hz h1 h2
    have hfst : Filter.Tendsto Prod.fst (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 s) := continuous_fst.tendsto _
    have hsnd : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| ≤ 1 := by
      have hU : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hU] with q hq
      exact abs_le.2 hq.2
    filter_upwards [hfst.eventually hev, hsnd] with q hq hq2
    rw [hβ q.1 q.2 hq2, hq q.2 hq2, iterate_add_apply, hper.eq,
      offset_add_of_isPeriodicPt ν hper]
    congr 2
    push_cast
    ring
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (f := tw β)
    (μ := MeasureTheory.volume) (a := fun k => offset ℓ ν p₀ k / Λ) (n := K)
    (fun k _ => (intervalIntegrable_congr ((hpt k).mono uIoc_subset_uIcc)).2
      (Continuous.intervalIntegrable (by have := hc k; fun_prop) _ _))
  have ha0 : offset ℓ ν p₀ 0 / Λ = 0 := by rw [offset_zero, zero_div]
  have haK : offset ℓ ν p₀ K / Λ = 1 := div_self hΛ.ne'
  rw [ha0, haK] at hsplit
  rw [← hsplit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_congr (hpt k), intervalIntegral.integral_const_mul,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul]
  have e1 : -offset ℓ ν p₀ k + Λ * (offset ℓ ν p₀ k / Λ) = 0 := by
    field_simp
    ring
  have e2 : -offset ℓ ν p₀ k + Λ * (offset ℓ ν p₀ (k + 1) / Λ) = ℓ (ν^[k] p₀) := by
    rw [offset_succ]
    field_simp
    ring
  rw [e1, e2]

/-- The local form of the band of a chain: near every parameter `s₀` the band is, on the closed
strip, one of the pieces of the chain, run through at the constant speed `Λ`, the length of a
period of the chain. -/
theorem exists_eventually_bandMap_eq {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) (s₀ : ℝ) :
    ∃ (k : ℕ) (a : ℝ), a + offset ℓ ν p₀ (minimalPeriod ν p₀) * s₀ ∈ Icc 0 (ℓ (ν^[k] p₀)) ∧
      ∀ᶠ s in 𝓝 s₀, ∀ t, |t| ≤ 1 → bandMap R ℓ ν p₀ (s, t) =
        R (ν^[k] p₀) (a + offset ℓ ν p₀ (minimalPeriod ν p₀) * s, t) := by
  have hℓ : ∀ p, 0 < ℓ p := fun p => hm0.trans_le (hm p)
  have hΛ : 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    have := offset_strictMono ν hℓ p₀ hK
    rwa [offset_zero] at this
  have hz : (((⌊s₀⌋ - 1 : ℤ) : ℤ) : ℝ) < s₀ := by
    push_cast
    linarith [Int.floor_le s₀]
  have hx₀ : 0 ≤ offset ℓ ν p₀ (minimalPeriod ν p₀) * (s₀ - ((⌊s₀⌋ - 1 : ℤ) : ℝ)) :=
    mul_nonneg hΛ.le (sub_nonneg.2 hz.le)
  obtain ⟨h1, h2⟩ := index_spec ν hm0 hm p₀ hx₀
  have hev := eventually_bandMap_eq (R := R) ν hρ hm0 hm hjoin p₀ hK hz h1 h2.le
  rw [offset_succ] at h2
  refine ⟨_, -(offset ℓ ν p₀ (minimalPeriod ν p₀) * ((⌊s₀⌋ - 1 : ℤ) : ℝ)) -
    offset ℓ ν p₀ (index ℓ ν p₀
      (offset ℓ ν p₀ (minimalPeriod ν p₀) * (s₀ - ((⌊s₀⌋ - 1 : ℤ) : ℝ)))),
    ⟨by linarith, by linarith⟩, ?_⟩
  filter_upwards [hev] with s hs t ht
  rw [hs t ht]
  congr 2
  ring

/-- Every value of a piece of the chain of `p₀` at a parameter of its closed interval is a value
of the band of the chain, on the closed strip. -/
theorem exists_bandMap_eq_iterate {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) (p₀ : P)
    (hK : 0 < minimalPeriod ν p₀) (k : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ ℓ (ν^[k] p₀)) {t : ℝ}
    (ht : |t| ≤ 1) : ∃ s, bandMap R ℓ ν p₀ (s, t) = R (ν^[k] p₀) (y, t) := by
  rw [← iterate_mod_minimalPeriod_eq] at hy ⊢
  exact ⟨_, bandMap_of_piece_closed ν hρ hm0 hm hjoin p₀ (Nat.mod_lt _ hK) hy0 hy ht⟩

/-- The cycles of a permutation of a finite type have a system of representatives: every point
is reached from a representative by iterating the permutation, and from one representative
only. -/
theorem exists_cycle_representatives [Finite P] :
    ∃ (n : ℕ) (rep : Fin n → P), (∀ p, ∃ j k, ν^[k] (rep j) = p) ∧
      ∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j' := by
  classical
  have := Fintype.ofFinite P
  let Q := Quotient (Equiv.Perm.SameCycle.setoid ν)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun j => (e.symm j).out, fun p => ?_, fun j j' k k' h => ?_⟩
  · have h1 : Equiv.Perm.SameCycle ν (Quotient.out (Quotient.mk _ p : Q)) p :=
      Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid ν) p
    obtain ⟨k, hk⟩ := h1.exists_nat_pow_eq
    refine ⟨e (Quotient.mk _ p), k, ?_⟩
    show ν^[k] (e.symm (e (Quotient.mk _ p))).out = p
    rw [Equiv.symm_apply_apply, Equiv.Perm.iterate_eq_pow]
    exact hk
  · rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow] at h
    have h1 : Equiv.Perm.SameCycle ν ((ν ^ k) (e.symm j).out) ((ν ^ k') (e.symm j').out) := by
      rw [h]
    rw [Equiv.Perm.sameCycle_pow_left, Equiv.Perm.sameCycle_pow_right] at h1
    have h2 : (Quotient.mk _ (e.symm j).out : Q) = Quotient.mk _ (e.symm j').out :=
      Quotient.sound h1
    have h3 : e.symm j = e.symm j' := by
      rw [← Quotient.out_eq (e.symm j), ← Quotient.out_eq (e.symm j')]
      exact h2
    exact e.symm.injective h3

/-- Maps which on the closed strip are the bands of the chains of representatives of all the
cycles sweep out the union of the closed rectangles of the pieces. -/
theorem bandSet_eq_iUnion_image [TopologicalSpace V] {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ p, m ≤ ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t)) {n : ℕ}
    {rep : Fin n → P} (hK : ∀ j, 0 < minimalPeriod ν (rep j))
    (hrep : ∀ p, ∃ j k, ν^[k] (rep j) = p) {b : Fin n → ℝ × ℝ → V}
    (hb : ∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t)) :
    bandSet b = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) := by
  ext x
  simp only [bandSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    obtain ⟨k, -, y, hy0, hy, -, h1⟩ := bandMap_eq_piece (R := R) ν hm0 hm (rep i) (hK i) s t
    exact ⟨_, y, t, ⟨⟨hy0, hy.le⟩, abs_le.1 ht⟩, by rw [hb i s t ht, h1]⟩
  · rintro ⟨p, y, t, ⟨⟨hy0, hy⟩, ht⟩, rfl⟩
    obtain ⟨i, k, rfl⟩ := hrep p
    obtain ⟨s, h⟩ := exists_bandMap_eq_iterate (R := R) ν hρ hm0 hm hjoin (rep i) (hK i) k hy0 hy
      (abs_le.2 ht)
    exact ⟨i, s, t, abs_le.2 ht, by rw [hb i s t (abs_le.2 ht), h]⟩

end PieceGluing

section Main

open PieceGluing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A strip run through at another constant speed has an injective derivative wherever the strip
has one. -/
theorem PieceGluing.injective_fderiv_comp_add_mul {S : ℝ × ℝ → V} {a w : ℝ} (hw : w ≠ 0) {q : ℝ × ℝ}
    (hS : DifferentiableAt ℝ S (a + w * q.1, q.2))
    (h : Injective (fderiv ℝ S (a + w * q.1, q.2))) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => S (a + w * p.1, p.2)) q) := by
  have hA : HasFDerivAt (fun p : ℝ × ℝ => ((a + w * p.1, p.2) : ℝ × ℝ))
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul w).const_add a).prodMk hasFDerivAt_snd
  have hc : HasFDerivAt (fun p : ℝ × ℝ => S (a + w * p.1, p.2))
      ((fderiv ℝ S (a + w * q.1, q.2)).comp
        ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    hS.hasFDerivAt.comp q hA
  rw [hc.fderiv]
  intro u v huv
  have h1 := h huv
  simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_fst, ContinuousLinearMap.coe_snd, LinearMap.prod_apply,
    LinearMap.coe_smul, LinearMap.coe_fst, LinearMap.coe_snd, Function.prod_apply, Pi.smul_apply,
    smul_eq_mul, Prod.mk.injEq] at h1
  exact Prod.ext (mul_left_cancel₀ hw h1.1) h1.2

/-- **Gluing pieces of bands: the bands of the chains.**  Finitely many smooth strips `R p`, of
lengths `ℓ p`, each continued by the strip `R (ν p)`, immersed, and jointly injective on the
half-open rectangles `[0, ℓ p) × [-1, 1]`, are swept out by a family of bands `b`, one for each
cycle of `ν`: with `rep` a system of representatives of the cycles, the band `b i` is on the
closed strip the band `PieceGluing.bandMap R ℓ ν (rep i)` of the chain of pieces starting at
`rep i`. -/
theorem exists_isBandFamily_of_pieces_bandMap {P : Type*} [Finite P] (R : P → ℝ × ℝ → V)
    (ℓ : P → ℝ)
    (ν : Equiv.Perm P) {ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ p, ContDiff ℝ ∞ (R p)) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t))
    (himm : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → Injective (fderiv ℝ (R p) (x, t)))
    (hinj : ∀ p q x y t t', 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → |t| ≤ 1 → |t'| ≤ 1 →
      R p (x, t) = R q (y, t') → p = q ∧ x = y ∧ t = t') :
    ∃ (n : ℕ) (rep : Fin n → P) (b : Fin n → ℝ × ℝ → V), IsBandFamily 𝓘(ℝ, V) b ∧
      (∀ i s t, |t| ≤ 1 → b i (s, t) = bandMap R ℓ ν (rep i) (s, t)) ∧
      (∀ p, ∃ j k, ν^[k] (rep j) = p) ∧
      (∀ j j' k k', ν^[k] (rep j) = ν^[k'] (rep j') → j = j') ∧
      bandSet b = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_forall_le_length hℓ
  obtain ⟨n, rep, hrep1, hrep2⟩ := exists_cycle_representatives ν
  have hKpos : ∀ p₀, 0 < minimalPeriod ν p₀ := fun p₀ => minimalPeriod_pos ν p₀
  have hΛpos : ∀ p₀, 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    intro p₀
    have := offset_strictMono ν hℓ p₀ (hKpos p₀)
    rwa [offset_zero] at this
  obtain ⟨b, hb, hbF⟩ := exists_isBandFamily_of_local (fun j => bandMap R ℓ ν (rep j))
    (fun j s t _ => bandMap_add_one ν (rep j) s t)
    (by
      intro j s₀
      obtain ⟨k, a, ha, hev⟩ :=
        exists_eventually_bandMap_eq (R := R) ν hρ hm0 hm hjoin (rep j) (hKpos _) s₀
      refine ⟨{s | ∀ t, |t| ≤ 1 → bandMap R ℓ ν (rep j) (s, t) =
          R (ν^[k] (rep j)) (a + offset ℓ ν (rep j) (minimalPeriod ν (rep j)) * s, t)}, hev,
        fun q => R (ν^[k] (rep j)) (a + offset ℓ ν (rep j) (minimalPeriod ν (rep j)) * q.1, q.2),
        (hR _).comp (by fun_prop), fun s hs t ht => hs t ht, fun t ht => ?_⟩
      exact injective_fderiv_comp_add_mul (hΛpos _).ne' ((hR _).differentiable (by simp) _)
        (himm _ _ _ ha.1 ha.2 ht))
    (by
      intro i j s t s' t' ht ht' h
      obtain ⟨k, hk, y, hy0, hy, hs, h1⟩ := bandMap_eq_piece (R := R) ν hm0 hm (rep i) (hKpos _) s t
      obtain ⟨k', hk', y', hy0', hy', hs', h1'⟩ :=
        bandMap_eq_piece (R := R) ν hm0 hm (rep j) (hKpos _) s' t'
      obtain ⟨hp, hyy, htt⟩ := hinj _ _ _ _ _ _ hy0 hy hy0' hy' ht ht' (h1.symm.trans (h.trans h1'))
      obtain rfl := hrep2 _ _ _ _ hp
      obtain rfl := (iterate_eq_iterate_iff_of_lt_minimalPeriod hk hk').1 hp
      refine ⟨rfl, htt, ⌊s'⌋ - ⌊s⌋, ?_⟩
      have h2 : offset ℓ ν (rep i) (minimalPeriod ν (rep i)) * (s - ⌊s⌋) =
          offset ℓ ν (rep i) (minimalPeriod ν (rep i)) * (s' - ⌊s'⌋) := by
        rw [hs, hs', hyy]
      have h3 := mul_left_cancel₀ (hΛpos _).ne' h2
      push_cast
      linarith)
  exact ⟨n, rep, b, hb, hbF, hrep1, hrep2,
    bandSet_eq_iUnion_image ν hρ hm0 hm hjoin (fun j => hKpos _) hrep1 hbF⟩

/-- **Gluing pieces of bands, with the pieces as windows.**  The family of bands of
`Skein.exists_isBandFamily_of_pieces`, with one more clause: every piece is a lengthwise piece of
one of the bands, on the closed strip, run through at constant speed. -/
theorem exists_isBandFamily_of_pieces_of_windows {P : Type*} [Fintype P] (R : P → ℝ × ℝ → V)
    (ℓ : P → ℝ)
    (ν : Equiv.Perm P) {ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ p, ContDiff ℝ ∞ (R p)) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t))
    (himm : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → Injective (fderiv ℝ (R p) (x, t)))
    (hinj : ∀ p q x y t t', 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → |t| ≤ 1 → |t'| ≤ 1 →
      R p (x, t) = R q (y, t') → p = q ∧ x = y ∧ t = t') :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → V), IsBandFamily 𝓘(ℝ, V) b ∧
      bandSet b = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ x, (∃ i s, b i (s, 0) = x) ↔ ∃ p, ∃ y ∈ Icc 0 (ℓ p), R p (y, 0) = x) ∧
      (∀ i s, ∃ (p : P) (a w : ℝ), 0 < w ∧ a + w * s ∈ Icc 0 (ℓ p) ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = R p (a + w * q.1, q.2)) ∧
      (∀ tw : (ℝ × ℝ → V) → ℝ → ℝ, (∀ p, Continuous (tw (R p))) →
        (∀ (β β' : ℝ × ℝ → V) (a w s : ℝ), ContDiff ℝ ∞ β → 0 < w →
          (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β' q = β (a + w * q.1, q.2)) →
          tw β' s = w * tw β (a + w * s)) →
        ∑ i, ∫ s in (0 : ℝ)..1, tw (b i) s = ∑ p, ∫ x in (0 : ℝ)..ℓ p, tw (R p) x) ∧
      ∀ p, ∃ (i : Fin n) (a w : ℝ), 0 < w ∧
        ∀ x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → b i (a + w * x, t) = R p (x, t) := by
  obtain ⟨m, hm0, hm⟩ := exists_pos_forall_le_length hℓ
  obtain ⟨n, rep, b, hb, hbF, hrep1, hrep2, hset⟩ :=
    exists_isBandFamily_of_pieces_bandMap R ℓ ν hρ hR hℓ hjoin himm hinj
  have hKpos : ∀ p₀, 0 < minimalPeriod ν p₀ := fun p₀ => minimalPeriod_pos ν p₀
  have hΛpos : ∀ p₀, 0 < offset ℓ ν p₀ (minimalPeriod ν p₀) := by
    intro p₀
    have := offset_strictMono ν hℓ p₀ (hKpos p₀)
    rwa [offset_zero] at this
  refine ⟨n, b, hb, hset, ?_, ?_, ?_, ?_⟩
  · -- the cores
    intro x
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    constructor
    · rintro ⟨i, s, rfl⟩
      obtain ⟨k, -, y, hy0, hy, -, h1⟩ := bandMap_eq_piece (R := R) ν hm0 hm (rep i) (hKpos _) s 0
      exact ⟨_, y, ⟨hy0, hy.le⟩, by rw [hbF i s 0 h0, h1]⟩
    · rintro ⟨p, y, ⟨hy0, hy⟩, rfl⟩
      obtain ⟨i, k, rfl⟩ := hrep1 p
      obtain ⟨s, h⟩ := exists_bandMap_eq_iterate (R := R) ν hρ hm0 hm hjoin (rep i) (hKpos _) k
        hy0 hy h0
      exact ⟨i, s, by rw [hbF i s 0 h0, h]⟩
  · -- the local form
    intro i s
    obtain ⟨k, a, ha, hev⟩ :=
      exists_eventually_bandMap_eq (R := R) ν hρ hm0 hm hjoin (rep i) (hKpos _) s
    refine ⟨_, a, _, hΛpos (rep i), ha, ?_⟩
    have hfst : Filter.Tendsto Prod.fst (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 s) := continuous_fst.tendsto _
    have hU : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hfst.eventually hev, hU] with q hq hq2
    rw [hbF i q.1 q.2 (abs_le.2 hq2.2), hq q.2 (abs_le.2 hq2.2)]
  · -- the integrals
    intro tw hc htw
    have h1 : ∀ i, ∫ s in (0 : ℝ)..1, tw (b i) s =
        ∑ k ∈ Finset.range (minimalPeriod ν (rep i)), ∫ x in (0 : ℝ)..ℓ (ν^[k] (rep i)),
          tw (R (ν^[k] (rep i))) x := fun i =>
      integral_eq_sum ν hρ hm0 hm hjoin (rep i) (hKpos _) (fun s t ht => hbF i s t ht) tw
        (fun k => hc _) (fun k a w s hw hev => htw _ _ a w s (hR _) hw hev)
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ν^[x.2] (rep x.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · rintro ⟨i, k⟩ hx ⟨i', k'⟩ hx' h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hx hx'
      obtain rfl := hrep2 _ _ _ _ h
      obtain rfl := (iterate_eq_iterate_iff_of_lt_minimalPeriod hx hx').1 h
      rfl
    · intro p _
      obtain ⟨j, k, rfl⟩ := hrep1 p
      exact ⟨⟨j, k % minimalPeriod ν (rep j)⟩,
        by simpa using Nat.mod_lt _ (hKpos (rep j)), iterate_mod_minimalPeriod_eq⟩
  · -- the pieces are windows of the bands
    intro p
    obtain ⟨j, k, rfl⟩ := hrep1 p
    have hk : k % minimalPeriod ν (rep j) < minimalPeriod ν (rep j) := Nat.mod_lt _ (hKpos _)
    refine ⟨j, offset ℓ ν (rep j) (k % minimalPeriod ν (rep j)) /
        offset ℓ ν (rep j) (minimalPeriod ν (rep j)),
      1 / offset ℓ ν (rep j) (minimalPeriod ν (rep j)), one_div_pos.2 (hΛpos _),
      fun x t hx0 hx ht => ?_⟩
    rw [← iterate_mod_minimalPeriod_eq] at hx ⊢
    rw [hbF j _ t ht, ← bandMap_of_piece_closed ν hρ hm0 hm hjoin (rep j) hk hx0 hx ht]
    congr 2
    ring

/-- **Gluing pieces of bands.**  Finitely many smooth strips `R p`, of lengths `ℓ p`, each
continued by the strip `R (ν p)` (`R (ν p) (x, t) = R p (ℓ p + x, t)` near `x = 0` on the closed
strip), immersed, and jointly injective on the half-open rectangles `[0, ℓ p) × [-1, 1]`, are
swept out by a family of bands, one for each cycle of `ν`, each band being run through at
constant speed along its pieces: near each point of its core a band is one of the pieces, up to
an affine change of the lengthwise parameter.  The last clause computes every integral along the
cores of a density which is multiplied by the speed under such changes. -/
theorem exists_isBandFamily_of_pieces {P : Type*} [Fintype P] (R : P → ℝ × ℝ → V) (ℓ : P → ℝ)
    (ν : Equiv.Perm P) {ρ : ℝ} (hρ : 0 < ρ) (hR : ∀ p, ContDiff ℝ ∞ (R p)) (hℓ : ∀ p, 0 < ℓ p)
    (hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t))
    (himm : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → Injective (fderiv ℝ (R p) (x, t)))
    (hinj : ∀ p q x y t t', 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → |t| ≤ 1 → |t'| ≤ 1 →
      R p (x, t) = R q (y, t') → p = q ∧ x = y ∧ t = t') :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → V), IsBandFamily 𝓘(ℝ, V) b ∧
      bandSet b = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ x, (∃ i s, b i (s, 0) = x) ↔ ∃ p, ∃ y ∈ Icc 0 (ℓ p), R p (y, 0) = x) ∧
      (∀ i s, ∃ (p : P) (a w : ℝ), 0 < w ∧ a + w * s ∈ Icc 0 (ℓ p) ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = R p (a + w * q.1, q.2)) ∧
      ∀ tw : (ℝ × ℝ → V) → ℝ → ℝ, (∀ p, Continuous (tw (R p))) →
        (∀ (β β' : ℝ × ℝ → V) (a w s : ℝ), ContDiff ℝ ∞ β → 0 < w →
          (∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β' q = β (a + w * q.1, q.2)) →
          tw β' s = w * tw β (a + w * s)) →
        ∑ i, ∫ s in (0 : ℝ)..1, tw (b i) s = ∑ p, ∫ x in (0 : ℝ)..ℓ p, tw (R p) x := by
  obtain ⟨n, b, hb, h1, h2, h3, h4, -⟩ :=
    exists_isBandFamily_of_pieces_of_windows R ℓ ν hρ hR hℓ hjoin himm hinj
  exact ⟨n, b, hb, h1, h2, h3, h4⟩

end Main

end Skein
