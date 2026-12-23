/-
The integral parts of the heights of a straight wave, continued by the period.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveEnds

/-!
# The floors of a straight wave

The integral parts of the heights of a wave on the lines, both ends moved one down or neither,
continue periodically, and a rule for the steps of one wave is then one for all the strips.

## Main definitions

* `Manifold3.SeifertIsotopy.IsWaveFloors`
* `Manifold3.SeifertIsotopy.waveStep`

## Main results

* `Manifold3.SeifertIsotopy.exists_isWaveFloors`

This file contains lemmas and auxiliary definitions only.
-/

open Function

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The periodic numbers `n` are the floors of the heights of a wave, with the choice beside its
spots. -/
structure IsWaveFloors (c : ℝ → ℂ) (b : ℝ) (k P α₀ : ℤ) (s : ℤ → ℝ) (below : Bool) (n : ℤ → ℤ) :
    Prop where
  period : ∀ m, n (m + 2 * P) = n m + α₀
  inside : ∀ l, 0 < l → l < 2 * P → n (k + l) = ⌊(c (s l)).im⌋
  last : n (k + 2 * P) = ⌊(c b).im⌋ - cond below 1 0

/-- The rise of a path across the strip `i`, its ends moved down if `below`. -/
def waveStep (y : ℕ → ℝ) (N : ℕ) (below : Bool) (i : ℕ) : ℤ :=
  (⌊y (i + 1)⌋ - if i + 1 = 2 * N then cond below 1 0 else 0) -
    (⌊y i⌋ - if i = 0 then cond below 1 0 else 0)

/-- Inside, the step is the rise. -/
theorem waveStep_eq {y : ℕ → ℝ} {N : ℕ} {below : Bool} {i : ℕ} (h0 : 0 < i)
    (h1 : i + 1 < 2 * N) : waveStep y N below i = ⌊y (i + 1)⌋ - ⌊y i⌋ := by
  simp [waveStep, h0.ne', h1.ne]

/-- **The floors of a wave**, with the differences across the strips from its steps. -/
theorem exists_isWaveFloors {c : ℝ → ℂ} {a b : ℝ} {k P α₀ : ℤ} {s : ℤ → ℝ}
    (hrise : (c b).im = (c a).im + α₀) {N : ℕ} (hN : (N : ℤ) = P) (hpos : 0 < N) (below : Bool) :
    ∃ n : ℤ → ℤ, IsWaveFloors c b k P α₀ s below n ∧
      ∀ m, ∃ i < 2 * N, stripPart m = stripPart (k + i) ∧
        n (m + 1) - n m = waveStep (waveHeights c a b P s) N below i ∧
        n (m + 3) - n m = waveStep (waveHeights c a b P s) N below i +
          waveStep (waveHeights c a b P s) N below ((i + 1) % (2 * N)) +
          waveStep (waveHeights c a b P s) N below ((i + 2) % (2 * N)) := by
  subst hN
  set y := waveHeights c a b N s with hy
  set g : ℕ → ℤ := fun i => ⌊y i⌋ - if i = 0 ∨ i = 2 * N then cond below 1 0 else 0 with hg
  have hg0 : g (2 * N) = g 0 + α₀ := by
    simp [hg, hy, waveHeights, hpos.ne', hrise]
    ring
  set n : ℤ → ℤ := fun m => g ((m - k) % (2 * N)).toNat + α₀ * ((m - k) / (2 * N)) with hn
  have hT : (2 * N : ℤ) ≠ 0 := by omega
  have hin : ∀ (z : ℤ) (i : ℕ), i ≤ 2 * N → n (k + 2 * N * z + i) = g i + α₀ * z := by
    intro z i hi
    rcases hi.eq_or_lt with rfl | hlt
    · rw [hn, hg0]
      simp only [show k + 2 * (N : ℤ) * z + (2 * N : ℕ) - k = 2 * N * (z + 1) by push_cast; ring,
        Int.mul_emod_right, Int.mul_ediv_cancel_left _ hT, Int.toNat_zero]
      ring
    · rw [hn]
      simp only [show k + 2 * (N : ℤ) * z + i - k = (i : ℤ) + 2 * N * z by ring,
        Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hT,
        Int.emod_eq_of_lt (show (0 : ℤ) ≤ i by omega) (show (i : ℤ) < 2 * N by omega),
        Int.ediv_eq_zero_of_lt (show (0 : ℤ) ≤ i by omega) (show (i : ℤ) < 2 * N by omega),
        Int.toNat_natCast, zero_add]
  have hdec : ∀ m, ∃ (z : ℤ) (i : ℕ), i < 2 * N ∧ m = k + 2 * N * z + i := fun m =>
    ⟨(m - k) / (2 * N), ((m - k) % (2 * N)).toNat, by
      have := Int.emod_lt_of_pos (m - k) (show (0 : ℤ) < 2 * N by omega)
      omega, by
      have := Int.emod_nonneg (m - k) hT
      have := Int.emod_add_mul_ediv (m - k) (2 * N)
      omega⟩
  have hstep : ∀ (z : ℤ) (i : ℕ), i < 2 * N →
      n (k + 2 * N * z + i + 1) - n (k + 2 * N * z + i) = waveStep y N below i := by
    intro z i hi
    rw [show k + 2 * (N : ℤ) * z + i + 1 = k + 2 * N * z + (i + 1 : ℕ) by push_cast; ring,
      hin z i hi.le, hin z (i + 1) hi]
    simp only [hg, waveStep, hi.ne, or_false, Nat.succ_ne_zero, false_or]
    ring
  refine ⟨n, ⟨fun m => ?_, fun l h0 h1 => ?_, ?_⟩, fun m => ?_⟩
  · obtain ⟨z, i, hi, rfl⟩ := hdec m
    rw [show k + 2 * (N : ℤ) * z + i + 2 * N = k + 2 * N * (z + 1) + i by ring, hin _ i hi.le,
      hin _ i hi.le]
    ring
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, l = i := ⟨l.toNat, by omega⟩
    have := hin 0 i (by omega)
    simp only [mul_zero, add_zero] at this
    rw [this, hg, hy]
    simp [waveHeights, show i ≠ 0 by omega, show i ≠ 2 * N by omega,
      show (i : ℤ) ≠ 2 * N by omega]
  · have := hin 0 (2 * N) le_rfl
    simp only [mul_zero, add_zero] at this
    push_cast at this
    rw [this, hg, hy]
    simp [waveHeights, hpos.ne']
  · obtain ⟨z, i, hi, rfl⟩ := hdec m
    refine ⟨i, hi, ?_, hstep z i hi, ?_⟩
    · simp [stripPart, parity_simps]
    -- the next two strips, in this period or the next
    have hnext : ∀ d : ℕ, d ≤ 2 →
        n (k + 2 * N * z + i + d + 1) - n (k + 2 * N * z + i + d) =
          waveStep y N below ((i + d) % (2 * N)) := fun d hd => by
      obtain ⟨e, he, hlt⟩ : ∃ e : ℕ, i + d = 2 * N * e + (i + d) % (2 * N) ∧
          (i + d) % (2 * N) < 2 * N :=
        ⟨(i + d) / (2 * N), (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by omega)⟩
      have e' : ((i : ℤ) + d) = 2 * N * e + ((i + d) % (2 * N) : ℕ) := by exact_mod_cast he
      rw [show k + 2 * (N : ℤ) * z + i + d = k + 2 * N * (z + e) + ((i + d) % (2 * N) : ℕ) by
        linarith]
      exact hstep _ _ hlt
    have h0 := hnext 0 (by omega)
    have h1 := hnext 1 (by omega)
    have h2 := hnext 2 le_rfl
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, Nat.mod_eq_of_lt hi]
      at h0 h1 h2
    rw [show k + 2 * (N : ℤ) * z + i + 1 + 1 = k + 2 * N * z + i + 2 by ring] at h1
    rw [show k + 2 * (N : ℤ) * z + i + 2 + 1 = k + 2 * N * z + i + 3 by ring] at h2
    linarith

end Manifold3.SeifertIsotopy
