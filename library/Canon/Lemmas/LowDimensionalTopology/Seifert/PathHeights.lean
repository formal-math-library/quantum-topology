/-
Heights of constant slope from the order of a path of chords and its translates.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.WaveFloors

/-!
# Heights of constant slope along a path of chords

A periodic sequence of heights whose translates keep their order from side to side has heights
that rise by the slope over two sides with the same integral parts. A path of chords in two
systems of disjoint chords is such a sequence, and so is the sequence with the signs changed:
the height at the spots may be moved up or down.

## Main results

* `Manifold3.SeifertIsotopy.exists_heights_of_order`
* `Manifold3.SeifertIsotopy.IsStripPath.exists_linear_heights`
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Whole periods of a periodic sequence add up. -/
private theorem add_periods' {G : Type*} [AddCommGroup G] {F : ℤ → G} {T : ℤ} {v : G}
    (h : ∀ m, F (m + T) = F m + v) (z m : ℤ) : F (m + z * T) = F m + z • v := by
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih =>
    rw [show m + ((z : ℤ) + 1) * T = m + z * T + T by ring, h, ih, add_zsmul, one_zsmul, add_assoc]
  | pred z ih =>
    have e := h (m + (-(z : ℤ) - 1) * T)
    rw [show m + (-(z : ℤ) - 1) * T + T = m + -(z : ℤ) * T by ring, ih] at e
    rw [sub_zsmul, one_zsmul, ← add_assoc, e, add_neg_cancel_right]

/-- **Ordered translates give a slope.** If the translates of a periodic sequence keep their order
from side to side, some heights of constant slope have its integral parts. -/
theorem exists_heights_of_order {P Q : ℤ} (hP : 0 < P) {F : ℤ → ℝ}
    (hper : ∀ m, F (m + 2 * P) = F m + Q)
    (hne : ∀ m j n : ℤ, ¬P ∣ j → F (m + 2 * j) ≠ F m + n)
    (hord : ∀ m j n : ℤ, ¬P ∣ j → F m + n < F (m + 2 * j) →
      F (m + 1) + n < F (m + 1 + 2 * j)) :
    ∃ h : ℤ → ℝ, (∀ m, h (m + 2) = h m + Q / P) ∧ (∀ m, ∀ n : ℤ, h m ≠ n) ∧
      ∀ m, ⌊F m⌋ = ⌊h m⌋ := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, P = N := ⟨P.toNat, (Int.toNat_of_nonneg hP.le).symm⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast hP
  have hperiod : ∀ z m : ℤ, F (m + z * (2 * N)) = F m + (z * Q : ℤ) := fun z m => by
    simp [add_periods' hper z m]
  -- the whole part of the distance of two translates is the same on all sides
  set D : ℤ → ℤ → ℤ := fun j m => ⌊F (m + 2 * j) - F m⌋ with hD
  have hconst : ∀ j, ¬(N : ℤ) ∣ j → ∀ m m', D j m = D j m' := fun j hj => by
    have hmono : Monotone (D j) := monotone_int_of_le_succ fun m => Int.le_floor.2 (by
      have hlo : (D j m : ℝ) < F (m + 2 * j) - F m :=
        lt_of_le_of_ne (Int.floor_le _) fun e => hne m j _ hj (by rw [e, add_sub_cancel])
      linarith [hord m j _ hj (show F m + D j m < F (m + 2 * j) by linarith)])
    have hle : ∀ m m', D j m ≤ D j m' := fun m m' => by
      have hz : m ≤ m' + |m - m'| * (2 * N) := by
        nlinarith [le_abs_self (m - m'), abs_nonneg (m - m')]
      refine (hmono hz).trans_eq ?_
      simp only [D, show m' + |m - m'| * (2 * (N : ℤ)) + 2 * j =
        m' + 2 * j + |m - m'| * (2 * N) by ring, hperiod, add_sub_add_right_eq_sub]
    exact fun m m' => le_antisymm (hle m m') (hle m' m)
  -- so it is that of the slope
  have hbound : ∀ m j : ℤ, (j : ℝ) * Q / N < ⌊F (m + 2 * j)⌋ - ⌊F m⌋ + 1 := fun m j => by
    by_cases hj : (N : ℤ) ∣ j
    · obtain ⟨e, rfl⟩ := hj
      rw [show m + 2 * ((N : ℤ) * e) = m + e * (2 * N) by ring, hperiod, Int.floor_add_intCast]
      push_cast
      field_simp
      linarith
    have hterm : ∀ i : ℕ, F (m + 2 * j * (i + 1 : ℕ)) - F (m + 2 * j * i) < D j m + 1 := fun i => by
      rw [hconst j hj m (m + 2 * j * i),
        show m + 2 * j * ((i + 1 : ℕ) : ℤ) = m + 2 * j * i + 2 * j by push_cast; ring]
      exact Int.lt_floor_add_one _
    have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega : N ≠ 0))
      fun i _ => hterm i
    rw [Finset.sum_range_sub (fun i : ℕ => F (m + 2 * j * i)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, show m + 2 * j * (N : ℤ) = m + j * (2 * N) by ring, hperiod] at hsum
    simp only [Nat.cast_zero, mul_zero, add_zero, add_sub_cancel_left, Int.cast_mul] at hsum
    have h : D j m + ⌊F m⌋ ≤ ⌊F (m + 2 * j)⌋ := by
      simpa [D] using Int.le_floor_add (F (m + 2 * j) - F m) (F m)
    have h' : (D j m : ℝ) + ⌊F m⌋ ≤ ⌊F (m + 2 * j)⌋ := by exact_mod_cast h
    rw [div_lt_iff₀ hN]
    nlinarith
  -- a height on each of the two families of sides
  have hy : ∀ e : ℤ, ∃ y : ℝ, ∀ l : ℤ,
      y + l * Q / N ∈ Ioo (⌊F (2 * l + e)⌋ : ℝ) (⌊F (2 * l + e)⌋ + 1) := fun e => by
    set g : ℤ → ℝ := fun l => ⌊F (2 * l + e)⌋ - (l : ℝ) * Q / N with hg
    have hlt : ∀ l l', g l' < g l + 1 := fun l l' => by
      have := hbound (2 * l' + e) (l - l')
      rw [show 2 * l' + e + 2 * (l - l') = 2 * l + e by ring] at this
      simp only [g]
      push_cast at this
      rw [sub_mul, sub_div] at this
      linarith
    have hgper : ∀ l, g (l % N) = g l := fun l => by
      have h1 := Int.emod_add_mul_ediv l N
      conv_rhs => rw [← h1]
      simp only [g]
      rw [show 2 * (l % N + N * (l / N)) + e = 2 * (l % (N : ℤ)) + e + l / N * (2 * N) by ring,
        hperiod, Int.floor_add_intCast]
      push_cast
      field_simp
      ring
    have hne' : (Finset.range N).Nonempty := Finset.nonempty_range_iff.2 (by omega)
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image _ (fun l : ℕ => g l) hne'
    obtain ⟨l₁, -, hl₁⟩ := Finset.exists_min_image _ (fun l : ℕ => g l) hne'
    refine ⟨(g l₀ + (g l₁ + 1)) / 2, fun l => ?_⟩
    obtain ⟨r, hr⟩ : ∃ r : ℕ, l % (N : ℤ) = r :=
      ⟨(l % N).toNat, (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))).symm⟩
    have hrN : r ∈ Finset.range N := Finset.mem_range.2 (by
      have := Int.emod_lt_of_pos l hP
      omega)
    have h1 := hl₀ r hrN
    have h2 := hl₁ r hrN
    have h3 := hlt l₁ l₀
    have h4 := hgper l
    rw [hr] at h4
    simp only [h4] at h1 h2
    simp only [g] at h1 h2 h3 ⊢
    constructor <;> linarith
  obtain ⟨y₀, hy₀⟩ := hy 0
  obtain ⟨y₁, hy₁⟩ := hy 1
  set h : ℤ → ℝ := fun m => (if Even m then y₀ else y₁) + (m / 2 : ℤ) * Q / N with hh
  have hin : ∀ m, h m ∈ Ioo (⌊F m⌋ : ℝ) (⌊F m⌋ + 1) := fun m => by
    rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
    · simpa [h] using hy₀ l
    · simpa [h, show (2 * l + 1) / 2 = l by omega, Int.not_even_iff_odd.2 (odd_two_mul_add_one l)]
        using hy₁ l
  refine ⟨h, fun m => ?_, fun m n e => ?_,
    fun m => (Int.floor_eq_iff.2 ⟨(hin m).1.le, (hin m).2⟩).symm⟩
  · simp only [h, Int.even_add, even_two, iff_true, show (m + 2) / 2 = m / 2 + 1 by omega]
    push_cast
    ring
  · have := hin m
    rw [e] at this
    have h1 : ⌊F m⌋ < n := by exact_mod_cast this.1
    have h2 : n < ⌊F m⌋ + 1 := by exact_mod_cast this.2
    omega

/-- **Heights along a path of chords.** A path of chords from spot to spot that is simple modulo
the translates has heights of constant slope with its integral parts, at the spots either. -/
theorem IsStripPath.exists_linear_heights {S T : Set (ℝ × ℝ)} {N : ℕ} {y : ℕ → ℝ}
    (hy : IsStripPath S T N y) (hS : IsStripRel S) (hT : IsStripRel T) (hN : 0 < N) {P Q : ℤ}
    (hP : (N : ℤ) = P) (hrise : y (2 * N) = y 0 + Q)
    (hne : ∀ i i' : ℕ, 0 < i → i < 2 * N → 0 < i' → i' < 2 * N → i % 2 = i' % 2 → ∀ z : ℤ,
      y i' = y i + z → i = i')
    {k : ℤ} {n : ℤ → ℤ} (hper : ∀ m, n (m + 2 * P) = n m + Q)
    (hin : ∀ l : ℕ, 0 < l → l < 2 * N → n (k + l) = ⌊y l⌋) (below : Bool)
    (hlast : n (k + 2 * P) = ⌊y (2 * N)⌋ - cond below 1 0) :
    ∃ h : ℤ → ℝ, (∀ m, h (m + 2) = h m + Q / P) ∧ (∀ m, ∀ z : ℤ, h m ≠ z) ∧
      ∀ m, n m = ⌊h m⌋ := by
  subst hP
  set F : ℤ → ℝ := fun m => y ((m - k) % (2 * N)).toNat + ((m - k) / (2 * N) * Q : ℤ) with hF
  have hT' : (2 * N : ℤ) ≠ 0 := by omega
  have hFy : ∀ (z : ℤ) (l : ℕ), l ≤ 2 * N → F (k + z * (2 * N) + l) = y l + (z * Q : ℤ) :=
    fun z l hl => by
    rcases hl.eq_or_lt with rfl | hlt
    · simp only [F,
        show k + z * (2 * (N : ℤ)) + (2 * N : ℕ) - k = 2 * N * (z + 1) by push_cast; ring,
        Int.mul_emod_right, Int.mul_ediv_cancel_left _ hT', Int.toNat_zero, hrise]
      push_cast
      ring
    · simp only [F, show k + z * (2 * (N : ℤ)) + l - k = (l : ℤ) + 2 * N * z by ring,
        Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hT',
        Int.emod_eq_of_lt (show (0 : ℤ) ≤ l by omega) (show (l : ℤ) < 2 * N by omega),
        Int.ediv_eq_zero_of_lt (show (0 : ℤ) ≤ l by omega) (show (l : ℤ) < 2 * N by omega),
        Int.toNat_natCast, zero_add]
  have hdec : ∀ m, ∃ (z : ℤ) (l : ℕ), l < 2 * N ∧ m = k + z * (2 * N) + l := fun m =>
    ⟨(m - k) / (2 * N), ((m - k) % (2 * N)).toNat, by
      have := Int.emod_lt_of_pos (m - k) (show (0 : ℤ) < 2 * N by omega)
      omega, by
      have := Int.emod_nonneg (m - k) hT'
      linarith [Int.emod_add_mul_ediv (m - k) (2 * N), Int.toNat_of_nonneg this,
        mul_comm ((m - k) / (2 * (N : ℤ))) (2 * N)]⟩
  have hFper : ∀ m, F (m + 2 * N) = F m + Q := fun m => by
    obtain ⟨z, l, hl, rfl⟩ := hdec m
    rw [show k + z * (2 * (N : ℤ)) + l + 2 * N = k + (z + 1) * (2 * N) + l by ring,
      hFy _ _ hl.le, hFy _ _ hl.le]
    push_cast
    ring
  have hz0 : y 0 = ⌊y 0⌋ := le_antisymm (not_lt.1 hy.not_isGap_zero) (Int.floor_le _)
  have hzgap : ∀ l, 0 < l → l < 2 * N → ∀ x : ℤ, y l ≠ x := fun l h0 h1 x e => by
    have := hy.isGap l h0 h1
    simp [IsGap, e] at this
  have hFne : ∀ m j z : ℤ, ¬(N : ℤ) ∣ j → F (m + 2 * j) ≠ F m + z := fun m j z hj e => by
    obtain ⟨w, l, hl, rfl⟩ := hdec m
    obtain ⟨w', l', hl', hw'⟩ := hdec (k + w * (2 * N) + l + 2 * j)
    rw [hw', hFy _ _ hl'.le, hFy _ _ hl.le] at e
    have hne' : l ≠ l' := fun g => hj ⟨w' - w, by rw [g] at hw'; linarith⟩
    have hpar : l % 2 = l' % 2 := by
      have h1 : w * (2 * (N : ℤ)) = 2 * (w * N) := by ring
      have h2 : w' * (2 * (N : ℤ)) = 2 * (w' * N) := by ring
      omega
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · exact hzgap l' (by omega) hl' (⌊y 0⌋ + w * Q + z - w' * Q) (by push_cast at e ⊢; linarith)
    rcases Nat.eq_zero_or_pos l' with rfl | h0'
    · exact hzgap l h0 hl (⌊y 0⌋ + w' * Q - z - w * Q) (by push_cast at e ⊢; linarith)
    exact hne' (hne l l' h0 hl h0' hl' hpar (w * Q + z - w' * Q) (by push_cast at e ⊢; linarith))
  -- the chords
  have hchord : ∀ m, (F m, F (m + 1)) ∈ if Even (m - k) then S else T := fun m => by
    obtain ⟨z, l, hl, rfl⟩ := hdec m
    rw [show k + z * (2 * (N : ℤ)) + l + 1 = k + z * (2 * N) + (l + 1 : ℕ) by push_cast; ring,
      hFy _ _ hl.le, hFy _ _ hl, show k + z * (2 * (N : ℤ)) + l - k = 2 * (z * N) + l by ring]
    rcases Nat.even_or_odd' l with ⟨i, rfl | rfl⟩
    · rw [if_pos (by simp [parity_simps])]
      exact hS.add_mem _ (hy.even_mem i (by omega)) _
    · rw [if_neg (by simp [parity_simps])]
      exact hT.add_mem _ (hy.odd_mem i (by omega)) _
  have hord : ∀ m j z : ℤ, ¬(N : ℤ) ∣ j → F m + z < F (m + 2 * j) →
      F (m + 1) + z < F (m + 1 + 2 * j) := fun m j z hj hlt => by
    refine lt_of_le_of_ne ?_ fun e => hFne (m + 1) j z hj e.symm
    have h2 := hchord (m + 2 * j)
    rw [show m + 2 * j + 1 = m + 1 + 2 * j by ring,
      show m + 2 * j - k = m - k + 2 * j by ring] at h2
    simp only [Int.even_add, even_two_mul, iff_true] at h2
    have h1 := hchord m
    by_cases g : Even (m - k) <;> simp only [g, if_true, if_false] at h1 h2
    exacts [hS.snd_le _ (hS.add_mem _ h1 z) _ h2 hlt, hT.snd_le _ (hT.add_mem _ h1 z) _ h2 hlt]
  -- the integers agree over a period
  have hall : ∀ {f : ℤ → ℤ}, (∀ m, f (m + 2 * N) = f m + Q) →
      (∀ l : ℕ, 0 < l → l ≤ 2 * N → n (k + l) = f (k + l)) → ∀ m, n m = f m := fun {f} hf hg m => by
    obtain ⟨z, l, hl, e⟩ := hdec (m - 1)
    rw [show m = k + (l + 1 : ℕ) + z * (2 * N) by push_cast; linarith, add_periods' hper,
      add_periods' hf, hg _ (by omega) (by omega)]
  have hFl : ∀ l : ℕ, l ≤ 2 * N → F (k + l) = y l := fun l hl => by simpa using hFy 0 l hl
  cases below
  · obtain ⟨h, hh, hh', hfl⟩ := exists_heights_of_order (by omega) hFper hFne hord
    refine ⟨h, hh, hh', fun m => ?_⟩
    rw [← hfl]
    refine hall (f := fun m => ⌊F m⌋) (fun m => by simp [hFper]) (fun l h0 h1 => ?_) m
    rcases h1.eq_or_lt with rfl | h1'
    · rw [hFl _ le_rfl]
      simpa using hlast
    · rw [hFl _ h1, hin l h0 h1']
  · obtain ⟨h, hh, hh', hfl⟩ := exists_heights_of_order (P := N) (Q := -Q) (by omega)
      (F := fun m => -F m) (fun m => by push_cast; linarith [hFper m])
      (fun m j z hj e => hFne m j (-z) hj (by push_cast; linarith))
      (fun m j z hj hlt => by
        by_contra hle
        rcases (not_lt.1 hle).eq_or_lt with e | g
        · exact hFne (m + 1) j (-z) hj (by push_cast; linarith)
        have hlt' : F (m + 2 * j) + ((0 : ℤ) : ℝ) < F m + ((-z : ℤ) : ℝ) := by
          push_cast; linarith
        have := hord (m + 2 * j) (-j) z (by simpa using hj) (by
          rw [show m + 2 * j + 2 * -j = m by ring]; linarith)
        rw [show m + 2 * j + 1 + 2 * -j = m + 1 by ring,
          show m + 2 * j + 1 = m + 1 + 2 * j by ring] at this
        linarith)
    refine ⟨fun m => -h m, fun m => by simp [hh]; ring, fun m z e => hh' m (-z) (by
      push_cast; linarith), fun m => ?_⟩
    have hneg : ⌊-h m⌋ = -⌊h m⌋ - 1 := by
      have h1 := lt_of_le_of_ne (Int.floor_le (h m)) (Ne.symm (hh' m _))
      have h2 := Int.lt_floor_add_one (h m)
      exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hneg, ← hfl]
    refine hall (f := fun m => -⌊-F m⌋ - 1) (fun m => by
      show -⌊-F (m + 2 * N)⌋ - 1 = _
      rw [hFper, show -(F m + Q) = -F m + ((-Q : ℤ) : ℝ) by push_cast; ring,
        Int.floor_add_intCast]
      ring) (fun l h0 h1 => ?_) m
    rw [hFl _ h1]
    rcases h1.eq_or_lt with rfl | h1'
    · have hint : y (2 * N) = ⌊y (2 * N)⌋ :=
        le_antisymm (not_lt.1 hy.not_isGap_last) (Int.floor_le _)
      rw [show ⌊-y (2 * N)⌋ = -⌊y (2 * N)⌋ by
        rw [hint, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]]
      simpa using hlast
    · have g1 := hy.isGap l h0 h1'
      have g2 := Int.lt_floor_add_one (y l)
      rw [hin l h0 h1', show ⌊-y l⌋ = -⌊y l⌋ - 1 from
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by
          push_cast; unfold IsGap at g1; linarith⟩]
      ring

end Manifold3.SeifertIsotopy
