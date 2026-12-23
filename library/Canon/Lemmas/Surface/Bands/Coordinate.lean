/-
Coordinates on the circles of a permutation with lengths.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Contour
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Coordinates on circles of arcs

A permutation of a finite set and a length for each element give circles cut into arcs.  A base
on every cycle makes a coordinate of the start of every arc, in `[0, L)` for the length `L` of
its circle.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.cycleBase`, `Surface.cycleLength`, `Surface.coord`: bases, lengths and coordinates.
* `Surface.eq_or_corner_of_coord`: two pairs of an arc and a distance along it name one point only
  where an arc meets the next one.
-/

noncomputable section

open scoped Classical
open Function

namespace Surface

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ} {b d e : D} {m n : ℕ}

/-! ### Sums of arcs -/

/-- No arcs have no length. -/
@[simp] theorem arcSum_zero : arcSum π ℓ d 0 = 0 :=
  Finset.sum_range_zero _

/-- One more arc adds its length. -/
theorem arcSum_succ : arcSum π ℓ d (n + 1) = arcSum π ℓ d n + ℓ ((π ^ n) d) :=
  Finset.sum_range_succ _ _

/-- Lengths of arcs add. -/
theorem arcSum_add (m n : ℕ) :
    arcSum π ℓ d (m + n) = arcSum π ℓ d m + arcSum π ℓ ((π ^ m) d) n := by
  simp only [arcSum, Finset.sum_range_add]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]

/-- One arc has its length. -/
@[simp] theorem arcSum_one : arcSum π ℓ d 1 = ℓ d := by
  simp [arcSum]

/-- More arcs are at least as long. -/
theorem arcSum_mono (hℓ : ∀ d, 0 < ℓ d) (h : m ≤ n) : arcSum π ℓ d m ≤ arcSum π ℓ d n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun _ _ _ => (hℓ _).le

/-- Lengths of arcs are not negative. -/
theorem arcSum_nonneg (hℓ : ∀ d, 0 < ℓ d) (n : ℕ) : 0 ≤ arcSum π ℓ d n :=
  Finset.sum_nonneg fun _ _ => (hℓ _).le

/-! ### Cycles -/

variable (π ℓ) in
/-- The base of the cycle of an element. -/
def cycleBase (d : D) : D :=
  (Quotient.mk (Equiv.Perm.SameCycle.setoid π) d).out

variable (π ℓ) in
/-- The length of the circle of an element. -/
def cycleLength (d : D) : ℝ :=
  arcSum π ℓ d (minimalPeriod π d)

/-- The base is on the cycle. -/
theorem sameCycle_cycleBase (d : D) : π.SameCycle (cycleBase π d) d :=
  Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) d

/-- One cycle has one base. -/
theorem cycleBase_eq (h : π.SameCycle d e) : cycleBase π d = cycleBase π e :=
  congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid π) h)

/-- A base is its own base. -/
@[simp] theorem cycleBase_cycleBase (d : D) : cycleBase π (cycleBase π d) = cycleBase π d :=
  cycleBase_eq (sameCycle_cycleBase d)

/-- Moving along the cycle keeps the base. -/
@[simp] theorem cycleBase_pow (d : D) (n : ℕ) : cycleBase π ((π ^ n) d) = cycleBase π d :=
  cycleBase_eq (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl π d))

/-- The next element has the same base. -/
@[simp] theorem cycleBase_apply (d : D) : cycleBase π (π d) = cycleBase π d := by
  simpa using cycleBase_pow d 1

variable [Finite D]

/-- Every element returns. -/
theorem minimalPeriod_pos (d : D) : 0 < minimalPeriod π d :=
  minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts d)

omit [Finite D] in
/-- After the period an element returns. -/
theorem pow_minimalPeriod (d : D) : (π ^ minimalPeriod π d) d = d := by
  rw [Equiv.Perm.coe_pow]
  exact iterate_minimalPeriod

/-- A circle has a positive length. -/
theorem cycleLength_pos (hℓ : ∀ d, 0 < ℓ d) (d : D) : 0 < cycleLength π ℓ d := by
  have h := arcSum_mono (π := π) (d := d) hℓ (minimalPeriod_pos (π := π) d)
  rw [arcSum_one] at h
  exact (hℓ d).trans_le h

omit [Finite D] in
/-- A whole turn adds the length of the circle. -/
theorem arcSum_add_period (d : D) (n : ℕ) :
    arcSum π ℓ d (n + minimalPeriod π d) = arcSum π ℓ d n + cycleLength π ℓ d := by
  rw [Nat.add_comm n, arcSum_add, pow_minimalPeriod, cycleLength, add_comm]

/-- The next element has a circle of the same length. -/
theorem cycleLength_apply (d : D) : cycleLength π ℓ (π d) = cycleLength π ℓ d := by
  have hp : minimalPeriod π (π d) = minimalPeriod π d :=
    minimalPeriod_apply (π.injective.mem_periodicPts d)
  have h₁ := arcSum_add (π := π) (ℓ := ℓ) (d := d) 1 (minimalPeriod π d)
  rw [pow_one, arcSum_one, Nat.add_comm, arcSum_add, pow_minimalPeriod, arcSum_one] at h₁
  rw [cycleLength, cycleLength, hp]
  linarith

/-- One cycle has one length. -/
theorem cycleLength_eq (h : π.SameCycle d e) : cycleLength π ℓ d = cycleLength π ℓ e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cycleLength_apply]
    exact ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl π d))

/-- Arcs with one end differ by whole turns. -/
theorem exists_arcSum_eq (h : (π ^ m) d = (π ^ n) d) :
    ∃ z : ℤ, arcSum π ℓ d m = arcSum π ℓ d n + z • cycleLength π ℓ d := by
  have key : ∀ q r : ℕ, arcSum π ℓ d (r + minimalPeriod π d * q) =
      arcSum π ℓ d r + (q : ℤ) • cycleLength π ℓ d := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, arcSum_add_period, ih, Nat.cast_succ, add_smul, one_smul,
        add_assoc]
  have hmod : m % minimalPeriod π d = n % minimalPeriod π d := by
    refine iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ (minimalPeriod_pos d))
      (Nat.mod_lt _ (minimalPeriod_pos d)) |>.1 ?_
    rw [iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow,
      ← Equiv.Perm.coe_pow, h]
  have hm := key (m / minimalPeriod π d) (m % minimalPeriod π d)
  have hn := key (n / minimalPeriod π d) (n % minimalPeriod π d)
  rw [Nat.mod_add_div] at hm hn
  refine ⟨(m / minimalPeriod π d : ℕ) - (n / minimalPeriod π d : ℕ), ?_⟩
  rw [hm, hn, hmod, sub_smul]
  abel

/-! ### Coordinates -/

/-- The base reaches every element of its cycle. -/
theorem exists_pow_cycleBase (d : D) : ∃ n : ℕ, (π ^ n) (cycleBase π d) = d :=
  (sameCycle_cycleBase d).exists_nat_pow_eq

variable (π) in
/-- The number of steps from the base. -/
def cycleStep (d : D) : ℕ :=
  Nat.find (exists_pow_cycleBase (π := π) d)

variable (π ℓ) in
/-- The coordinate of the start of an arc. -/
def coord (d : D) : ℝ :=
  arcSum π ℓ (cycleBase π d) (cycleStep π d)

/-- The steps lead to the element. -/
theorem pow_cycleStep (d : D) : (π ^ cycleStep π d) (cycleBase π d) = d :=
  Nat.find_spec (exists_pow_cycleBase (π := π) d)

/-- There are fewer steps than a turn. -/
theorem cycleStep_lt (d : D) : cycleStep π d < minimalPeriod π (cycleBase π d) := by
  by_contra h
  refine Nat.find_min (exists_pow_cycleBase (π := π) d)
    (show cycleStep π d - minimalPeriod π (cycleBase π d) < cycleStep π d by
      have := minimalPeriod_pos (π := π) (cycleBase π d); omega) ?_
  conv_rhs => rw [← pow_cycleStep (π := π) d, ← Nat.sub_add_cancel (not_lt.1 h), pow_add,
    Equiv.Perm.mul_apply, pow_minimalPeriod]

/-- The steps to an element less than one turn away. -/
theorem cycleStep_pow (hb : cycleBase π b = b) (hn : n < minimalPeriod π b) :
    cycleStep π ((π ^ n) b) = n := by
  have e : cycleBase π ((π ^ n) b) = b := by rw [cycleBase_pow, hb]
  have h₁ := pow_cycleStep (π := π) ((π ^ n) b)
  have h₂ := cycleStep_lt (π := π) ((π ^ n) b)
  rw [e] at h₁ h₂
  simp only [Equiv.Perm.coe_pow] at h₁
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod h₂ hn).1 h₁

/-- Coordinates are not negative. -/
theorem coord_nonneg (hℓ : ∀ d, 0 < ℓ d) (d : D) : 0 ≤ coord π ℓ d :=
  arcSum_nonneg hℓ _

/-- An arc ends within the turn. -/
theorem coord_add_le (hℓ : ∀ d, 0 < ℓ d) (d : D) :
    coord π ℓ d + ℓ d ≤ cycleLength π ℓ (cycleBase π d) := by
  have h := arcSum_mono (π := π) (d := cycleBase π d) hℓ
    (Nat.succ_le_of_lt (cycleStep_lt (π := π) d))
  rwa [arcSum_succ, pow_cycleStep] at h

/-- Coordinates along a cycle add the lengths of the arcs, up to turns. -/
theorem exists_coord_pow (d : D) (n : ℕ) :
    ∃ z : ℤ, coord π ℓ ((π ^ n) d) =
      coord π ℓ d + arcSum π ℓ d n + z • cycleLength π ℓ (cycleBase π d) := by
  have h : (π ^ cycleStep π ((π ^ n) d)) (cycleBase π d) =
      (π ^ (cycleStep π d + n)) (cycleBase π d) := by
    rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, pow_cycleStep]
    have := pow_cycleStep (π := π) ((π ^ n) d)
    rwa [cycleBase_pow] at this
  obtain ⟨z, hz⟩ := exists_arcSum_eq (ℓ := ℓ) h
  refine ⟨z, ?_⟩
  rw [coord, cycleBase_pow, hz, arcSum_add, pow_cycleStep]
  rfl

/-- The coordinate of the next arc, up to turns. -/
theorem exists_coord_apply (d : D) :
    ∃ z : ℤ, coord π ℓ (π d) = coord π ℓ d + ℓ d + z • cycleLength π ℓ (cycleBase π d) := by
  simpa using exists_coord_pow (ℓ := ℓ) d 1

/-- Every coordinate less than the length is in an arc. -/
theorem exists_arc (hℓ : ∀ d, 0 < ℓ d) (hb : cycleBase π b = b) {t : ℝ} (h₀ : 0 ≤ t)
    (h₁ : t < cycleLength π ℓ b) :
    ∃ d, cycleBase π d = b ∧ coord π ℓ d ≤ t ∧ t < coord π ℓ d + ℓ d := by
  have hex : ∃ k, t < arcSum π ℓ b (k + 1) :=
    ⟨minimalPeriod π b, h₁.trans_le (arcSum_mono hℓ (Nat.le_succ _))⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  have hlt : t < arcSum π ℓ b (k + 1) := hk ▸ Nat.find_spec hex
  have hle : arcSum π ℓ b k ≤ t := by
    cases k with
    | zero => simpa using h₀
    | succ j => exact not_lt.1 (Nat.find_min hex (by omega))
  have hkp : k < minimalPeriod π b := by
    by_contra h
    exact (h₁.trans_le ((arcSum_mono hℓ (not_lt.1 h)).trans hle)).false
  refine ⟨(π ^ k) b, by rw [cycleBase_pow, hb], ?_⟩
  rw [coord, cycleBase_pow, hb, cycleStep_pow hb hkp, ← arcSum_succ]
  exact ⟨hle, hlt⟩

/-- Two pairs of an arc and a distance along it name one point only if they are equal or the end
of an arc and the start of the next one. -/
theorem eq_or_corner_of_coord (hℓ : ∀ d, 0 < ℓ d) (hb : cycleBase π d = cycleBase π e)
    {s t : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ ℓ d) (ht₀ : 0 ≤ t) (ht₁ : t ≤ ℓ e) {z : ℤ}
    (h : coord π ℓ d + s = coord π ℓ e + t + z • cycleLength π ℓ (cycleBase π d)) :
    (d = e ∧ s = t) ∨ (e = π d ∧ s = ℓ d ∧ t = 0) ∨ (d = π e ∧ t = ℓ e ∧ s = 0) := by
  suffices key : ∀ d e s t, cycleBase π d = cycleBase π e → 0 ≤ s → s ≤ ℓ d → 0 ≤ t → t ≤ ℓ e →
      ∀ z : ℕ, coord π ℓ d + s = coord π ℓ e + t + (z : ℤ) • cycleLength π ℓ (cycleBase π d) →
        (d = e ∧ s = t) ∨ (e = π d ∧ s = ℓ d ∧ t = 0) ∨ (d = π e ∧ t = ℓ e ∧ s = 0) by
    obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
    · exact key d e s t hb hs₀ hs₁ ht₀ ht₁ n h
    · rcases key e d t s hb.symm ht₀ ht₁ hs₀ hs₁ n (by rw [← hb, h]; simp) with
        ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      exacts [Or.inl ⟨a.symm, b.symm⟩, Or.inr (Or.inr ⟨a, b, c⟩), Or.inr (Or.inl ⟨a, b, c⟩)]
  clear! z s t d e
  intro d e s t hb hs₀ hs₁ ht₀ ht₁ z h
  have hd := coord_add_le (π := π) hℓ d
  have he := coord_add_le (π := π) hℓ e
  have hd₀ := coord_nonneg (π := π) hℓ d
  have he₀ := coord_nonneg (π := π) hℓ e
  have hL := cycleLength_pos (π := π) hℓ (cycleBase π d)
  rw [← hb] at he
  rw [natCast_zsmul, nsmul_eq_mul] at h
  have hpd := pow_cycleStep (π := π) d
  have hpe := pow_cycleStep (π := π) e
  rw [← hb] at hpe
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · rw [Nat.cast_zero, zero_mul, add_zero] at h
    rcases lt_trichotomy (cycleStep π d) (cycleStep π e) with hlt | heq | hlt
    · have h' := arcSum_mono (π := π) (ℓ := ℓ) (d := cycleBase π d) hℓ
        (show cycleStep π d + 1 ≤ cycleStep π e from hlt)
      rw [arcSum_succ, hpd] at h'
      change coord π ℓ d + ℓ d ≤ arcSum π ℓ (cycleBase π d) (cycleStep π e) at h'
      rw [coord, coord, ← hb] at *
      have : cycleStep π e = cycleStep π d + 1 := by
        by_contra hne
        have h'' := arcSum_mono (π := π) (ℓ := ℓ) (d := cycleBase π d) hℓ
          (show cycleStep π d + 2 ≤ cycleStep π e by omega)
        rw [arcSum_succ, arcSum_succ, hpd] at h''
        linarith [hℓ ((π ^ (cycleStep π d + 1)) (cycleBase π d))]
      exact Or.inr (Or.inl ⟨by rw [← hpe, this, pow_succ', Equiv.Perm.mul_apply, hpd],
        by linarith, by linarith⟩)
    · obtain rfl : d = e := by rw [← hpd, heq, hpe]
      exact Or.inl ⟨rfl, by linarith⟩
    · have h' := arcSum_mono (π := π) (ℓ := ℓ) (d := cycleBase π d) hℓ
        (show cycleStep π e + 1 ≤ cycleStep π d from hlt)
      rw [arcSum_succ, hpe] at h'
      rw [coord, coord, ← hb] at *
      have : cycleStep π d = cycleStep π e + 1 := by
        by_contra hne
        have h'' := arcSum_mono (π := π) (ℓ := ℓ) (d := cycleBase π d) hℓ
          (show cycleStep π e + 2 ≤ cycleStep π d by omega)
        rw [arcSum_succ, arcSum_succ, hpe] at h''
        linarith [hℓ ((π ^ (cycleStep π e + 1)) (cycleBase π d))]
      exact Or.inr (Or.inr ⟨by rw [← hpd, this, pow_succ', Equiv.Perm.mul_apply, hpe],
        by linarith, by linarith⟩)
  · have hz' : (1 : ℝ) ≤ z := Nat.one_le_cast.2 hz
    have hzL := mul_le_mul_of_nonneg_right hz' hL.le
    have hlast : cycleStep π d + 1 = minimalPeriod π (cycleBase π d) := by
      by_contra hne
      have h' := arcSum_mono (π := π) (ℓ := ℓ) (d := cycleBase π d) hℓ
        (show cycleStep π d + 2 ≤ minimalPeriod π (cycleBase π d) by
          have := cycleStep_lt (π := π) d; omega)
      rw [arcSum_succ, arcSum_succ, hpd] at h'
      change coord π ℓ d + ℓ d + _ ≤ cycleLength π ℓ (cycleBase π d) at h'
      linarith [hℓ ((π ^ (cycleStep π d + 1)) (cycleBase π d))]
    have hfirst : cycleStep π e = 0 := by
      by_contra hne
      have h' := arcSum_mono (π := π) (ℓ := ℓ) (d := cycleBase π e) hℓ
        (Nat.one_le_iff_ne_zero.2 hne)
      rw [arcSum_one] at h'
      change ℓ (cycleBase π e) ≤ coord π ℓ e at h'
      linarith [hℓ (cycleBase π e)]
    rw [hfirst, pow_zero, Equiv.Perm.one_apply] at hpe
    exact Or.inr (Or.inl ⟨by rw [← hpd, ← Equiv.Perm.mul_apply, ← pow_succ', hlast,
      pow_minimalPeriod, hpe], by linarith, by linarith⟩)

end Surface

end
