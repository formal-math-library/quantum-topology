/-
The structure of a returning arc of a lifted curve.
-/
import Canon.Lemmas.Skein.Punctured.ReturnSym
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The structure of a returning arc

A returning arc of a lifted simple closed curve transverse to the walls, to the right of a
vertical wall, lies in one unit square, is shorter than a period, has two different end points,
and the curve comes from the left of the wall before the arc and goes back to the left after it.
-/

open Set Filter Topology

noncomputable section

namespace Skein.Punctured

variable {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} {a b : ℝ} {m : ℤ}

/-- A function which vanishes at `a` with a non-zero derivative and is positive shortly after `a`
is negative shortly before `a`. -/
theorem exists_forall_Ico_neg_of_forall_Ioo_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : deriv f a ≠ 0) (h0 : f a = 0) (hpos : ∀ s ∈ Ioo a b, 0 < f s) :
    ∃ ε > 0, ∀ s ∈ Ico (a - ε) a, f s < 0 := by
  have hd' : 0 < deriv f a := by
    by_contra hneg
    have h1 := (eventually_nhdsWithin_sign_eq_of_deriv_neg (lt_of_le_of_ne (not_lt.mp hneg) hd)
      h0).filter_mono (nhdsWithin_le_nhds (s := Ioi a))
    obtain ⟨s, hs1, hs2⟩ := (h1.and (Ioo_mem_nhdsGT hab)).exists
    rw [sign_neg (sub_neg.mpr hs2.1), sign_eq_neg_one_iff] at hs1
    exact lt_asymm hs1 (hpos s hs2)
  obtain ⟨ε, hε, h⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_sign_eq_of_deriv_pos hd' h0)
  refine ⟨ε / 2, half_pos hε, fun s hs => ?_⟩
  have h1 : SignType.sign (f s) = SignType.sign (s - a) :=
    h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  rwa [sign_neg (sub_neg.mpr hs.2), sign_eq_neg_one_iff] at h1

/-- A function which vanishes at `b` with a non-zero derivative and is positive shortly before
`b` is negative shortly after `b`. -/
theorem exists_forall_Ioc_neg_of_forall_Ioo_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : deriv f b ≠ 0) (h0 : f b = 0) (hpos : ∀ s ∈ Ioo a b, 0 < f s) :
    ∃ ε > 0, ∀ s ∈ Ioc b (b + ε), f s < 0 := by
  have hd' : deriv f b < 0 := by
    by_contra hneg
    have h1 := (eventually_nhdsWithin_sign_eq_of_deriv_pos
      (lt_of_le_of_ne (not_lt.mp hneg) hd.symm) h0).filter_mono
      (nhdsWithin_le_nhds (s := Iio b))
    obtain ⟨s, hs1, hs2⟩ := (h1.and (Ioo_mem_nhdsLT hab)).exists
    rw [sign_neg (sub_neg.mpr hs2.2), sign_eq_neg_one_iff] at hs1
    exact lt_asymm hs1 (hpos s hs2)
  obtain ⟨ε, hε, h⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_sign_eq_of_deriv_neg hd' h0)
  refine ⟨ε / 2, half_pos hε, fun s hs => ?_⟩
  have h1 : SignType.sign (f s) = SignType.sign (b - s) :=
    h (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  rwa [sign_neg (sub_neg.mpr hs.1), sign_eq_neg_one_iff] at h1

/-- The ends of a returning arc are wall parameters. -/
theorem IsRightReturn.isWall_left (hr : IsRightReturn c a b m) : IsWall c a :=
  Or.inl ⟨m, hr.2.1⟩

/-- The ends of a returning arc are wall parameters. -/
theorem IsRightReturn.isWall_right (hr : IsRightReturn c a b m) : IsWall c b :=
  Or.inl ⟨m, hr.2.2.1⟩

/-- A returning arc does not lie to the left of its wall. -/
theorem IsRightReturn.le (hr : IsRightReturn c a b m) {s : ℝ} (hs : s ∈ Icc a b) :
    (m : ℝ) ≤ (c s).1 := by
  rcases eq_or_lt_of_le hs.1 with rfl | h1
  · exact hr.2.1.ge
  rcases eq_or_lt_of_le hs.2 with rfl | h2
  · exact hr.2.2.1.ge
  exact (hr.2.2.2 s ⟨h1, h2⟩).1.le

/-- The translates of a returning arc of a lifted curve by the integers are returning arcs. -/
theorem IsRightReturn.add_intCast (hc : IsPLoop c w) (hr : IsRightReturn c a b m) (k : ℤ) :
    IsRightReturn c (a + k) (b + k) (m + k * w.1) := by
  have key : ∀ s : ℝ, (c (s + k)).1 = (c s).1 + k * w.1 := fun s => by
    rw [hc.apply_add_intCast s k]
    simp
  refine ⟨by linarith [hr.1], ?_, ?_, fun s hs => ?_⟩
  · rw [key, hr.2.1]
    push_cast
    ring
  · rw [key, hr.2.2.1]
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := hr.2.2.2 (s - k) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have e : s = s - k + k := by ring
    refine ⟨?_, ?_⟩
    · rw [e, key]
      push_cast
      linarith
    · rw [e, hc.isWall_add_intCast]
      exact h2

/-- A returning arc is determined by its first parameter. -/
theorem IsRightReturn.right_unique {b' : ℝ} {m' : ℤ} (hr : IsRightReturn c a b m)
    (hr' : IsRightReturn c a b' m') : b = b' := by
  rcases lt_trichotomy b b' with h | h | h
  · exact absurd hr.isWall_right (hr'.2.2.2 b ⟨hr.1, h⟩).2
  · exact h
  · exact absurd hr'.isWall_right (hr.2.2.2 b' ⟨hr'.1, h⟩).2

/-- **The structure of a returning arc.**  A returning arc of a lifted simple closed curve
transverse to the walls, to the right of the wall `x = m`, lies in one unit square
`[m, m + 1) × (n, n + 1)`; it is shorter than a period; its end points are different; and
shortly before and shortly after the arc the curve lies to the left of the wall. -/
theorem IsRightReturn.exists_cell (hc : IsPLoop c w) (ht : IsTransverse c)
    (hr : IsRightReturn c a b m) :
    ∃ n : ℤ, (∀ s ∈ Icc a b, (c s).1 < m + 1 ∧ (n : ℝ) < (c s).2 ∧ (c s).2 < n + 1) ∧
      b < a + 1 ∧ (c a).2 ≠ (c b).2 ∧
      ∃ ε > 0, (∀ s ∈ Ico (a - ε) a, (c s).1 < m) ∧ ∀ s ∈ Ioc b (b + ε), (c s).1 < m := by
  obtain ⟨hab, ha, hb, hin⟩ := hr
  have hcont : Continuous c := hc.1.continuous
  have hc1 : Continuous fun s => (c s).1 := continuous_fst.comp hcont
  have hc2 : Continuous fun s => (c s).2 := continuous_snd.comp hcont
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ ∈ Ioo a b := ⟨(a + b) / 2, by constructor <;> linarith⟩
  have hfl : ∀ s ∈ Ioo a b, ⌊(c s).1⌋ = ⌊(c s₀).1⌋ ∧ ⌊(c s).2⌋ = ⌊(c s₀).2⌋ := fun s hs =>
    floor_eq_of_forall_not_isWall hcont ordConnected_Ioo (fun s hs => (hin s hs).2) hs hs₀
  -- the closed arc lies in the closed unit square of its midpoint
  have hcl : ∀ s ∈ Icc a b, (⌊(c s₀).1⌋ : ℝ) ≤ (c s).1 ∧ (⌊(c s₀).2⌋ : ℝ) ≤ (c s).2 ∧
      (c s).2 ≤ ⌊(c s₀).2⌋ + 1 := by
    have hclosed : IsClosed {s | (⌊(c s₀).1⌋ : ℝ) ≤ (c s).1 ∧ (⌊(c s₀).2⌋ : ℝ) ≤ (c s).2 ∧
        (c s).2 ≤ ⌊(c s₀).2⌋ + 1} :=
      (isClosed_le continuous_const hc1).inter
        ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const))
    have hsub : Ioo a b ⊆ {s | (⌊(c s₀).1⌋ : ℝ) ≤ (c s).1 ∧ (⌊(c s₀).2⌋ : ℝ) ≤ (c s).2 ∧
        (c s).2 ≤ ⌊(c s₀).2⌋ + 1} := fun s hs => by
      obtain ⟨h1, h2⟩ := hfl s hs
      exact ⟨h1 ▸ Int.floor_le _, h2 ▸ Int.floor_le _, h2 ▸ (Int.lt_floor_add_one _).le⟩
    exact fun s hs => closure_minimal hsub hclosed (by rwa [closure_Ioo hab.ne])
  -- the square lies next to the wall
  have hm : ⌊(c s₀).1⌋ = m := by
    apply le_antisymm
    · have h := (hcl a (left_mem_Icc.mpr hab.le)).1
      rw [ha] at h
      exact_mod_cast h
    · have h : (m : ℝ) < ⌊(c s₀).1⌋ + 1 := (hin s₀ hs₀).1.trans (Int.lt_floor_add_one _)
      have h' : m < ⌊(c s₀).1⌋ + 1 := by exact_mod_cast h
      omega
  -- on the wall the second coordinate is not an integer
  have hlat : ∀ s, (c s).1 = m → ∀ k : ℤ, (c s).2 ≠ k := fun s hs k hk =>
    hc.2.2.2.1 s ⟨(m, k), Prod.ext hs.symm hk.symm⟩
  have hnot : ∀ s ∈ Icc a b, ∀ k : ℤ, (c s).2 ≠ k := by
    intro s hs k hk
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact hlat _ ha k hk
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · exact hlat _ hb k hk
    exact (hin s ⟨h1, h2⟩).2 (Or.inr ⟨k, hk⟩)
  have hx : ∀ s ∈ Icc a b, (c s).1 < m + 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · rw [ha]
      linarith
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · rw [hb]
      linarith
    have h := Int.lt_floor_add_one (c s).1
    rwa [(hfl s ⟨h1, h2⟩).1, hm] at h
  -- the arc is not longer than a period
  have hw1 : IsWall c (a + 1) := by
    have h := (hc.isWall_add_intCast a 1).mpr (Or.inl ⟨m, ha⟩)
    simpa using h
  have hle : b ≤ a + 1 := by
    by_contra hlt
    exact (hin (a + 1) ⟨by linarith, not_le.mp hlt⟩).2 hw1
  have hd : ∀ s, HasDerivAt (fun s => (c s).1) (deriv c s).1 s := fun s =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := c s)).comp_hasDerivAt s
      (hc.1.differentiable (by simp) s).hasDerivAt
  have hlt : b < a + 1 := by
    refine lt_of_le_of_ne hle fun hEq => ?_
    have hper : ∀ s, (c (s + 1)).1 = (c s).1 + w.1 := fun s => by rw [hc.2.1 s, Prod.fst_add]
    have hw0 : (w.1 : ℝ) = 0 := by
      have h := hper a
      rw [← hEq, hb, ha] at h
      linarith
    have hmin : IsLocalMin (fun s => (c s).1) a := by
      filter_upwards [Ioo_mem_nhds (show a - 1 < a by linarith) (show a < a + 1 by linarith)]
        with s hs
      rcases lt_trichotomy s a with h | h | h
      · have h1 := (hin (s + 1) ⟨by linarith [hs.1], by linarith⟩).1
        rw [hper, hw0, add_zero] at h1
        exact ha.trans_le h1.le
      · rw [h]
      · exact ha.trans_le (hin s ⟨h, by linarith [hs.2]⟩).1.le
    exact (ht a).1 ⟨m, ha⟩ (hmin.hasDerivAt_eq_zero (hd a))
  refine ⟨⌊(c s₀).2⌋, fun s hs => ⟨hx s hs, ?_, ?_⟩, hlt, fun hEq => ?_, ?_⟩
  · exact lt_of_le_of_ne (hcl s hs).2.1 (hnot s hs _).symm
  · refine lt_of_le_of_ne (hcl s hs).2.2 fun h => hnot s hs (⌊(c s₀).2⌋ + 1) ?_
    rw [h]
    push_cast
    rfl
  · -- equal end points would be a period apart
    have hmem : c a - c b ∈ lattice := by
      have h0 : c a - c b = 0 := sub_eq_zero.mpr (Prod.ext (ha.trans hb.symm) hEq)
      rw [h0]
      exact zero_mem _
    obtain ⟨k, hk⟩ := hc.2.2.2.2 a b hmem
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk0
    have hk2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  · -- the curve crosses the wall at both ends
    obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_Ico_neg_of_forall_Ioo_pos (f := fun s => (c s).1 - m)
      hab (by rw [deriv_sub_const, (hd a).deriv]; exact (ht a).1 ⟨m, ha⟩) (sub_eq_zero.mpr ha)
      fun s hs => sub_pos.mpr (hin s hs).1
    obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_Ioc_neg_of_forall_Ioo_pos (f := fun s => (c s).1 - m)
      hab (by rw [deriv_sub_const, (hd b).deriv]; exact (ht b).1 ⟨m, hb⟩) (sub_eq_zero.mpr hb)
      fun s hs => sub_pos.mpr (hin s hs).1
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs => ?_, fun s hs => ?_⟩
    · exact sub_neg.mp (h₁ s ⟨by linarith [hs.1, min_le_left ε₁ ε₂], hs.2⟩)
    · exact sub_neg.mp (h₂ s ⟨hs.1, by linarith [hs.2, min_le_right ε₁ ε₂]⟩)

end Skein.Punctured
