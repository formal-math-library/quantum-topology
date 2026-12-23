/-
Homeomorphisms between regions cut out by bounds on the square of the fibre coordinate.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign

/-!
# Bands of squares

For functions `0 ≤ a ≤ b` on a space `P` the band is the set of the pairs `(p, y)` with
`a p ≤ y² ≤ b p`.  Two bands whose lower bounds vanish at the same points and whose bounds agree
at the same points are homeomorphic over `P`, by the affine change of `y²` from one interval to
the other which keeps the sign of `y`.

## Main results

* `SquareBand.exists_homeomorph`: the homeomorphism.
-/

open Set Filter Topology

noncomputable section

namespace SquareBand

variable {P : Type*}

/-- The band between two bounds on the square. -/
def band (a b : P → ℝ) : Set (P × ℝ) :=
  {q | a q.1 ≤ q.2 ^ 2 ∧ q.2 ^ 2 ≤ b q.1}

/-- The position of the square in its interval. -/
def ratio (a b : P → ℝ) (q : P × ℝ) : ℝ :=
  (q.2 ^ 2 - a q.1) / (b q.1 - a q.1)

/-- The new square. -/
def newSq (a b a' b' : P → ℝ) (q : P × ℝ) : ℝ :=
  a' q.1 + ratio a b q * (b' q.1 - a' q.1)

/-- The new coordinate. -/
def newCoord (a b a' b' : P → ℝ) (q : P × ℝ) : ℝ :=
  Real.sign q.2 * √(newSq a b a' b' q)

variable {a b a' b' : P → ℝ} {q : P × ℝ}

/-- The position is between zero and one. -/
theorem ratio_mem (hq : q ∈ band a b) : 0 ≤ ratio a b q ∧ ratio a b q ≤ 1 := by
  obtain ⟨h1, h2⟩ := hq
  exact ⟨div_nonneg (by linarith) (by linarith),
    div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The new square is in the new interval. -/
theorem newSq_mem (hab' : ∀ p, a' p ≤ b' p) (hq : q ∈ band a b) :
    a' q.1 ≤ newSq a b a' b' q ∧ newSq a b a' b' q ≤ b' q.1 := by
  obtain ⟨h1, h2⟩ := ratio_mem hq
  have h3 := sub_nonneg.2 (hab' q.1)
  constructor <;> simp only [newSq] <;> nlinarith

/-- At the lower bound the new square is the new lower bound. -/
theorem newSq_of_eq_left (h : q.2 ^ 2 = a q.1) : newSq a b a' b' q = a' q.1 := by
  simp [newSq, ratio, h]

/-- At the upper bound the new square is the new upper bound. -/
theorem newSq_of_eq_right (he : ∀ p, a p = b p ↔ a' p = b' p) (h : q.2 ^ 2 = b q.1) :
    newSq a b a' b' q = b' q.1 := by
  rcases eq_or_ne (a q.1) (b q.1) with hab | hab
  · rw [newSq_of_eq_left (h.trans hab.symm), (he _).1 hab]
  · simp [newSq, ratio, h, div_self (sub_ne_zero.2 hab.symm)]

/-- The new square vanishes exactly on the zero section. -/
theorem newSq_eq_zero_iff (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, 0 ≤ a' p) (hab' : ∀ p, a' p ≤ b' p)
    (h0 : ∀ p, a p = 0 ↔ a' p = 0) (he : ∀ p, a p = b p ↔ a' p = b' p) (hq : q ∈ band a b) :
    newSq a b a' b' q = 0 ↔ q.2 = 0 := by
  constructor
  · intro h
    have ha0 : a' q.1 = 0 := le_antisymm (h ▸ (newSq_mem hab' hq).1) (ha' _)
    rcases eq_or_ne (a q.1) (b q.1) with hab | hab
    · have hb : b q.1 = 0 := hab ▸ (h0 _).2 ha0
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (hb ▸ hq.2) (sq_nonneg _))
    · rw [newSq, ha0, zero_add, sub_zero, mul_eq_zero] at h
      rcases h with h | h
      · rw [ratio, div_eq_zero_iff, or_iff_left (sub_ne_zero.2 hab.symm), sub_eq_zero,
          (h0 _).2 ha0] at h
        exact pow_eq_zero_iff two_ne_zero |>.1 h
      · exact absurd ((he _).2 (ha0.trans h.symm)) hab
  · intro h
    have hq' : a q.1 = 0 := le_antisymm (by simpa [h] using hq.1) (ha _)
    rw [newSq_of_eq_left (by rw [h, hq']; norm_num), (h0 _).1 hq']

/-- The square of the new coordinate is the new square. -/
theorem newCoord_sq (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, 0 ≤ a' p) (hab' : ∀ p, a' p ≤ b' p)
    (h0 : ∀ p, a p = 0 ↔ a' p = 0) (he : ∀ p, a p = b p ↔ a' p = b' p) (hq : q ∈ band a b) :
    newCoord a b a' b' q ^ 2 = newSq a b a' b' q := by
  rw [newCoord, mul_pow, Real.sq_sqrt ((ha' _).trans (newSq_mem hab' hq).1)]
  rcases eq_or_ne q.2 0 with h | h
  · simp [h, (newSq_eq_zero_iff ha ha' hab' h0 he hq).2 h]
  · rcases Real.sign_apply_eq_of_ne_zero q.2 h with hs | hs <;> simp [hs]

variable [TopologicalSpace P]

/-- The new square is continuous on the band. -/
theorem continuousOn_newSq (hac : Continuous a) (hbc : Continuous b) (hac' : Continuous a')
    (hbc' : Continuous b') (he : ∀ p, a p = b p ↔ a' p = b' p) :
    ContinuousOn (newSq a b a' b') (band a b) := by
  intro q hq
  have hca : ContinuousWithinAt (fun q : P × ℝ => a' q.1) (band a b) q :=
    (hac'.comp continuous_fst).continuousWithinAt
  rcases eq_or_ne (a q.1) (b q.1) with hab | hab
  · have hz : b' q.1 - a' q.1 = 0 := sub_eq_zero.2 ((he _).1 hab).symm
    have hd : ContinuousWithinAt (fun q : P × ℝ => b' q.1 - a' q.1) (band a b) q :=
      ((hbc'.comp continuous_fst).sub (hac'.comp continuous_fst)).continuousWithinAt
    refine hca.add ?_
    show Tendsto _ _ (𝓝 (ratio a b q * (b' q.1 - a' q.1)))
    rw [hz, mul_zero]
    refine squeeze_zero_norm' (a := fun q : P × ℝ => |b' q.1 - a' q.1|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨h1, h2⟩ := ratio_mem hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
      exact mul_le_of_le_one_left (abs_nonneg _) h2
    · simpa [ContinuousWithinAt, hz] using hd.abs
  · refine hca.add (ContinuousWithinAt.mul ?_
      ((hbc'.comp continuous_fst).sub (hac'.comp continuous_fst)).continuousWithinAt)
    exact ((continuous_snd.pow 2).sub (hac.comp continuous_fst)).continuousWithinAt.div
      ((hbc.comp continuous_fst).sub (hac.comp continuous_fst)).continuousWithinAt
      (sub_ne_zero.2 hab.symm)

/-- The new coordinate is continuous on the band. -/
theorem continuousOn_newCoord (hac : Continuous a) (hbc : Continuous b) (hac' : Continuous a')
    (hbc' : Continuous b') (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, 0 ≤ a' p)
    (hab' : ∀ p, a' p ≤ b' p) (h0 : ∀ p, a p = 0 ↔ a' p = 0)
    (he : ∀ p, a p = b p ↔ a' p = b' p) : ContinuousOn (newCoord a b a' b') (band a b) := by
  intro q hq
  have hs : ContinuousWithinAt (fun q => √(newSq a b a' b' q)) (band a b) q :=
    (continuousOn_newSq hac hbc hac' hbc' he q hq).sqrt
  rcases eq_or_ne q.2 0 with h | h
  · have hz := (newSq_eq_zero_iff ha ha' hab' h0 he hq).2 h
    show Tendsto _ _ (𝓝 (Real.sign q.2 * √(newSq a b a' b' q)))
    rw [hz, Real.sqrt_zero, mul_zero]
    refine squeeze_zero_norm' (a := fun q => √(newSq a b a' b' q)) ?_ ?_
    · refine Eventually.of_forall fun y => ?_
      show |Real.sign y.2 * _| ≤ _
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (abs_of_nonneg (Real.sqrt_nonneg _)).le
      rcases Real.sign_apply_eq y.2 with hy | hy | hy <;> simp [hy]
    · simpa [ContinuousWithinAt, hz] using hs
  · refine ContinuousWithinAt.mul ?_ hs
    refine (continuous_snd.continuousWithinAt (s := band a b) (x := q)).tendsto.eventually
      (p := fun y => Real.sign y = Real.sign q.2) ?_ |> fun h' =>
        continuousWithinAt_const.congr_of_eventuallyEq h' rfl
    rcases lt_or_gt_of_ne h with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      rw [Real.sign_of_neg h, Real.sign_of_neg hy]
    · filter_upwards [lt_mem_nhds h] with y hy
      rw [Real.sign_of_pos h, Real.sign_of_pos hy]

omit [TopologicalSpace P] in
/-- The inverse change undoes the change. -/
theorem newCoord_newCoord (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, 0 ≤ a' p)
    (hab' : ∀ p, a' p ≤ b' p) (h0 : ∀ p, a p = 0 ↔ a' p = 0)
    (he : ∀ p, a p = b p ↔ a' p = b' p) (hq : q ∈ band a b) :
    newCoord a' b' a b (q.1, newCoord a b a' b' q) = q.2 := by
  set q' : P × ℝ := (q.1, newCoord a b a' b' q) with hq'
  have hsq : q'.2 ^ 2 = newSq a b a' b' q := newCoord_sq ha ha' hab' h0 he hq
  have hback : newSq a' b' a b q' = q.2 ^ 2 := by
    rcases eq_or_ne (a q.1) (b q.1) with hd | hd
    · rw [newSq, show q'.1 = q.1 from rfl, ← hd, sub_self, mul_zero, add_zero]
      exact le_antisymm hq.1 (hd ▸ hq.2)
    · have hd1 : b q.1 - a q.1 ≠ 0 := sub_ne_zero.2 hd.symm
      have hd2 : b' q.1 - a' q.1 ≠ 0 := sub_ne_zero.2 fun h => hd ((he _).2 h.symm)
      rw [newSq, ratio, hsq, show q'.1 = q.1 from rfl, newSq, ratio]
      field_simp
      ring
  show Real.sign q'.2 * √(newSq a' b' a b q') = q.2
  rw [hback, Real.sqrt_sq_eq_abs]
  rcases eq_or_ne q.2 0 with h | h
  · simp [h]
  · have hp : 0 < √(newSq a b a' b' q) := Real.sqrt_pos.2
      (lt_of_le_of_ne ((ha' _).trans (newSq_mem hab' hq).1)
        (fun h' => h ((newSq_eq_zero_iff ha ha' hab' h0 he hq).1 h'.symm)))
    rcases lt_or_gt_of_ne h with h | h
    · rw [show q'.2 = -√(newSq a b a' b' q) by simp [hq', newCoord, Real.sign_of_neg h],
        Real.sign_of_neg (neg_lt_zero.2 hp), abs_of_neg h]
      ring
    · rw [show q'.2 = √(newSq a b a' b' q) by simp [hq', newCoord, Real.sign_of_pos h],
        Real.sign_of_pos hp, abs_of_pos h, one_mul]

/-- **Bands of squares are homeomorphic** when their lower bounds vanish together and their
bounds agree together; the boundary sheets correspond. -/
theorem exists_homeomorph (hac : Continuous a) (hbc : Continuous b) (hac' : Continuous a')
    (hbc' : Continuous b') (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, 0 ≤ a' p) (hab : ∀ p, a p ≤ b p)
    (hab' : ∀ p, a' p ≤ b' p) (h0 : ∀ p, a p = 0 ↔ a' p = 0)
    (he : ∀ p, a p = b p ↔ a' p = b' p) :
    ∃ Θ : band a b ≃ₜ band a' b', ∀ q : band a b,
      (Θ q).1.1 = q.1.1 ∧ ((Θ q).1.2 ^ 2 = a' q.1.1 ↔ q.1.2 ^ 2 = a q.1.1) ∧
        ((Θ q).1.2 ^ 2 = b' q.1.1 ↔ q.1.2 ^ 2 = b q.1.1) := by
  have h0' : ∀ p, a' p = 0 ↔ a p = 0 := fun p => (h0 p).symm
  have he' : ∀ p, a' p = b' p ↔ a p = b p := fun p => (he p).symm
  have hmem : ∀ {a b a' b' : P → ℝ}, (∀ p, 0 ≤ a p) → (∀ p, 0 ≤ a' p) → (∀ p, a' p ≤ b' p) →
      (∀ p, a p = 0 ↔ a' p = 0) → (∀ p, a p = b p ↔ a' p = b' p) → ∀ q ∈ band a b,
      (q.1, newCoord a b a' b' q) ∈ band a' b' := fun ha ha' hab' h0 he q hq => by
    show _ ≤ newCoord _ _ _ _ q ^ 2 ∧ newCoord _ _ _ _ q ^ 2 ≤ _
    rw [newCoord_sq ha ha' hab' h0 he hq]
    exact newSq_mem hab' hq
  refine ⟨{
    toFun := fun q => ⟨(q.1.1, newCoord a b a' b' q.1), hmem ha ha' hab' h0 he _ q.2⟩
    invFun := fun q => ⟨(q.1.1, newCoord a' b' a b q.1), hmem ha' ha hab h0' he' _ q.2⟩
    left_inv := fun q => Subtype.ext (Prod.ext rfl
      (newCoord_newCoord ha ha' hab' h0 he q.2))
    right_inv := fun q => Subtype.ext (Prod.ext rfl
      (newCoord_newCoord ha' ha hab h0' he' q.2))
    continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_domRestrict.1
        (continuousOn_newCoord hac hbc hac' hbc' ha ha' hab' h0 he))).subtype_mk _
    continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuousOn_iff_continuous_domRestrict.1
        (continuousOn_newCoord hac' hbc' hac hbc ha' ha hab h0' he'))).subtype_mk _ },
    fun q => ⟨rfl, ?_, ?_⟩⟩
  · show newCoord a b a' b' q.1 ^ 2 = _ ↔ _
    rw [newCoord_sq ha ha' hab' h0 he q.2]
    refine ⟨fun h => ?_, newSq_of_eq_left⟩
    rcases eq_or_ne (a q.1.1) (b q.1.1) with hd | hd
    · exact le_antisymm (hd ▸ q.2.2) q.2.1
    · rw [newSq, add_eq_left, mul_eq_zero, or_iff_left (sub_ne_zero.2
        fun h' => hd ((he _).2 h'.symm)), ratio, div_eq_zero_iff,
        or_iff_left (sub_ne_zero.2 hd.symm), sub_eq_zero] at h
      exact h
  · show newCoord a b a' b' q.1 ^ 2 = _ ↔ _
    rw [newCoord_sq ha ha' hab' h0 he q.2]
    refine ⟨fun h => ?_, newSq_of_eq_right he⟩
    rcases eq_or_ne (a q.1.1) (b q.1.1) with hd | hd
    · exact le_antisymm q.2.2 (hd ▸ q.2.1)
    · have hd' : b' q.1.1 - a' q.1.1 ≠ 0 := sub_ne_zero.2 fun h' => hd ((he _).2 h'.symm)
      have hr : ratio a b q.1 = 1 := by
        rw [newSq] at h
        exact mul_right_cancel₀ hd' (by linarith)
      rw [ratio, div_eq_one_iff_eq (sub_ne_zero.2 hd.symm)] at hr
      linarith

end SquareBand

end
