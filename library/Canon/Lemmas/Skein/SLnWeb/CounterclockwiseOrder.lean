/-
The counterclockwise order of complex numbers through the areas that they span.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The counterclockwise order of complex numbers

Three complex numbers of different arguments are in counterclockwise order if two of the angles from
each of them to the next one are less than a half turn.  An angle is less than a half turn if the
parallelogram that it spans has positive area.

## Main results

* `Skein.not_sbtw_iff`: three elements are in one of two circular orders.
* `Skein.sbtw_arg_iff`: the counterclockwise order through areas.
-/

open scoped ComplexConjugate

namespace Skein

/-- Three angles in counterclockwise order have representatives in increasing order within one
turn. -/
theorem exists_lt_of_sbtw {α β γ : Real.Angle} (h : sbtw α β γ) :
    ∃ a b c : ℝ, (a : Real.Angle) = α ∧ (b : Real.Angle) = β ∧ (c : Real.Angle) = γ ∧
      a < b ∧ b < c ∧ c < a + 2 * Real.pi := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  induction α using Real.Angle.induction_on with | h a => ?_
  induction β using Real.Angle.induction_on with | h b => ?_
  induction γ using Real.Angle.induction_on with | h c => ?_
  have h := not_le.1 ((sbtw_iff_not_btw.1 h) ∘ QuotientAddGroup.btw_coe_iff.2)
  have ha := toIocMod_mem_Ioc Real.two_pi_pos c a
  have hb := toIcoMod_mem_Ico Real.two_pi_pos c b
  refine ⟨_, _, c + 2 * Real.pi, ?_, ?_, ?_, h, hb.2, by linarith [ha.1]⟩
  · rw [toIocMod, Real.Angle.coe_sub]
    simp
  · rw [toIcoMod, Real.Angle.coe_sub]
    simp
  · simp

/-- The area of the parallelogram of two complex numbers through the angle between them. -/
theorem im_conj_mul_eq {z w : ℂ} {a b : ℝ} (ha : (a : Real.Angle) = (z.arg : Real.Angle))
    (hb : (b : Real.Angle) = (w.arg : Real.Angle)) :
    (conj z * w).im = ‖z‖ * ‖w‖ * Real.sin (b - a) := by
  have h : ∀ {z : ℂ} {a : ℝ}, (a : Real.Angle) = (z.arg : Real.Angle) →
      z.re = ‖z‖ * Real.cos a ∧ z.im = ‖z‖ * Real.sin a := fun {z a} ha => by
    rw [← Real.Angle.cos_coe, ← Real.Angle.sin_coe, ha, Real.Angle.cos_coe, Real.Angle.sin_coe,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    exact ⟨rfl, rfl⟩
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, (h ha).1, (h ha).2, (h hb).1, (h hb).2,
    Real.sin_sub]
  ring

/-- Of the three angles between complex numbers in counterclockwise order two are less than a half
turn. -/
theorem two_pos_of_sbtw {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : sbtw (x.arg : Real.Angle) y.arg z.arg) :
    0 < (conj x * y).im ∧ 0 < (conj y * z).im ∨ 0 < (conj y * z).im ∧ 0 < (conj z * x).im ∨
      0 < (conj z * x).im ∧ 0 < (conj x * y).im := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hca⟩ := exists_lt_of_sbtw h
  have ha' : ((a + 2 * Real.pi : ℝ) : Real.Angle) = x.arg := by simp [ha]
  have hpos : ∀ {z w : ℂ} {a b : ℝ}, (a : Real.Angle) = (z.arg : Real.Angle) →
      (b : Real.Angle) = (w.arg : Real.Angle) → z ≠ 0 → w ≠ 0 → a < b → b < a + Real.pi →
      0 < (conj z * w).im := fun {z w a b} ha hb hz hw h h' => by
    rw [im_conj_mul_eq ha hb]
    exact mul_pos (mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  by_cases h1 : b < a + Real.pi
  · by_cases h2 : c < b + Real.pi
    · exact .inl ⟨hpos ha hb hx hy hab h1, hpos hb hc hy hz hbc h2⟩
    · exact .inr (.inr ⟨hpos hc ha' hz hx hca (by linarith), hpos ha hb hx hy hab h1⟩)
  · exact .inr (.inl ⟨hpos hb hc hy hz hbc (by linarith), hpos hc ha' hz hx hca (by linarith)⟩)

/-- Three different elements of a circular order are in this order or in the reversed one. -/
theorem not_sbtw_iff {α : Type*} [CircularOrder α] {a b c : α} (hab : b ≠ a) (hbc : c ≠ b)
    (hca : a ≠ c) : ¬ sbtw a b c ↔ sbtw c b a := by
  rw [← btw_iff_not_sbtw]
  refine ⟨fun h => sbtw_iff_btw_not_btw.2 ⟨h, fun h' => ?_⟩, fun h => h.btw⟩
  rcases btw_antisymm h h' with h1 | h1 | h1
  exacts [hbc h1, hab h1, hca h1]

/-- **The counterclockwise order through areas.** Complex numbers of different arguments are in
counterclockwise order if and only if two of the three angles between them are less than a half
turn. -/
theorem sbtw_arg_iff {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : (y.arg : Real.Angle) ≠ x.arg) (hyz : (z.arg : Real.Angle) ≠ y.arg)
    (hzx : (x.arg : Real.Angle) ≠ z.arg) :
    sbtw (x.arg : Real.Angle) y.arg z.arg ↔
      0 < (conj x * y).im ∧ 0 < (conj y * z).im ∨ 0 < (conj y * z).im ∧ 0 < (conj z * x).im ∨
        0 < (conj z * x).im ∧ 0 < (conj x * y).im := by
  refine ⟨two_pos_of_sbtw hx hy hz, fun h => ?_⟩
  by_contra hn
  have h3 := two_pos_of_sbtw hz hy hx ((not_sbtw_iff hxy hyz hzx).1 hn)
  have hneg : ∀ z w : ℂ, (conj z * w).im = -(conj w * z).im := fun z w => by
    simp [Complex.mul_im]
    ring
  rw [hneg z y, hneg y x, hneg x z] at h3
  rcases h with h | h | h <;> rcases h3 with h3 | h3 | h3 <;> linarith [h.1, h.2, h3.1, h3.2]

end Skein
