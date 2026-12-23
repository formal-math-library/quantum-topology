import Canon.Lemmas.Subfactor.ADE.ArmGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric

/-!
# The angles of the Dynkin diagrams

The angle `π / h` fits the Dynkin diagram with Coxeter number `h`, that is `n + 1` for `A_n`,
`2 m - 2` for `D_m`, and `12`, `18`, `30` for `E₆`, `E₇`, `E₈`. Two of these diagrams have the
same norm only if they have the same Coxeter number.

## Main definitions

* `Subfactor.ArmAngle.typeA`, `typeD`, `typeE6`, `typeE7`, `typeE8`.
-/

open Real

namespace Subfactor

namespace ArmAngle

/-- The sine of twice an angle over the sine of three times it. -/
theorem sin_two_div_three {x : ℝ} (h : sin (3 * x) ≠ 0) :
    sin (2 * x) / sin (3 * x) = 2 * cos x / ((2 * cos x) ^ 2 - 1) := by
  have h3 : sin (3 * x) = sin x * ((2 * cos x) ^ 2 - 1) := by
    rw [sin_three_mul]
    linear_combination (-4 * sin x) * sin_sq_add_cos_sq x
  rw [h3] at h ⊢
  rw [sin_two_mul]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  field_simp

/-- The sine of an angle over the sine of twice it. -/
theorem sin_one_div_two {x : ℝ} (h : sin (2 * x) ≠ 0) :
    sin x / sin (2 * x) = 1 / (2 * cos x) := by
  rw [sin_two_mul] at h ⊢
  have h1 : sin x ≠ 0 := fun e => h (by rw [e]; ring)
  have h2 : cos x ≠ 0 := fun e => h (by rw [e]; ring)
  field_simp

/-- The sine does not vanish strictly between `0` and `π`. -/
theorem sin_ne_zero_of_lt {x : ℝ} (h0 : 0 < x) (h1 : x < π) : sin x ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi h0 h1).ne'

/-- The angle of the path with `n + 2` vertices. -/
noncomputable def typeA (n : ℕ) : ArmAngle (n + 1) 0 0 where
  x := π / (n + 3)
  pos := by positivity
  lt_pi_div_two := by
    gcongr
    · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  lt_first := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [pi_pos]
  lt_second := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  lt_third := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  branch := by
    have e1 : ((n + 1 : ℕ) : ℝ) * (π / (n + 3)) = π - 2 * (π / (n + 3)) := by
      push_cast; field_simp; ring
    have e2 : (((n + 1 : ℕ) : ℝ) + 1) * (π / (n + 3)) = π - π / (n + 3) := by
      push_cast; field_simp; ring
    simp only [Nat.cast_zero, zero_mul, sin_zero, zero_div, add_zero]
    rw [e1, e2, sin_pi_sub, sin_pi_sub, sin_two_mul]
    have : sin (π / ((n : ℝ) + 3)) ≠ 0 := sin_ne_zero_of_lt (by positivity) (div_lt_self pi_pos
      (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    field_simp

/-- The angle of the fork with `n + 4` vertices. -/
noncomputable def typeD (n : ℕ) : ArmAngle (n + 1) 1 1 where
  x := π / (2 * n + 6)
  pos := by positivity
  lt_pi_div_two := by
    gcongr
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  lt_first := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  lt_second := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  lt_third := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  branch := by
    set x := π / (2 * (n : ℝ) + 6) with hx
    have hx0 : 0 < x := by positivity
    have hlt : x < π / 2 := by
      rw [hx]; gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have e1 : ((n + 1 : ℕ) : ℝ) * x = π / 2 - 2 * x := by rw [hx]; push_cast; field_simp; ring
    have e2 : (((n + 1 : ℕ) : ℝ) + 1) * x = π / 2 - x := by rw [hx]; push_cast; field_simp; ring
    have hs : sin x ≠ 0 := sin_ne_zero_of_lt hx0 (by linarith [pi_pos])
    have hc : cos x ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'
    simp only [Nat.cast_one, one_mul]
    rw [e1, e2, sin_pi_div_two_sub, sin_pi_div_two_sub, show ((1 : ℝ) + 1) * x = 2 * x by ring,
      sin_two_mul, cos_two_mul]
    field_simp
    ring

/-- The equation `c² = 2 + √3` at `E₆`. -/
theorem two_cos_pi_div_twelve : ((2 * cos (π / 12)) ^ 2 - 2) ^ 2 = 3 := by
  rw [show (2 * cos (π / 12)) ^ 2 - 2 = 2 * cos (2 * (π / 12)) by rw [cos_two_mul]; ring,
    show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six, ← mul_div_assoc,
    mul_div_cancel_left₀ _ two_ne_zero, sq_sqrt (by norm_num)]

/-- The cubic equation at `E₇`. -/
theorem two_cos_pi_div_eighteen :
    ((2 * cos (π / 18)) ^ 2 - 2) ^ 3 - 3 * ((2 * cos (π / 18)) ^ 2 - 2) - 1 = 0 := by
  rw [show (2 * cos (π / 18)) ^ 2 - 2 = 2 * cos (π / 9) by
    rw [show π / 9 = 2 * (π / 18) by ring, cos_two_mul]; ring]
  have h := cos_three_mul (π / 9)
  rw [show 3 * (π / 9) = π / 3 by ring, cos_pi_div_three] at h
  linear_combination (-2 : ℝ) * h

/-- The quartic equation at `E₈`. -/
theorem two_cos_pi_div_thirty :
    ((2 * cos (π / 30)) ^ 2 - 2) ^ 4 + ((2 * cos (π / 30)) ^ 2 - 2) ^ 3 -
      4 * ((2 * cos (π / 30)) ^ 2 - 2) ^ 2 - 4 * ((2 * cos (π / 30)) ^ 2 - 2) + 1 = 0 := by
  rw [show (2 * cos (π / 30)) ^ 2 - 2 = 2 * cos (π / 15) by
    rw [show π / 15 = 2 * (π / 30) by ring, cos_two_mul]; ring]
  set w := 2 * cos (π / 15) with hw
  have h3 : w ^ 3 - 3 * w = 2 * cos (π / 5) := by
    rw [show π / 5 = 3 * (π / 15) by ring, cos_three_mul, hw]; ring
  have h5 : (2 * cos (π / 5)) ^ 2 = 2 * cos (π / 5) + 1 := by
    rw [cos_pi_div_five]
    have := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    linear_combination (1 / 4 : ℝ) * this
  have hne : w ^ 2 - w - 1 ≠ 0 := by
    intro h
    have h1 : (1 + sqrt 5) / 2 < w := by
      have : cos (π / 5) < cos (π / 15) :=
        cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
      rw [cos_pi_div_five] at this
      rw [hw]
      linarith
    have := sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith [sqrt_nonneg 5]
  have hprod : (w ^ 4 + w ^ 3 - 4 * w ^ 2 - 4 * w + 1) * (w ^ 2 - w - 1) = 0 := by
    linear_combination (w ^ 3 - 3 * w + 2 * cos (π / 5) - 1) * h3 + h5
  exact (mul_eq_zero.mp hprod).resolve_right hne

/-- The angle of `E₆`. -/
noncomputable def typeE6 : ArmAngle 2 2 1 where
  x := π / 12
  pos := by positivity
  lt_pi_div_two := by linarith [pi_pos]
  lt_first := by push_cast; linarith [pi_pos]
  lt_second := by push_cast; linarith [pi_pos]
  lt_third := by push_cast; linarith [pi_pos]
  branch := by
    norm_num
    rw [sin_two_div_three (sin_ne_zero_of_lt (by positivity) (by linarith [pi_pos])),
      sin_one_div_two (sin_ne_zero_of_lt (by positivity) (by linarith [pi_pos]))]
    have hc : 0 < cos (π / 12) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h1 : (2 * cos (π / 12)) ^ 2 - 1 ≠ 0 := fun h => by
      nlinarith [two_cos_pi_div_twelve]
    have := two_cos_pi_div_twelve
    have hc' : 2 * cos (π / 12) ≠ 0 := mul_ne_zero two_ne_zero hc.ne'
    generalize 2 * cos (π / 12) = c at *
    generalize hE : c ^ 2 - 1 = E at *
    field_simp
    subst hE
    linear_combination -this

/-- The angle of `E₇`. -/
noncomputable def typeE7 : ArmAngle 3 2 1 where
  x := π / 18
  pos := by positivity
  lt_pi_div_two := by linarith [pi_pos]
  lt_first := by push_cast; linarith [pi_pos]
  lt_second := by push_cast; linarith [pi_pos]
  lt_third := by push_cast; linarith [pi_pos]
  branch := by
    norm_num
    set x := π / 18 with hx
    have h4 : sin (4 * x) = sin x * ((2 * cos x) * ((2 * cos x) ^ 2 - 2)) := by
      rw [show 4 * x = 2 * (2 * x) by ring, sin_two_mul (2 * x), sin_two_mul, cos_two_mul]; ring
    have h3 : sin (3 * x) = sin x * ((2 * cos x) ^ 2 - 1) := by
      rw [sin_three_mul]
      linear_combination (-4 * sin x) * sin_sq_add_cos_sq x
    have hs : sin x ≠ 0 := sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])
    have hs4 : sin (4 * x) ≠ 0 := sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])
    have hs3 : sin (3 * x) ≠ 0 := sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])
    rw [h4] at hs4
    rw [sin_two_div_three hs3,
      sin_one_div_two (sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])), h4, h3,
      mul_div_mul_left _ _ hs]
    rw [h3] at hs3
    have := two_cos_pi_div_eighteen
    rw [← hx] at this
    obtain ⟨-, h4'⟩ := mul_ne_zero_iff.mp hs4
    obtain ⟨h2, h2'⟩ := mul_ne_zero_iff.mp h4'
    obtain ⟨-, h1⟩ := mul_ne_zero_iff.mp hs3
    generalize 2 * cos x = c at *
    field_simp
    linear_combination -this

/-- The angle of `E₈`. -/
noncomputable def typeE8 : ArmAngle 4 2 1 where
  x := π / 30
  pos := by positivity
  lt_pi_div_two := by linarith [pi_pos]
  lt_first := by push_cast; linarith [pi_pos]
  lt_second := by push_cast; linarith [pi_pos]
  lt_third := by push_cast; linarith [pi_pos]
  branch := by
    norm_num
    set x := π / 30 with hx
    have h4 : sin (4 * x) = sin x * ((2 * cos x) * ((2 * cos x) ^ 2 - 2)) := by
      rw [show 4 * x = 2 * (2 * x) by ring, sin_two_mul (2 * x), sin_two_mul, cos_two_mul]; ring
    have h3 : sin (3 * x) = sin x * ((2 * cos x) ^ 2 - 1) := by
      rw [sin_three_mul]
      linear_combination (-4 * sin x) * sin_sq_add_cos_sq x
    have h5 : sin (5 * x) = sin x * ((2 * cos x) ^ 4 - 3 * (2 * cos x) ^ 2 + 1) := by
      have ha := sin_add (4 * x) x
      have hb := sin_sub (4 * x) x
      rw [show 4 * x + x = 5 * x by ring] at ha
      rw [show 4 * x - x = 3 * x by ring, h3] at hb
      rw [h4] at ha hb
      linear_combination ha + hb
    have hs : sin x ≠ 0 := sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])
    have hs5 : sin (5 * x) ≠ 0 := sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])
    have hs3 : sin (3 * x) ≠ 0 := sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])
    have hc : 2 * cos x ≠ 0 := mul_ne_zero two_ne_zero
      (cos_pos_of_mem_Ioo ⟨by rw [hx]; linarith [pi_pos], by rw [hx]; linarith [pi_pos]⟩).ne'
    rw [h5] at hs5
    rw [sin_two_div_three hs3,
      sin_one_div_two (sin_ne_zero_of_lt (by positivity) (by rw [hx]; linarith [pi_pos])), h4, h5,
      mul_div_mul_left _ _ hs]
    rw [h3] at hs3
    have := two_cos_pi_div_thirty
    rw [← hx] at this
    obtain ⟨-, h5'⟩ := mul_ne_zero_iff.mp hs5
    obtain ⟨-, h1⟩ := mul_ne_zero_iff.mp hs3
    generalize 2 * cos x = c at *
    generalize hD : c ^ 4 - 3 * c ^ 2 + 1 = D at *
    generalize hE : c ^ 2 - 1 = E at *
    field_simp
    subst hD hE
    linear_combination -this

/-- Two fitting angles of trees with equal norms are equal. -/
theorem eq_of_graphNorm_eq {p q r p' q' r' : ℕ} (A : ArmAngle p q r) (B : ArmAngle p' q' r')
    (h : (PointedGraph.threeArmTree p q r).graphNorm =
      (PointedGraph.threeArmTree p' q' r').graphNorm) : A.x = B.x := by
  rw [A.graphNorm_threeArmTree, B.graphNorm_threeArmTree,
    ENNReal.ofReal_eq_ofReal_iff A.two_cos_pos.le B.two_cos_pos.le] at h
  exact injOn_cos ⟨A.pos.le, by linarith [A.lt_pi_div_two, pi_pos]⟩
    ⟨B.pos.le, by linarith [B.lt_pi_div_two, pi_pos]⟩ (by linarith)

end ArmAngle

end Subfactor
