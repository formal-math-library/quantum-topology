/-
Dedekind sums on a triangle of slopes of a torus.
-/
import Canon.Casson.Walker
import Canon.Lemmas.NumberTheory.DedekindInverse
import Canon.Lemmas.NumberTheory.DedekindReciprocity

/-!
# Dedekind sums on a triangle of slopes

Walker's surgery formula compares two surgeries on one knot through the signed Dedekind sums
`s(⟨x, a⟩, ⟨y, a⟩)` of the slopes `a`, where `y` is the primitive class of the rational longitude
and `⟨x, y⟩ = 1`.  For two slopes `a`, `b` with `⟨a, b⟩ = 1` and their sum, Dedekind reciprocity
removes these sums: weighted with the intersection numbers `⟨a, y⟩`, `⟨b, y⟩` and `⟨a + b, y⟩` they
satisfy a linear relation with an elementary right-hand side.

## Main result

* `ComparisonTheorems.Walker.bracket_mul_signedDedekindSum_add`: the relation.
-/

open Casson.IsWalkerInvariant

namespace ComparisonTheorems.Walker

/-- The signed Dedekind sum is the Dedekind sum of the first argument with the sign of the second
one. -/
theorem signedDedekindSum_eq_sign_mul (h k : ℤ) :
    signedDedekindSum h k = dedekindSum (k.sign * h) k.natAbs := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [signedDedekindSum, Int.sign_eq_neg_one_of_neg hk, dedekindSum_neg]
  · simp [signedDedekindSum, dedekindSum]
  · simp [signedDedekindSum, Int.sign_eq_one_of_pos hk]

/-- Signed Dedekind sums of numbers that are inverse to each other modulo `k` agree. -/
theorem signedDedekindSum_eq_of_mul_add {h h' k m : ℤ} (hm : h * h' + m * k = 1) :
    signedDedekindSum h k = signedDedekindSum h' k := by
  rw [signedDedekindSum, signedDedekindSum, dedekindSum_eq_of_mul_modEq_one (h' := h')]
  exact Int.modEq_iff_dvd.2 (Int.natAbs_dvd.2 ⟨m, by linear_combination -hm⟩)

/-- **Reciprocity** of signed Dedekind sums. -/
theorem signedDedekindSum_reciprocity {h k : ℤ} (hh : h ≠ 0) (hk : k ≠ 0) (hhk : IsCoprime h k) :
    12 * signedDedekindSum h k + 12 * signedDedekindSum k h =
      (h : ℚ) / k + (k : ℚ) / h + 1 / ((h : ℚ) * k) - 3 * (Int.sign (h * k) : ℚ) := by
  rw [signedDedekindSum_eq_sign_mul, signedDedekindSum_eq_sign_mul,
    dedekindSum_sign_reciprocity hh hk hhk]

/-- The signed Dedekind sum depends on its first argument modulo the second one. -/
theorem signedDedekindSum_add_mul (h m k : ℤ) :
    signedDedekindSum (h + m * k) k = signedDedekindSum h k := by
  rw [signedDedekindSum, signedDedekindSum, ← dedekindSum_add_intCast_mul h (m * k.sign), mul_assoc,
    Int.sign_mul_natAbs]

/-- The signed Dedekind sum is odd in its first argument. -/
theorem signedDedekindSum_neg_left (h k : ℤ) :
    signedDedekindSum (-h) k = -signedDedekindSum h k := by
  simp [signedDedekindSum, dedekindSum_neg]

/-- The signed Dedekind sum is odd in its second argument. -/
theorem signedDedekindSum_neg_right (h k : ℤ) :
    signedDedekindSum h (-k) = -signedDedekindSum h k := by
  simp [signedDedekindSum, Int.sign_neg]

/-- **Dedekind sums on a triangle of slopes.**  Let `⟨x, y⟩ = 1` and `⟨a, b⟩ = 1`, and write
`α = ⟨a, y⟩`, `β = ⟨b, y⟩`, `γ = α + β = ⟨a + b, y⟩`.  If these three numbers are not zero, then the
signed Dedekind sums `S(c) = s(⟨x, c⟩, ⟨y, c⟩)` satisfy
`γ S(a + b) = α S(a) + β S(b) + (α sgn (α γ) - β sgn (β γ)) / 4 - (α - β) / 12`.  In particular the
correction is `(α - β) / 6` when `α` and `β` have the same sign. -/
theorem bracket_mul_signedDedekindSum_add {x y a b : ℤ × ℤ} (hxy : bracket x y = 1)
    (hab : bracket a b = 1) (ha : bracket a y ≠ 0) (hb : bracket b y ≠ 0)
    (hc : bracket a y + bracket b y ≠ 0) :
    ((bracket a y : ℚ) + bracket b y) * signedDedekindSum (bracket x (a + b)) (bracket y (a + b)) =
      bracket a y * signedDedekindSum (bracket x a) (bracket y a) +
        bracket b y * signedDedekindSum (bracket x b) (bracket y b) +
        ((bracket a y : ℚ) * Int.sign (bracket a y * (bracket a y + bracket b y)) -
          bracket b y * Int.sign (bracket b y * (bracket a y + bracket b y))) / 4 -
        ((bracket a y : ℚ) - bracket b y) / 12 := by
  set α := bracket a y with hα
  set β := bracket b y with hβ
  have hxa : bracket x b * α + -bracket x a * β = 1 := by
    simp only [hα, hβ, bracket] at *
    linear_combination (a.1 * b.2 - a.2 * b.1) * hxy + hab
  have hya : bracket y a = -α := by simp only [hα, bracket]; ring
  have hyb : bracket y b = -β := by simp only [hβ, bracket]; ring
  have hyc : bracket y (a + b) = -(α + β) := by
    simp only [hα, hβ, bracket, Prod.fst_add, Prod.snd_add]; ring
  have hxc : bracket x (a + b) = bracket x a + bracket x b := by
    simp only [bracket, Prod.fst_add, Prod.snd_add]; ring
  have h1 : signedDedekindSum (bracket x a) (bracket y a) = signedDedekindSum β α := by
    rw [hya, signedDedekindSum_neg_right, ← signedDedekindSum_neg_left]
    exact signedDedekindSum_eq_of_mul_add (m := bracket x b) (by linear_combination hxa)
  have h2 : signedDedekindSum (bracket x b) (bracket y b) = -signedDedekindSum α β := by
    rw [hyb, signedDedekindSum_neg_right]
    exact congrArg _ (signedDedekindSum_eq_of_mul_add (m := -bracket x a)
      (by linear_combination hxa))
  have h3 : signedDedekindSum (bracket x (a + b)) (bracket y (a + b)) =
      -signedDedekindSum α (α + β) := by
    rw [hyc, hxc, signedDedekindSum_neg_right]
    exact congrArg _ (signedDedekindSum_eq_of_mul_add (m := -bracket x a)
      (by linear_combination hxa))
  have h4 : signedDedekindSum (α + β) α = signedDedekindSum β α := by
    simpa [add_comm] using signedDedekindSum_add_mul β 1 α
  have hco : IsCoprime α β := ⟨bracket x b, -bracket x a, hxa⟩
  have r1 := signedDedekindSum_reciprocity ha hb hco
  have r2 := signedDedekindSum_reciprocity ha hc
    (by simpa [add_comm] using IsCoprime.add_mul_left_right hco 1)
  rw [h4] at r2
  rw [h1, h2, h3]
  generalize signedDedekindSum β α = S at r1 r2 ⊢
  have ha' : (α : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hb' : (β : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  have hc' : (α : ℚ) + β ≠ 0 := by exact_mod_cast hc
  have hs : (Int.sign (α * (α + β)) : ℚ) - Int.sign (α * β) + Int.sign (β * (α + β)) = 1 := by
    rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h' <;>
      rcases lt_or_gt_of_ne hc with h'' | h'' <;>
      first
      | omega
      | simp [Int.sign_mul, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h, h', h'']
  push_cast at r1 r2
  generalize signedDedekindSum α β = U at r1 ⊢
  generalize signedDedekindSum α (α + β) = V at r2 ⊢
  generalize ((α * (α + β)).sign : ℚ) = s₁ at hs r2 ⊢
  generalize ((α * β).sign : ℚ) = s₂ at hs r1 ⊢
  generalize ((β * (α + β)).sign : ℚ) = s₃ at hs ⊢
  generalize (α : ℚ) = A at *
  generalize (β : ℚ) = B at *
  have e1 : 12 * U * B + 12 * S * B = A + B * B / A + 1 / A - 3 * s₂ * B := by
    field_simp at r1 ⊢
    linear_combination r1
  have e2 : 12 * V * (A + B) + 12 * S * (A + B) =
      A + (A + B) * (A + B) / A + 1 / A - 3 * s₁ * (A + B) := by
    field_simp at r2 ⊢
    linear_combination r2
  have e3 : (A + B) * (A + B) / A = A + 2 * B + B * B / A := by
    field_simp
    ring
  rw [e3] at e2
  linear_combination (-1 / 12 : ℚ) * e2 + (1 / 12 : ℚ) * e1 + B / 4 * hs

end ComparisonTheorems.Walker
