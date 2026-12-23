/-
Closed curves through the two strands of the standard crossing are standard at the crossing.
-/
import Canon.Lemmas.Skein.Homotopy.StandardCrossing

/-!
# A crossing from two strands

A family of closed curves is standard at a crossing in a chart `φ : ℝ³ → M`
(`Skein.Homotopy.IsCrossing`) as soon as two of the curves run along the two strands of the
standard crossing on two parameter windows and nothing else of the curves lies in the image of
the cube `|x|, |y|, |z| ≤ 4`: the two curves through the strands stay out of it for the rest of
their periods, and the other curves altogether.  This is the form in which a crossing is
produced from curves given by approximation, where the rest of each curve is only controlled by
a compact-open condition.

## Main results

* `Skein.Homotopy.exists_int_sub_mem_Ico`: a parameter of a curve of period one may be moved
  by an integer into a given half-open interval of length one.
* `Skein.Homotopy.isCrossing_of_strands`: a crossing from two strands.
-/

open Set Function

noncomputable section

namespace Skein.Homotopy

variable {M : Type*}

/-- A parameter of a curve of period one may be moved by an integer into any half-open interval
of length one, without changing the point of the curve. -/
theorem exists_int_sub_mem_Ico {c : ℝ → M} (hper : ∀ s, c (s + 1) = c s) (a s : ℝ) :
    ∃ k : ℤ, s - k ∈ Ico a (a + 1) ∧ c (s - k) = c s := by
  refine ⟨⌊s - a⌋, ⟨by linarith [Int.floor_le (s - a)],
    by linarith [Int.lt_floor_add_one (s - a)]⟩, ?_⟩
  have hp : Function.Periodic c 1 := hper
  have h := hp.int_mul ⌊s - a⌋ (s - ⌊s - a⌋)
  rw [mul_one, sub_add_cancel] at h
  exact h.symm

/-- **A crossing from two strands.**  Let `c` be a family of curves of period one and
`φ : ℝ³ → M` an injective map.  Suppose that the curve `c i₁`, at the parameters within `w₁` of
`t₁` and read with the speed `c₁`, is the upper strand `x ↦ φ (x, 0, hill x)` of the standard
crossing, and that the curve `c i₂`, within `w₂` of `t₂` and with the speed `c₂`, is the lower
strand `y ↦ φ (0, y, -hill y)`, where the windows are long enough to contain the parts
`|x| ≤ 4` and `|y| ≤ 4` of the strands.  If for the rest of a period these two curves do not
meet the image of the cube `|x|, |y|, |z| ≤ 4`, and the other curves do not meet it at all, then
the family is standard at a crossing in `φ`. -/
theorem isCrossing_of_strands {n : ℕ} {c : Fin n → ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφi : Injective φ) (hper : ∀ i s, c i (s + 1) = c i s) {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {w₁ w₂ : ℝ} (hw₁ : 4 * |c₁| ≤ w₁) (hw₂ : 4 * |c₂| ≤ w₂)
    (hover : ∀ s, |s - t₁| ≤ w₁ → c i₁ s = φ !₂[(s - t₁) / c₁, 0, hill ((s - t₁) / c₁)])
    (hunder : ∀ s, |s - t₂| ≤ w₂ → c i₂ s = φ !₂[0, (s - t₂) / c₂, -hill ((s - t₂) / c₂)])
    (hout₁ : ∀ s ∈ Icc (t₁ + w₁) (t₁ + 1 - w₁), ∀ q : EuclideanSpace ℝ (Fin 3),
      (∀ k, |q k| ≤ 4) → c i₁ s ≠ φ q)
    (hout₂ : ∀ s ∈ Icc (t₂ + w₂) (t₂ + 1 - w₂), ∀ q : EuclideanSpace ℝ (Fin 3),
      (∀ k, |q k| ≤ 4) → c i₂ s ≠ φ q)
    (hrest : ∀ j, j ≠ i₁ → j ≠ i₂ → ∀ s (q : EuclideanSpace ℝ (Fin 3)),
      (∀ k, |q k| ≤ 4) → c j s ≠ φ q) :
    IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂ := by
  refine ⟨hc₁, hc₂, fun x hx => ?_, fun y hy => ?_, fun i s q hq hs => ?_⟩
  · have h1 : |t₁ + c₁ * x - t₁| ≤ w₁ := by
      rw [add_sub_cancel_left, abs_mul]
      have : |x| ≤ 4 := abs_le.2 hx
      nlinarith [abs_nonneg c₁]
    rw [hover _ h1, add_sub_cancel_left, mul_div_cancel_left₀ x hc₁]
  · have h1 : |t₂ + c₂ * y - t₂| ≤ w₂ := by
      rw [add_sub_cancel_left, abs_mul]
      have : |y| ≤ 4 := abs_le.2 hy
      nlinarith [abs_nonneg c₂]
    rw [hunder _ h1, add_sub_cancel_left, mul_div_cancel_left₀ y hc₂]
  · by_cases hi₁ : i = i₁
    · subst hi₁
      obtain ⟨k, hk, hck⟩ := exists_int_sub_mem_Ico (hper i) (t₁ - w₁) s
      refine Or.inl ?_
      by_cases hcase : s - k ≤ t₁ + w₁
      · have h1 := hover (s - k) (abs_le.2 ⟨by linarith [hk.1], by linarith⟩)
        rw [hck, hs] at h1
        rw [hφi h1]
        simp
      · exact absurd (hck.trans hs)
          (hout₁ (s - k) ⟨by linarith, by linarith [hk.2]⟩ q hq)
    · by_cases hi₂ : i = i₂
      · subst hi₂
        obtain ⟨k, hk, hck⟩ := exists_int_sub_mem_Ico (hper i) (t₂ - w₂) s
        refine Or.inr ?_
        by_cases hcase : s - k ≤ t₂ + w₂
        · have h1 := hunder (s - k) (abs_le.2 ⟨by linarith [hk.1], by linarith⟩)
          rw [hck, hs] at h1
          rw [hφi h1]
          simp
        · exact absurd (hck.trans hs)
            (hout₂ (s - k) ⟨by linarith, by linarith [hk.2]⟩ q hq)
      · exact absurd hs (hrest i hi₁ hi₂ s q hq)

end Skein.Homotopy
