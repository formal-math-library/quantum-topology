/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Changes of speed

A smooth function with positive derivative which has prescribed constant speeds near the two ends
of the unit interval: `Skein.PieceLink.exists_reparam`.  It is used to run the pieces of a system
of pieces through at equal speeds near their mated ends.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace PieceLink

/-- A blend of two functions which grow at least at the rate `c`, by a monotone cutoff which
changes only where the second function is at least the first, grows at least at the rate `c`. -/
theorem le_blend_sub {f₀ f₁ S : ℝ → ℝ} {c a b : ℝ}
    (hf₀ : ∀ x y, x ≤ y → c * (y - x) ≤ f₀ y - f₀ x)
    (hf₁ : ∀ x y, x ≤ y → c * (y - x) ≤ f₁ y - f₁ x) (hS : Monotone S) (hS0 : ∀ x, 0 ≤ S x)
    (hS1 : ∀ x, S x ≤ 1) (hSa : ∀ x, x ≤ a → S x = 0) (hSb : ∀ x, b ≤ x → S x = 1)
    (hab : a ≤ b) (hle : ∀ z ∈ Icc a b, f₀ z ≤ f₁ z) {x y : ℝ} (hxy : x ≤ y) :
    c * (y - x) ≤ ((1 - S y) * f₀ y + S y * f₁ y) - ((1 - S x) * f₀ x + S x * f₁ x) := by
  have h1 : 0 ≤ (1 - S y) * (f₀ y - f₀ x - c * (y - x)) :=
    mul_nonneg (by linarith [hS1 y]) (by linarith [hf₀ x y hxy])
  have h2 : 0 ≤ S x * (f₁ y - f₁ x - c * (y - x)) :=
    mul_nonneg (hS0 x) (by linarith [hf₁ x y hxy])
  have h3 : 0 ≤ (S y - S x) * (f₁ y - f₀ x - c * (y - x)) := by
    rcases (hS hxy).eq_or_lt with h | h
    · rw [h, sub_self, zero_mul]
    · have hxb : x < b := by
        by_contra hx
        rw [not_lt] at hx
        linarith [hSb x hx, hS1 y]
      have hya : a < y := by
        by_contra hy
        rw [not_lt] at hy
        linarith [hSa y hy, hS0 x]
      have hz : max x a ∈ Icc a b := ⟨le_max_right _ _, max_le hxb.le hab⟩
      have hxz : x ≤ max x a := le_max_left _ _
      have hzy : max x a ≤ y := max_le hxy hya.le
      have h4 := hle _ hz
      have h5 := hf₀ x _ hxz
      have h6 := hf₁ _ y hzy
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- A smooth function which grows at least at the positive rate `c` has positive derivative. -/
theorem deriv_pos_of_le_sub {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ContDiff ℝ ∞ f)
    (h : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x) (x : ℝ) : 0 < deriv f x := by
  have hmono : Monotone fun x => f x - c * x := fun x y hxy => by
    have := h x y hxy
    show f x - c * x ≤ f y - c * y
    linarith
  have hd : HasDerivAt (fun x => f x - c * x) (deriv f x - c) x := by
    have h1 : HasDerivAt f (deriv f x) x :=
      ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => c * x) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact h1.sub h2
  have h2 := hmono.deriv_nonneg (x := x)
  rw [hd.deriv] at h2
  linarith

/-- The smooth step from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
private def step (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (b - a))

private theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private theorem monotone_step {a b : ℝ} (hab : a < b) : Monotone (step a b) := fun x y hxy =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hab).le)

private theorem step_nonneg (a b x : ℝ) : 0 ≤ step a b x :=
  Real.smoothTransition.nonneg _

private theorem step_le_one (a b x : ℝ) : step a b x ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem step_of_le {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : step a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le)

private theorem step_of_ge {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : step a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

/-- **Change of speed.**  For any two positive speeds there is a smooth function with positive
derivative which is `x ↦ l₀ x` near `0` and before, and `x ↦ 1 - l₁ (1 - x)` near `1` and after;
it is the identity if both speeds are `1`. -/
theorem exists_reparam {l₀ l₁ : ℝ} (h₀ : 0 < l₀) (h₁ : 0 < l₁) :
    ∃ (ε : ℝ) (τ : ℝ → ℝ), 0 < ε ∧ ε ≤ 1 / 2 ∧ ContDiff ℝ ∞ τ ∧ (∀ x, 0 < deriv τ x) ∧
      (∀ x, x ≤ ε → τ x = l₀ * x) ∧ (∀ x, 1 - ε ≤ x → τ x = 1 - l₁ * (1 - x)) ∧
      (l₀ = 1 → l₁ = 1 → ∀ x, τ x = x) := by
  by_cases h11 : l₀ = 1 ∧ l₁ = 1
  · obtain ⟨rfl, rfl⟩ := h11
    refine ⟨1 / 2, fun x => x, by norm_num, le_rfl, contDiff_id, fun x => ?_, fun x _ => ?_,
      fun x _ => ?_, fun _ _ x => rfl⟩
    · simp
    · simp
    · ring
  · set b : ℝ := 1 / (4 * (l₀ + 1)) with hb
    set b' : ℝ := 1 / (4 * (l₁ + 1)) with hb'
    have hbpos : 0 < b := by positivity
    have hb'pos : 0 < b' := by positivity
    have hb4 : b < 1 / 4 := by
      rw [hb, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hb'4 : b' < 1 / 4 := by
      rw [hb', div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hbl : b * (l₀ + 1) = 1 / 4 := by
      rw [hb]
      field_simp
    have hb'l : b' * (l₁ + 1) = 1 / 4 := by
      rw [hb']
      field_simp
    set c : ℝ := min l₀ (min (1 / 2) l₁) with hc
    have hcpos : 0 < c := lt_min h₀ (lt_min (by norm_num) h₁)
    have hc0 : c ≤ l₀ := min_le_left _ _
    have hc2 : c ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc1 : c ≤ l₁ := (min_le_right _ _).trans (min_le_right _ _)
    set S₁ : ℝ → ℝ := step (b / 2) b with hS₁
    set S₂ : ℝ → ℝ := step (1 - b') (1 - b' / 2) with hS₂
    have hab₁ : b / 2 < b := by linarith
    have hab₂ : 1 - b' < 1 - b' / 2 := by linarith
    set f₁ : ℝ → ℝ := fun x => (1 - S₁ x) * (l₀ * x) + S₁ x * (1 / 4 + x / 2) with hf₁
    set τ : ℝ → ℝ := fun x => (1 - S₂ x) * f₁ x + S₂ x * (1 - l₁ * (1 - x)) with hτ
    have hg₁ : ∀ x y, x ≤ y → c * (y - x) ≤ f₁ y - f₁ x := by
      intro x y hxy
      refine le_blend_sub (f₀ := fun x => l₀ * x) (f₁ := fun x => 1 / 4 + x / 2) (S := S₁)
        (a := b / 2) (b := b) (fun x y hxy => ?_) (fun x y hxy => ?_)
        (monotone_step hab₁) (step_nonneg _ _) (step_le_one _ _) (fun x => step_of_le hab₁)
        (fun x => step_of_ge hab₁) hab₁.le (fun z hz => ?_) hxy
      · nlinarith
      · nlinarith
      · have h1 : z * (l₀ + 1) ≤ 1 / 4 := by
          rw [← hbl]
          exact mul_le_mul_of_nonneg_right hz.2 (by linarith)
        nlinarith [hz.1]
    have hg : ∀ x y, x ≤ y → c * (y - x) ≤ τ y - τ x := by
      intro x y hxy
      refine le_blend_sub (f₀ := f₁) (f₁ := fun x => 1 - l₁ * (1 - x)) (S := S₂)
        (a := 1 - b') (b := 1 - b' / 2) hg₁ (fun x y hxy => ?_)
        (monotone_step hab₂) (step_nonneg _ _) (step_le_one _ _) (fun x => step_of_le hab₂)
        (fun x => step_of_ge hab₂) hab₂.le (fun z hz => ?_) hxy
      · nlinarith
      · have hS : S₁ z = 1 := step_of_ge hab₁ (by linarith [hz.1])
        have h1 : (1 - z) * (l₁ + 1) ≤ 1 / 4 := by
          rw [← hb'l]
          exact mul_le_mul_of_nonneg_right (by linarith [hz.1]) (by linarith)
        show (1 - S₁ z) * (l₀ * z) + S₁ z * (1 / 4 + z / 2) ≤ 1 - l₁ * (1 - z)
        rw [hS]
        nlinarith [hz.2]
    have hsm : ContDiff ℝ ∞ τ := by
      have hs₁ : ContDiff ℝ ∞ S₁ := contDiff_step _ _
      have hs₂ : ContDiff ℝ ∞ S₂ := contDiff_step _ _
      have hf : ContDiff ℝ ∞ f₁ :=
        ((contDiff_const.sub hs₁).mul (contDiff_const.mul contDiff_id)).add
          (hs₁.mul (contDiff_const.add (contDiff_id.div_const 2)))
      exact ((contDiff_const.sub hs₂).mul hf).add
        (hs₂.mul (contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id))))
    refine ⟨min (b / 2) (b' / 2), τ, lt_min (by linarith) (by linarith),
      (min_le_left _ _).trans (by linarith), hsm, deriv_pos_of_le_sub hcpos hsm hg,
      fun x hx => ?_, fun x hx => ?_, fun h h' => (h11 ⟨h, h'⟩).elim⟩
    · have hx1 : x ≤ b / 2 := hx.trans (min_le_left _ _)
      have hs1 : S₁ x = 0 := step_of_le hab₁ hx1
      have hs2 : S₂ x = 0 := step_of_le hab₂ (by linarith)
      show (1 - S₂ x) * ((1 - S₁ x) * (l₀ * x) + S₁ x * (1 / 4 + x / 2)) +
        S₂ x * (1 - l₁ * (1 - x)) = l₀ * x
      rw [hs1, hs2]
      ring
    · have hx1 : 1 - b' / 2 ≤ x := by
        have := min_le_right (b / 2) (b' / 2)
        linarith
      have hs2 : S₂ x = 1 := step_of_ge hab₂ hx1
      show (1 - S₂ x) * ((1 - S₁ x) * (l₀ * x) + S₁ x * (1 / 4 + x / 2)) +
        S₂ x * (1 - l₁ * (1 - x)) = 1 - l₁ * (1 - x)
      rw [hs2]
      ring

end PieceLink

end Skein
