/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.DiscArc.Cutoff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An increasing height made linear on a middle interval

## Main results

* `SkeinStructure.NullType.plateau_lt_one_of_notMem`: a plateau is one only in the middle.
* `SkeinStructure.NullType.exists_height_linear`: an increasing height changed inside an interval
  so that it is linear in the middle.
-/

open Set Real intervalIntegral
open MeasureTheory (volume)
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Skein.DiscArc

variable {a p q b t : ℝ}

/-- A plateau has values in the unit interval. -/
theorem plateau_mem_Icc : plateau a p q b t ∈ Icc (0 : ℝ) 1 :=
  ⟨plateau_nonneg a p q b t, plateau_le_one a p q b t⟩

/-- A plateau is one only in the middle. -/
theorem plateau_lt_one_of_notMem (hap : a < p) (hqb : q < b) (ht : t < p ∨ q < t) :
    plateau a p q b t < 1 := by
  rcases ht with h | h
  · refine lt_of_le_of_lt (mul_le_of_le_one_right (smoothTransition.nonneg _)
      (smoothTransition.le_one _)) (smoothTransition.lt_one_of_lt_one ?_)
    rw [div_lt_one (by linarith)]
    linarith
  · refine lt_of_le_of_lt (mul_le_of_le_one_left (smoothTransition.nonneg _)
      (smoothTransition.le_one _)) (smoothTransition.lt_one_of_lt_one ?_)
    rw [div_lt_one (by linarith)]
    linarith

/-- An increasing height can be changed between `a₁` and `b₁`, staying increasing, so that it is
linear on `[p, q]`. -/
theorem exists_height_linear {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) {a₁ b₁ : ℝ}
    (hpos : ∀ t ∈ Icc a b, 0 < deriv X t) (h₁ : a < a₁) (h₂ : a₁ < p) (h₃ : p < q)
    (h₄ : q < b₁) (h₅ : b₁ < b) :
    ∃ (Y : ℝ → ℝ) (v : ℝ), 0 < v ∧ ContDiff ℝ ∞ Y ∧ (∀ t ∈ Icc a b, 0 < deriv Y t) ∧
      (∀ t ∈ Icc a b, t ≤ a₁ ∨ b₁ ≤ t → Y t = X t) ∧
      ∀ t ∈ Icc p q, Y t = Y p + v * (t - p) := by
  obtain ⟨hdX, hX'⟩ := contDiff_infty_iff_deriv.1 hX
  set ρ := plateau a₁ p q b₁
  have hρ : ContDiff ℝ ∞ ρ := contDiff_plateau _ _ _ _
  have hab : a < b := by linarith
  have hp : p ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hρp : ρ p = 1 := plateau_of_mem h₂ h₄ le_rfl h₃.le
  have hA : 0 < ∫ t in a..b, ρ t :=
    integral_pos hab hρ.continuous.continuousOn (fun t _ => plateau_mem_Icc.1)
      ⟨p, hp, hρp.symm ▸ one_pos⟩
  have hB : 0 < ∫ t in a..b, ρ t * deriv X t :=
    integral_pos hab (hρ.continuous.mul hX'.continuous).continuousOn
      (fun t ht => mul_nonneg plateau_mem_Icc.1 (hpos t (Ioc_subset_Icc_self ht)).le)
      ⟨p, hp, by rw [hρp, one_mul]; exact hpos p hp⟩
  set v := (∫ t in a..b, ρ t * deriv X t) / ∫ t in a..b, ρ t with hv
  have hv0 : 0 < v := div_pos hB hA
  set g : ℝ → ℝ := fun t => (1 - ρ t) * deriv X t + ρ t * v with hg
  have hgc : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub hρ).mul hX').add (hρ.mul contDiff_const)
  set Y : ℝ → ℝ := fun t => X a + ∫ s in a..t, g s with hY
  have hYd : ∀ t, HasDerivAt Y (g t) t := fun t =>
    ((hgc.continuous.integral_hasStrictDerivAt a t).hasDerivAt).const_add (X a)
  have hYc : ContDiff ℝ ∞ Y := contDiff_infty_iff_deriv.2 ⟨fun t => (hYd t).differentiableAt,
    (funext fun t => (hYd t).deriv : deriv Y = g).symm ▸ hgc⟩
  have hint : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y =>
    hgc.continuous.intervalIntegrable x y
  have hsub : ∀ x y, Y y - Y x = ∫ s in x..y, g s := fun x y => by
    simp only [hY, add_sub_add_left_eq_sub]
    rw [integral_interval_sub_left (hint _ _) (hint _ _)]
  have hXint : ∀ x y : ℝ, ∫ s in x..y, deriv X s = X y - X x := fun x y =>
    integral_deriv_eq_sub (fun t _ => hdX t) (hX'.continuous.intervalIntegrable x y)
  have hflat : ∀ x y, x ≤ y → (y ≤ a₁ ∨ b₁ ≤ x) → Y y - Y x = X y - X x := by
    intro x y hxy h
    rw [hsub, ← hXint]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hxy] at hs
    have : ρ s = 0 :=
      h.elim (fun h => plateau_of_le h₂ (hs.2.trans h)) fun h => plateau_of_ge h₄ (h.trans hs.1)
    simp [hg, this]
  have htot : Y b = X b := by
    have e : g = fun t => deriv X t - (ρ t * deriv X t - v * ρ t) := by
      funext t; simp only [hg]; ring
    have h1 : IntervalIntegrable (fun t => ρ t * deriv X t) volume a b :=
      (hρ.continuous.mul hX'.continuous).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun t => v * ρ t) volume a b :=
      (continuous_const.mul hρ.continuous).intervalIntegrable a b
    simp only [hY, e]
    rw [integral_sub (hX'.continuous.intervalIntegrable a b) (h1.sub h2), integral_sub h1 h2,
      integral_const_mul, hXint, hv, div_mul_cancel₀ _ hA.ne']
    ring
  refine ⟨Y, v, hv0, hYc, fun t ht => ?_, fun t ht h => ?_, fun t ht => ?_⟩
  · rw [(hYd t).deriv]
    exact (convex_Ioi (0 : ℝ)) (hpos t ht) hv0 (sub_nonneg.2 plateau_mem_Icc.2)
      plateau_mem_Icc.1 (by ring)
  · rcases h with h | h
    · have := hflat a t ht.1 (.inl h)
      have hYa : Y a = X a := by simp [hY]
      linarith
    · have := hflat t b ht.2 (.inr h)
      linarith
  · rw [← sub_eq_iff_eq_add', hsub]
    rw [integral_congr (g := fun _ => v) fun s hs => ?_, integral_const, smul_eq_mul, mul_comm]
    rw [uIcc_of_le ht.1] at hs
    simp [hg, ρ, plateau_of_mem h₂ h₄ hs.1 (hs.2.trans ht.2)]

end SkeinStructure.NullType

end
