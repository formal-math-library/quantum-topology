/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AffineGerm
import Canon.Lemmas.QuantumTrace.Unique.Diagram

/-!
# The heights of a diagram changed along a window

A window of a curve of a diagram is the set of its parameters `s₀ + ℓ x`, `d - 3 ≤ x ≤ d + 3`,
with `6 ℓ < 1`.  A smooth function `b` of the coordinate `x` which vanishes for `2 ≤ |x - d|` can
be added to the height of the curve along the window: for a closed curve the function is
implanted with the period `1`.  This is the change of the heights when a curl, which has a hill
over its double point, is put into a diagram (`Canon/Lemmas/QuantumTrace/Unique/DiagramCurl.lean`).

## Main results

* `Skein.exists_contDiff_periodic_window`: the implant of `b` with the period `1`.
* `Skein.exists_heights_add_window`: the new heights of the curves of a diagram.
-/

open scoped ContDiff
open Set

namespace Skein

open KRel

/-- **A bump implanted with the period `1`.**  A smooth function `b` which vanishes outside the
interval `(d - 2, d + 2)` is implanted at the scale `ℓ`, `6 ℓ < 1`, about the parameter `s₀`:
there is a smooth function of period `1` which is `b x` at the parameter `s₀ + ℓ x` of the window
`d - 3 ≤ x ≤ d + 3` and vanishes at the parameters which are not translates of parameters of the
window by integers. -/
theorem exists_contDiff_periodic_window {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {s₀ ℓ d : ℝ}
    (hℓ : 0 < ℓ) (hℓ6 : ℓ * 6 < 1) (h0 : ∀ x, 2 ≤ |x - d| → b x = 0) :
    ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧ (∀ s, B (s + 1) = B s) ∧
      (∀ x ∈ Icc (d - 3) (d + 3), B (s₀ + ℓ * x) = b x) ∧
      ∀ s, (¬∃ x ∈ Icc (d - 3) (d + 3), ∃ z : ℤ, s = s₀ + ℓ * x + z) → B s = 0 := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  obtain ⟨D, hD, hDper, hDeq⟩ := KRel.exists_periodic_one_eq_window
    (D₀ := fun q : ℝ × ℝ => b ((q.1 - s₀) / ℓ)) (s₀ := s₀ + ℓ * d) (r := ℓ * 2)
    (hb.comp ((contDiff_fst.sub contDiff_const).div_const _)) (by linarith)
    (fun s _ hs => h0 _ (by
      have e : (s - s₀) / ℓ - d = (s - (s₀ + ℓ * d)) / ℓ := by
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hℓ, le_div_iff₀ hℓ]
      linarith))
  have hper : Function.Periodic (fun s => D (s, 0)) 1 := fun s => hDper s 0
  refine ⟨fun s => D (s, 0), hD.comp (contDiff_id.prodMk contDiff_const), hper,
    fun x hx => ?_, fun s hs => ?_⟩
  · have h1 : |s₀ + ℓ * x - (s₀ + ℓ * d)| ≤ 1 / 2 := by
      have e : s₀ + ℓ * x - (s₀ + ℓ * d) = ℓ * (x - d) := by ring
      rw [e, abs_mul, abs_of_pos hℓ]
      have h3 : |x - d| ≤ 3 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      nlinarith
    show D (s₀ + ℓ * x, 0) = b x
    rw [hDeq _ 0 h1]
    show b ((s₀ + ℓ * x - s₀) / ℓ) = b x
    congr 1
    field_simp
    ring
  · -- a translate of `s` by an integer at distance at most `1 / 2` from the centre
    obtain ⟨z, hz⟩ : ∃ z : ℤ, |s - z - (s₀ + ℓ * d)| ≤ 1 / 2 := by
      refine ⟨round (s - (s₀ + ℓ * d)), ?_⟩
      have e : s - round (s - (s₀ + ℓ * d)) - (s₀ + ℓ * d) =
          s - (s₀ + ℓ * d) - round (s - (s₀ + ℓ * d)) := by ring
      rw [e]
      exact abs_sub_round _
    have hsz : D (s, 0) = D (s - z, 0) := by
      have := hper.sub_int_mul_eq z (x := s)
      simpa using this.symm
    show D (s, 0) = 0
    rw [hsz, hDeq _ 0 hz]
    show b ((s - z - s₀) / ℓ) = 0
    apply h0
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    refine hs ⟨(s - z - s₀) / ℓ, ⟨by linarith [hlt.1], by linarith [hlt.2]⟩, z, ?_⟩
    field_simp
    ring

variable {n m : ℕ}

/-- **New heights along a window.**  The heights of the curves of a diagram are changed along a
window of the curve `k₀`, of chart length `6` at the scale `ℓ` about the parameter `s₀`, by a
smooth function `b` of the chart coordinate which vanishes outside `(d - 2, d + 2)`: the new
heights are smooth, of period `1` on the closed curves, the old ones plus `b x` at the parameter
`s₀ + ℓ x` of the window, and the old ones at the parameters which are not points of the
window. -/
theorem exists_heights_add_window {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ}
    (hηc : ∀ i, ContDiff ℝ ∞ (ηc i)) (hper : ∀ i τ, ηc i (τ + 1) = ηc i τ)
    (hηa : ∀ j, ContDiff ℝ ∞ (ηa j)) (k₀ : Fin n ⊕ Fin m) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    {s₀ ℓ d : ℝ} (hℓ : 0 < ℓ) (hℓ6 : ℓ * 6 < 1) (h0 : ∀ x, 2 ≤ |x - d| → b x = 0) :
    ∃ (ηc' : Fin n → ℝ → ℝ) (ηa' : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (ηc' i)) ∧
      (∀ i τ, ηc' i (τ + 1) = ηc' i τ) ∧ (∀ j, ContDiff ℝ ∞ (ηa' j)) ∧
      (∀ x ∈ Icc (d - 3) (d + 3), diagramHeight ηc' ηa' k₀ (s₀ + ℓ * x) =
        diagramHeight ηc ηa k₀ (s₀ + ℓ * x) + b x) ∧
      ∀ k s, (¬∃ x ∈ Icc (d - 3) (d + 3), SameParam k k₀ s (s₀ + ℓ * x)) →
        diagramHeight ηc' ηa' k s = diagramHeight ηc ηa k s := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  rcases k₀ with i₀ | j₀
  · obtain ⟨B, hB, hBper, hBwin, hBoff⟩ := exists_contDiff_periodic_window hb (s₀ := s₀) hℓ hℓ6 h0
    refine ⟨Function.update ηc i₀ fun τ => ηc i₀ τ + B τ, ηa, fun i => ?_, fun i τ => ?_, hηa,
      fun x hx => ?_, fun k s hs => ?_⟩
    · rcases eq_or_ne i i₀ with rfl | hi
      · rw [Function.update_self]
        exact (hηc i).add hB
      · rw [Function.update_of_ne hi]
        exact hηc i
    · rcases eq_or_ne i i₀ with rfl | hi
      · simp only [Function.update_self]
        rw [hper, hBper]
      · simp only [Function.update_of_ne hi]
        exact hper i τ
    · simp only [diagramHeight, Sum.elim_inl, Function.update_self]
      rw [hBwin x hx]
    · rcases k with i | j
      · rcases eq_or_ne i i₀ with rfl | hi
        · simp only [diagramHeight, Sum.elim_inl, Function.update_self]
          rw [hBoff s, add_zero]
          rintro ⟨x, hx, z, hz⟩
          refine hs ⟨x, hx, rfl, Or.inr ⟨rfl, -z, ?_⟩⟩
          rw [hz]
          push_cast
          ring
        · simp only [diagramHeight, Sum.elim_inl, Function.update_of_ne hi]
      · simp only [diagramHeight, Sum.elim_inr]
  · refine ⟨ηc, Function.update ηa j₀ fun τ => ηa j₀ τ + b ((τ - s₀) / ℓ), hηc, hper,
      fun j => ?_, fun x hx => ?_, fun k s hs => ?_⟩
    · rcases eq_or_ne j j₀ with rfl | hj
      · rw [Function.update_self]
        exact (hηa j).add (hb.comp ((contDiff_id.sub contDiff_const).div_const _))
      · rw [Function.update_of_ne hj]
        exact hηa j
    · simp only [diagramHeight, Sum.elim_inr, Function.update_self]
      congr 2
      field_simp
      ring
    · rcases k with i | j
      · simp only [diagramHeight, Sum.elim_inl]
      · rcases eq_or_ne j j₀ with rfl | hj
        · simp only [diagramHeight, Sum.elim_inr, Function.update_self]
          rw [h0, add_zero]
          by_contra hlt
          rw [not_le, abs_lt] at hlt
          refine hs ⟨(s - s₀) / ℓ, ⟨by linarith [hlt.1], by linarith [hlt.2]⟩, rfl, Or.inl ?_⟩
          field_simp
          ring
        · simp only [diagramHeight, Sum.elim_inr, Function.update_of_ne hj]

end Skein
