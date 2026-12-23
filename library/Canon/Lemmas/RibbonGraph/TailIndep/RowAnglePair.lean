import Canon.Lemmas.RibbonGraph.TailIndep.RuledSqueeze
import Canon.Lemmas.RibbonGraph.TailIndep.RowAngleInterval

/-!
# Angles of two rows that agree outside an interval

Two smooth rows of plane vectors without zeros up to a height `z₁` that agree outside an
interval `(m', z₀)` have smooth angle functions that agree up to the height `m'` and differ by
a whole number of full turns from the height `z₀` to the height `z₁`.

## Main results

* `RibbonGraphB.exists_rowAngle_pair`: the two angle functions and the number of full turns.
-/

open Set
open scoped ContDiff

namespace RibbonGraphB

/-- **Angles of two rows that agree outside an interval.** Two smooth rows of plane vectors
without zeros on `[0, z₁]` that agree outside the interval `(m', z₀)`, where
`0 ≤ m' ≤ z₀ ≤ z₁`, have smooth angle functions on `[0, z₁]` that agree on `[0, m']` and
differ by a whole number `k` of full turns on `[z₀, z₁]`. -/
theorem exists_rowAngle_pair {w w₁ : ℝ → ℝ × ℝ} (hw : ContDiff ℝ ∞ w) (hw₁ : ContDiff ℝ ∞ w₁)
    {m' z₀ z₁ : ℝ} (hm' : 0 ≤ m') (hmz : m' ≤ z₀) (hz₀ : z₀ ≤ z₁)
    (hne : ∀ z ∈ Icc 0 z₁, w z ≠ 0) (hne₁ : ∀ z ∈ Icc 0 z₁, w₁ z ≠ 0)
    (hmid : ∀ z, z ∉ Ioo m' z₀ → w₁ z = w z) :
    ∃ (θ θ₁ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ₁ ∧
      (∀ z ∈ Icc 0 z₁, w z = (rowLength w z * Real.cos (θ z), rowLength w z * Real.sin (θ z))) ∧
      (∀ z ∈ Icc 0 z₁,
        w₁ z = (rowLength w₁ z * Real.cos (θ₁ z), rowLength w₁ z * Real.sin (θ₁ z))) ∧
      (∀ z ∈ Icc 0 m', θ₁ z = θ z) ∧ ∀ z ∈ Icc z₀ z₁, θ₁ z = θ z + k * (2 * Real.pi) := by
  have h0z : (0 : ℝ) ≤ z₁ := hm'.trans (hmz.trans hz₀)
  obtain ⟨θ, hθ, hθw⟩ := exists_contDiff_rowAngle_of_Icc hw h0z hne
  obtain ⟨ψ, hψ, hψw⟩ := exists_contDiff_rowAngle_of_Icc hw₁ h0z hne₁
  have hpos : ∀ z ∈ Icc 0 z₁, rowLength w z ≠ 0 := fun z hz =>
    (Real.sqrt_pos.2 (sq_add_sq_pos_of_ne_zero (hne z hz))).ne'
  have hlen : ∀ z, w₁ z = w z → rowLength w₁ z = rowLength w z := fun z h => by
    unfold rowLength
    rw [h]
  -- the two angles at a height where the rows agree differ by full turns
  have hturn : ∀ z ∈ Icc 0 z₁, w₁ z = w z → ∃ j : ℤ, ψ z - θ z = 2 * Real.pi * j := by
    intro z hz h
    have h1 := hψw z hz
    rw [h, hθw z hz, hlen z h] at h1
    exact exists_int_of_polar_eq (hpos z hz) h1.symm
  have hz0 : (0 : ℝ) ∈ Icc 0 z₁ := ⟨le_rfl, h0z⟩
  have hz1 : z₁ ∈ Icc (0 : ℝ) z₁ := ⟨h0z, le_rfl⟩
  obtain ⟨j, hj⟩ := hturn 0 hz0 (hmid 0 fun h => absurd h.1 (not_lt.2 hm'))
  obtain ⟨k', hk'⟩ := hturn z₁ hz1 (hmid z₁ fun h => absurd h.2 (not_lt.2 hz₀))
  -- the second angle, corrected to start where the first starts
  have hθ₁w : ∀ z ∈ Icc 0 z₁, w₁ z = (rowLength w₁ z * Real.cos (ψ z - j * (2 * Real.pi)),
      rowLength w₁ z * Real.sin (ψ z - j * (2 * Real.pi))) := fun z hz => by
    rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    exact hψw z hz
  refine ⟨θ, fun z => ψ z - j * (2 * Real.pi), k' - j, hθ, hψ.sub contDiff_const, hθw, hθ₁w,
    fun z hz => ?_, fun z hz => ?_⟩
  · -- below `m'` the rows agree, and the angles agree at `0`
    have hsub : Icc 0 z ⊆ Icc 0 z₁ := Icc_subset_Icc_right (hz.2.trans (hmz.trans hz₀))
    refine ((angle_eq_iff_of_eqOn (w₀ := w₁) (w₁ := w) (θ₀ := fun z => ψ z - j * (2 * Real.pi))
      (θ₁ := θ) hz.1 ((hψ.sub contDiff_const).continuous.continuousOn) hθ.continuous.continuousOn
      (fun t ht => hθ₁w t (hsub ht)) (fun t ht => hθw t (hsub ht))
      (fun t ht => hne₁ t (hsub ht))
      (fun t ht => hmid t fun h => absurd h.1 (not_lt.2 (ht.2.trans hz.2)))).1 ?_)
    show ψ 0 - j * (2 * Real.pi) = θ 0
    linarith
  · -- from `z₀` the rows agree, and the angles differ by `k' - j` full turns at `z₁`
    have hsub : Icc z z₁ ⊆ Icc 0 z₁ := Icc_subset_Icc_left (hm'.trans (hmz.trans hz.1))
    have hθk : ∀ t ∈ Icc z z₁, w t = (rowLength w t *
        Real.cos (θ t + ((k' - j : ℤ) : ℝ) * (2 * Real.pi)),
        rowLength w t * Real.sin (θ t + ((k' - j : ℤ) : ℝ) * (2 * Real.pi))) := fun t ht => by
      rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact hθw t (hsub ht)
    refine ((angle_eq_iff_of_eqOn (w₀ := w₁) (w₁ := w) (θ₀ := fun z => ψ z - j * (2 * Real.pi))
      (θ₁ := fun t => θ t + ((k' - j : ℤ) : ℝ) * (2 * Real.pi)) hz.2
      ((hψ.sub contDiff_const).continuous.continuousOn)
      ((hθ.add contDiff_const).continuous.continuousOn)
      (fun t ht => hθ₁w t (hsub ht)) hθk (fun t ht => hne₁ t (hsub ht))
      (fun t ht => hmid t fun h => absurd h.2 (not_lt.2 (hz.1.trans ht.1)))).2 ?_)
    show ψ z₁ - j * (2 * Real.pi) = θ z₁ + ((k' - j : ℤ) : ℝ) * (2 * Real.pi)
    push_cast
    linarith

end RibbonGraphB
