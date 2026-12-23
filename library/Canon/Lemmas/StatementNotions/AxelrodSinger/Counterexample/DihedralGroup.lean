/-
The binary dihedral groups of unit quaternions.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Turn

/-!
# Binary dihedral groups

The group of the unit quaternions `e^{iθ}` and `e^{iθ} j` with `θ` a multiple of `π / (2 l)`.

## Main definitions

* `StatementNotions.Berger.unitJ`: the unit quaternion `j`.
* `StatementNotions.Berger.dihedral`: the group.

## Main results

* `StatementNotions.Berger.finite_dihedral`: the group is finite.
* `StatementNotions.Berger.existsUnique_mul_inv_mem_dihedral_one`: its cosets by the subgroup with
  eight elements.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set
open scoped Quaternion Real

noncomputable section

namespace StatementNotions.Berger

/-- The unit quaternion `j`. -/
def unitJ : S3 :=
  ⟨imag (EuclideanSpace.single 1 1), by
    rw [mem_sphere_zero_iff_norm, norm_imag, PiLp.norm_single, norm_one]⟩

theorem coe_unitJ : (unitJ : ℍ[ℝ]) = imag (EuclideanSpace.single 1 1) := rfl

/-- The square of `j` is `-1`. -/
theorem unitJ_mul_unitJ : unitJ * unitJ = circle π := Subtype.ext (by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_circle, coe_unitJ])

/-- Conjugation by `j` inverts the circle. -/
theorem unitJ_mul_circle (θ : ℝ) : unitJ * circle θ = circle (-θ) * unitJ := Subtype.ext (by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_circle, coe_unitJ])

theorem circle_neg (θ : ℝ) : circle (-θ) = (circle θ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← circle_add, neg_add_cancel, circle_zero]

/-- Two numbers have the same point on the circle exactly if they differ by a multiple of
`2 π`. -/
theorem circle_eq_circle_iff {θ η : ℝ} : circle θ = circle η ↔ ∃ n : ℤ, θ = η + n * (2 * π) := by
  constructor
  · intro h
    have hre : Real.cos θ = Real.cos η := by
      simpa [coe_circle] using congrArg (fun q : S3 => (q : ℍ[ℝ]).re) h
    have him : Real.sin θ = Real.sin η := by
      simpa [coe_circle] using congrArg (fun q : S3 => (q : ℍ[ℝ]).imI) h
    have h1 : Real.cos (θ - η) = 1 := by
      rw [Real.cos_sub, hre, him, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    refine Subtype.ext ?_
    rw [coe_circle, coe_circle, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- No point of the circle is one of the circle times `j`. -/
theorem circle_ne_circle_mul_unitJ (θ η : ℝ) : circle θ ≠ circle η * unitJ := by
  intro h
  have h1 : (0 : ℝ) = Real.cos η := by
    simpa [coe_circle, coe_unitJ] using congrArg (fun q : S3 => (q : ℍ[ℝ]).imJ) h
  have h2 : (0 : ℝ) = Real.sin η := by
    simpa [coe_circle, coe_unitJ] using congrArg (fun q : S3 => (q : ℍ[ℝ]).imK) h
  have h3 := Real.cos_sq_add_sin_sq η
  rw [← h1, ← h2] at h3
  norm_num at h3

/-- **The binary dihedral group** of the quaternions `e^{iθ}` and `e^{iθ} j` with `θ` a multiple of
`π / (2 l)`. -/
def dihedral (l : ℕ) : Subgroup S3 where
  carrier := {γ | ∃ θ : ℝ, (∃ s : ℤ, 2 * l * θ = π * s) ∧ (γ = circle θ ∨ γ = circle θ * unitJ)}
  mul_mem' := by
    rintro _ _ ⟨θ, ⟨s, hs⟩, h⟩ ⟨η, ⟨t, ht⟩, h'⟩
    rcases h with rfl | rfl
    · refine ⟨θ + η, ⟨s + t, by push_cast; linarith⟩, ?_⟩
      rcases h' with rfl | rfl
      · exact Or.inl (circle_add θ η).symm
      · exact Or.inr (by rw [circle_add, mul_assoc])
    · rcases h' with rfl | rfl
      · refine ⟨θ + -η, ⟨s - t, by push_cast; linarith⟩, Or.inr ?_⟩
        rw [mul_assoc, unitJ_mul_circle, ← mul_assoc, circle_add]
      · refine ⟨θ + -η + π, ⟨s - t + 2 * l, by push_cast; linarith⟩, Or.inl ?_⟩
        rw [mul_assoc, ← mul_assoc unitJ, unitJ_mul_circle, mul_assoc, unitJ_mul_unitJ, circle_add,
          circle_add, mul_assoc]
  one_mem' := ⟨0, ⟨0, by simp⟩, Or.inl circle_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨θ, ⟨s, hs⟩, rfl | rfl⟩
    · exact ⟨-θ, ⟨-s, by push_cast; linarith⟩, Or.inl (circle_neg θ).symm⟩
    · refine ⟨θ + π, ⟨s + 2 * l, by push_cast; linarith⟩, Or.inr ?_⟩
      rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc unitJ, unitJ_mul_circle, mul_assoc,
        unitJ_mul_unitJ, ← circle_add, ← circle_add, ← circle_zero, circle_eq_circle_iff]
      exact ⟨0, by push_cast; ring⟩

theorem unitJ_mem_dihedral (l : ℕ) : unitJ ∈ dihedral l :=
  ⟨0, ⟨0, by simp⟩, Or.inr (by rw [circle_zero, one_mul])⟩

/-- The points of the circle in the group. -/
theorem circle_mem_dihedral_iff {l : ℕ} {θ : ℝ} :
    circle θ ∈ dihedral l ↔ ∃ s : ℤ, 2 * l * θ = π * s := by
  refine ⟨?_, fun h => ⟨θ, h, Or.inl rfl⟩⟩
  rintro ⟨η, ⟨s, hs⟩, h | h⟩
  · obtain ⟨n, rfl⟩ := circle_eq_circle_iff.1 h
    exact ⟨s + 4 * l * n, by push_cast; linarith⟩
  · exact (circle_ne_circle_mul_unitJ θ η h).elim

/-- The points of the circle times `j` in the group. -/
theorem circle_mul_unitJ_mem_dihedral_iff {l : ℕ} {θ : ℝ} :
    circle θ * unitJ ∈ dihedral l ↔ ∃ s : ℤ, 2 * l * θ = π * s :=
  (Subgroup.mul_mem_cancel_right _ (unitJ_mem_dihedral l)).trans circle_mem_dihedral_iff

/-- The elements of the group. -/
theorem mem_dihedral_iff {l : ℕ} (hl : l ≠ 0) {γ : S3} :
    γ ∈ dihedral l ↔
      ∃ s : ℤ, γ = circle (π * s / (2 * l)) ∨ γ = circle (π * s / (2 * l)) * unitJ := by
  have hl' : (2 * l : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨θ, ⟨s, hs⟩, h⟩
    refine ⟨s, ?_⟩
    rwa [← hs, mul_div_cancel_left₀ _ hl']
  · rintro ⟨s, h⟩
    exact ⟨_, ⟨s, mul_div_cancel₀ _ hl'⟩, h⟩

/-- The group with eight elements lies in each of the groups. -/
theorem dihedral_one_le (l : ℕ) : dihedral 1 ≤ dihedral l := by
  rintro _ ⟨θ, ⟨s, hs⟩, h⟩
  refine ⟨θ, ⟨l * s, ?_⟩, h⟩
  push_cast at hs ⊢
  linear_combination (l : ℝ) * hs

/-- **The group is finite.** -/
theorem finite_dihedral {l : ℕ} (hl : l ≠ 0) : Finite (dihedral l) := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hpos : (0 : ℤ) < 4 * l := by positivity
  have hfin : (Set.Ico (0 : ℤ) (4 * l)).Finite := Set.finite_Ico _ _
  refine ((hfin.image fun s : ℤ => circle (π * s / (2 * l))).union
    (hfin.image fun s : ℤ => circle (π * s / (2 * l)) * unitJ)).subset fun γ hγ => ?_
  obtain ⟨s, hs⟩ := (mem_dihedral_iff hl).1 hγ
  obtain ⟨a, b, ha, rfl⟩ : ∃ a b : ℤ, a ∈ Set.Ico (0 : ℤ) (4 * l) ∧ s = a + 4 * l * b :=
    ⟨s % (4 * l), s / (4 * l), ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩,
      (Int.emod_add_mul_ediv s (4 * l)).symm⟩
  have h1 : circle (π * (a + 4 * l * b : ℤ) / (2 * l)) = circle (π * a / (2 * l)) := by
    refine circle_eq_circle_iff.2 ⟨b, ?_⟩
    push_cast
    field_simp
    ring
  rw [h1] at hs
  exact hs.imp (fun h => ⟨a, ha, h.symm⟩) fun h => ⟨a, ha, h.symm⟩

/-- A point of the circle with a small angle is not in the group with eight elements. -/
theorem circle_notMem_dihedral_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π / 2) :
    circle θ ∉ dihedral 1 := by
  intro h
  obtain ⟨s, hs⟩ := circle_mem_dihedral_iff.1 h
  have h2 : 0 < π * s := by rw [← hs]; positivity
  have h3 : π * s < π * 1 := by rw [← hs]; push_cast; linarith
  have h4 : (0 : ℝ) < s := (mul_pos_iff_of_pos_left Real.pi_pos).1 h2
  have h5 : (s : ℝ) < 1 := lt_of_mul_lt_mul_left h3 Real.pi_pos.le
  norm_cast at h4 h5
  omega

/-- The multiples of `π / (2 l)` whose points lie in the group with eight elements. -/
theorem circle_div_mem_dihedral_one_iff {l : ℕ} (hl : l ≠ 0) {t : ℤ} :
    circle (π * t / (2 * l)) ∈ dihedral 1 ↔ (l : ℤ) ∣ t := by
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  rw [circle_mem_dihedral_iff]
  refine exists_congr fun n => ?_
  have h : (2 * (1 : ℕ) * (π * t / (2 * l)) = π * n) ↔ π * (t : ℝ) = π * (l * n : ℝ) := by
    push_cast
    rw [mul_one, ← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero' ℝ), div_eq_iff hl',
      mul_assoc, mul_comm (n : ℝ)]
  rw [h, mul_right_inj' Real.pi_ne_zero]
  norm_cast

private theorem existsUnique_dvd_sub {l : ℕ} (hl : l ≠ 0) (t : ℤ) :
    ∃! s : Fin l, (l : ℤ) ∣ t - (s : ℕ) := by
  have hpos : (0 : ℤ) < l := by positivity
  have h0 := Int.emod_nonneg t hpos.ne'
  have h1 := Int.emod_lt_of_pos t hpos
  refine ⟨⟨(t % l).toNat, by omega⟩, ?_, fun s hs => Fin.ext ?_⟩
  · show (l : ℤ) ∣ t - ((t % l).toNat : ℤ)
    rw [Int.toNat_of_nonneg h0]
    exact Int.dvd_self_sub_emod
  · have h2 : t % l = (s : ℕ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hs)]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.2)
    show (s : ℕ) = (t % l).toNat
    omega

/-- **The cosets by the group with eight elements** are those of the `e^{iπs/(2l)}` with
`0 ≤ s < l`. -/
theorem existsUnique_mul_inv_mem_dihedral_one {l : ℕ} (hl : l ≠ 0) {γ : S3} (hγ : γ ∈ dihedral l) :
    ∃! s : Fin l, γ * (circle (π * (s : ℕ) / (2 * l)))⁻¹ ∈ dihedral 1 := by
  obtain ⟨t, rfl | rfl⟩ := (mem_dihedral_iff hl).1 hγ
  · refine (existsUnique_congr fun s => ?_).2 (existsUnique_dvd_sub hl t)
    rw [← circle_div_mem_dihedral_one_iff hl, ← circle_neg, ← circle_add]
    push_cast
    rw [mul_sub, sub_div, sub_eq_add_neg]
  · refine (existsUnique_congr fun s => ?_).2 (existsUnique_dvd_sub hl (-t))
    rw [← circle_neg, mul_assoc, unitJ_mul_circle, neg_neg, ← mul_assoc, ← circle_add,
      Subgroup.mul_mem_cancel_right _ (unitJ_mem_dihedral 1), ← dvd_neg,
      ← circle_div_mem_dihedral_one_iff hl]
    push_cast
    rw [neg_sub, sub_neg_eq_add, mul_add, add_div, add_comm]

end StatementNotions.Berger

end
