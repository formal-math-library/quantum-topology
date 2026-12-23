/-
Walker's correction terms of a lens space of order three.
-/
import Canon.Lemmas.Walker.LensSpace.OddLensSpace

/-!
# The correction terms of a lens space of order three

The lens space `L(3, 2)` is the first case of the lens spaces `L(p, p - 1)` of odd order.  The two
generators `c 0`, `c 1` of the punctured torus between its solid tori are homotopic to the powers
`-2` and `1` of the core in the first one, and to the powers `1` and `-2` of the core in the second
one.  The characters of `H₁ = ℤ/3` are the trivial one, with the correction term `0`, and two
others, with the correction term `-1/6`.

## Main results

* `LensSpace.isChernNumber`: the relative first Chern number is `-3`.
* `LensSpace.isCorrectionTerm_of_mem`: the correction terms of all three characters.
* `LensSpace.meetCleanly`: the two sets of representations meet cleanly at all three characters.
-/

open Set

namespace ComparisonTheorems.Walker.LensSpace

open Torus

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F) {χ : F →* Circle}

/-- The characters that extend to the first solid torus, where `c 0 * c 1 ^ 2` bounds a disc. -/
theorem mem_first_iff :
    abelianRep χ ∈ solidTorus c ![-2, 1] ↔ χ (c 0 * c 1 ^ (2 : ℤ)) = 1 :=
  comp_mem_solidTorus_iff c (n := ![-2, 1]) (i := 1) (j := 0) rfl (by decide)

/-- The logarithms of a character of order three along the two solid tori. -/
theorem firstLog_eq : OddLensSpace.firstLog c 1 1 = logarithm c (2 / 3) (-1 / 3) ∧
    OddLensSpace.secondLog c 1 1 = logarithm c (-1 / 3) (2 / 3) := by
  norm_num [OddLensSpace.firstLog, OddLensSpace.secondLog]

/-- The relative first Chern number for a character of order three is `-3`. -/
theorem isChernNumber : IsChernNumber (fun _ : Fin 1 => c 0) (fun _ => c 1)
    (fun _ => solidTorus c ![-2, 1]) (solidTorus c ![1, -2]) (logarithm c (2 / 3) (-1 / 3))
      (logarithm c (-1 / 3) (2 / 3)) (-3) := by
  have h := OddLensSpace.isChernNumber c (m := 1) (j := 1) le_rfl
  rwa [(firstLog_eq c).1, (firstLog_eq c).2] at h

/-- The correction terms, as values of the general formula. -/
theorem value_eq (l : ℤ) (hl : l ∈ Icc (-1 : ℤ) 1) :
    OddLensSpace.value 1 l = if l = 0 then 0 else -1 / 6 := by
  obtain ⟨h1, h2⟩ := hl
  interval_cases l <;> norm_num [OddLensSpace.value]

/-- The correction term of a character of order three is `-1/6`. -/
theorem isCorrectionTerm : IsCorrectionTerm c (fun _ => solidTorus c ![-2, 1])
    (solidTorus c ![1, -2]) (character (logarithm c (2 / 3) (-1 / 3))) (-1 / 6) := by
  have h := OddLensSpace.isCorrectionTerm_zpow c (m := 1) (l := 1) (by simp)
  rwa [value_eq 1 (by simp), zpow_one, (firstLog_eq c).1] at h

/-- The correction term of the trivial character is `0`. -/
theorem isCorrectionTerm_one :
    IsCorrectionTerm c (fun _ => solidTorus c ![-2, 1]) (solidTorus c ![1, -2]) 1 0 := by
  have h := OddLensSpace.isCorrectionTerm_zpow c (m := 1) (l := 0) (by simp)
  rwa [value_eq 0 (by simp), zpow_zero] at h

/-- The powers of the first character, with exponents between `-1` and `1`, are trivial for the
exponent `0` only. -/
theorem zpow_eq_one_iff {l : ℤ} (hl : l ∈ Icc (-1 : ℤ) 1) :
    character (OddLensSpace.firstLog c 1 1) ^ l = 1 ↔ l = 0 := by
  rw [← zpow_zero (character (OddLensSpace.firstLog c 1 1))]
  exact (OddLensSpace.injOn_zpow c (m := 1)).eq_iff hl (by simp)

section Common

variable {c} (h₁ : abelianRep χ ∈ solidTorus c ![-2, 1]) (h₂ : abelianRep χ ∈ solidTorus c ![1, -2])

include h₁ h₂

/-- The two solid tori meet cleanly. -/
theorem meetCleanly : MeetCleanly (solidTorus c ![-2, 1]) (solidTorus c ![1, -2]) χ :=
  OddLensSpace.meetCleanly c (m := 1) h₁ h₂

open Classical in
/-- The correction terms of the characters of `ℤ/3`. -/
theorem isCorrectionTerm_of_mem : IsCorrectionTerm c (fun _ => solidTorus c ![-2, 1])
    (solidTorus c ![1, -2]) χ (if χ = 1 then 0 else -1 / 6) := by
  obtain ⟨l, hl, rfl⟩ := (OddLensSpace.mem_iff c (m := 1)).1 ⟨h₁, h₂⟩
  have h := OddLensSpace.isCorrectionTerm_zpow c (m := 1) hl
  rw [value_eq l hl] at h
  simp only [zpow_eq_one_iff c hl]
  exact h

end Common

open Classical in
/-- The correction terms of the characters of `ℤ/3` have the sum `-1/3`. -/
theorem finsum_correctionTerm :
    ∑ᶠ χ ∈ {χ : F →* Circle | abelianRep χ ∈ solidTorus c ![-2, 1] ∩ solidTorus c ![1, -2]},
      (if χ = 1 then 0 else -1 / 6 : ℝ) = -1 / 3 := by
  have e (l : ℤ) (hl : l ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)) :
      (if character (OddLensSpace.firstLog c 1 1) ^ l = 1 then 0 else -1 / 6) =
        OddLensSpace.value 1 l := by
    have hl : l ∈ Icc (-1 : ℤ) 1 := Finset.mem_Icc.1 hl
    simp only [zpow_eq_one_iff c hl, value_eq l hl]
  refine (OddLensSpace.finsum_eq_sum c (m := 1) fun χ => if χ = 1 then 0 else -1 / 6).trans ?_
  rw [Finset.sum_congr rfl e, OddLensSpace.sum_value]
  norm_num

end ComparisonTheorems.Walker.LensSpace
