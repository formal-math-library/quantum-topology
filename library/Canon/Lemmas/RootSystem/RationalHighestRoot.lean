/-
The highest roots of the root pairings `A₂` and `B₂` over the rationals, and the pairing of a
weight with a coroot in coordinates.
-/
import Canon.Lemmas.RootSystem.RationalExamples

/-!
# The highest roots of `A₂` and `B₂` over `ℚ`

For the root pairings `RationalRootPairing.a2` and `RationalRootPairing.b2` with their bases, a
positive root to which no simple root can be added is the highest root: `α₁ + α₂` in `A₂`
(`a2_isPos_and_add_notMem_iff`) and the long root `α₁ + 2 α₂` in `B₂`
(`b2_isPos_and_add_notMem_iff`).  The pairing of a weight with a coroot is the dot product of
their coordinates (`a2_coroot'_apply`, `b2_coroot'_apply`).
-/

open RootPairing

noncomputable section

namespace RationalRootPairing

/-- The pairing of a weight of `a2` with the coroot of a root, in coordinates. -/
theorem a2_coroot'_apply (i : Fin 6) (x : Fin 2 → ℚ) :
    a2.coroot' i x = x 0 * a2.coroot i 0 + x 1 * a2.coroot i 1 := by
  simp [RootPairing.coroot', a2, ofTables, dotProduct, Fin.sum_univ_two]

/-- The positive roots of `a2` are `α₁`, `α₂` and `α₁ + α₂`. -/
theorem a2Base_isPos_iff (i : Fin 6) : a2Base.IsPos i ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
  rw [Base.isPos_iff, a2_height]
  fin_cases i <;> simp

/-- The highest root of `a2` is `α₁ + α₂`: it is the only positive root to which no simple root
can be added. -/
theorem a2_isPos_and_add_notMem_iff (i : Fin 6) :
    (a2Base.IsPos i ∧ ∀ j ∈ a2Base.support, a2.root i + a2.root j ∉ Set.range a2.root) ↔
      i = 2 := by
  have h01 : a2.root 0 + a2.root 1 = a2.root 2 := by
    ext k
    fin_cases k <;> simp [a2]
  have h10 : a2.root 1 + a2.root 0 = a2.root 2 := by rw [add_comm, h01]
  have hsupp : ∀ j ∈ a2Base.support, j = 0 ∨ j = 1 := fun j hj => by
    simpa [a2Base] using hj
  constructor
  · rintro ⟨hpos, hmax⟩
    rcases (a2Base_isPos_iff i).1 hpos with rfl | rfl | rfl
    · exact absurd ⟨2, h01.symm⟩ (hmax 1 (by simp [a2Base]))
    · exact absurd ⟨2, h10.symm⟩ (hmax 0 (by simp [a2Base]))
    · rfl
  · rintro rfl
    refine ⟨(a2Base_isPos_iff 2).2 (Or.inr (Or.inr rfl)), fun j hj => ?_⟩
    rintro ⟨l, hl⟩
    have h0 := congrFun hl 0
    have h1 := congrFun hl 1
    rcases hsupp j hj with rfl | rfl
    · fin_cases l <;> simp [a2] at h0 <;> norm_num at h0
    · fin_cases l <;> simp [a2] at h1 <;> norm_num at h1

/-- The pairing of a weight of `b2` with the coroot of a root, in coordinates. -/
theorem b2_coroot'_apply (i : Fin 8) (x : Fin 2 → ℚ) :
    b2.coroot' i x = x 0 * b2.coroot i 0 + x 1 * b2.coroot i 1 := by
  simp [RootPairing.coroot', b2, ofTables, dotProduct, Fin.sum_univ_two]

/-- The positive roots of `b2` are `α₁`, `α₂`, `α₁ + α₂` and `α₁ + 2 α₂`. -/
theorem b2Base_isPos_iff (i : Fin 8) : b2Base.IsPos i ↔ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rw [Base.isPos_iff, b2_height]
  fin_cases i <;> simp

/-- The highest root of `b2` is the long root `α₁ + 2 α₂`: it is the only positive root to which
no simple root can be added. -/
theorem b2_isPos_and_add_notMem_iff (i : Fin 8) :
    (b2Base.IsPos i ∧ ∀ j ∈ b2Base.support, b2.root i + b2.root j ∉ Set.range b2.root) ↔
      i = 3 := by
  have h01 : b2.root 0 + b2.root 1 = b2.root 2 := by
    ext k
    fin_cases k <;> simp [b2]
  have h10 : b2.root 1 + b2.root 0 = b2.root 2 := by rw [add_comm, h01]
  have h21 : b2.root 2 + b2.root 1 = b2.root 3 := by
    ext k
    fin_cases k
    · simp [b2]
    · simp [b2]
      norm_num
  have hsupp : ∀ j ∈ b2Base.support, j = 0 ∨ j = 1 := fun j hj => by
    simpa [b2Base] using hj
  constructor
  · rintro ⟨hpos, hmax⟩
    rcases (b2Base_isPos_iff i).1 hpos with rfl | rfl | rfl | rfl
    · exact absurd ⟨2, h01.symm⟩ (hmax 1 (by simp [b2Base]))
    · exact absurd ⟨2, h10.symm⟩ (hmax 0 (by simp [b2Base]))
    · exact absurd ⟨3, h21.symm⟩ (hmax 1 (by simp [b2Base]))
    · rfl
  · rintro rfl
    refine ⟨(b2Base_isPos_iff 3).2 (Or.inr (Or.inr (Or.inr rfl))), fun j hj => ?_⟩
    rintro ⟨l, hl⟩
    have h0 := congrFun hl 0
    have h1 := congrFun hl 1
    rcases hsupp j hj with rfl | rfl
    · fin_cases l <;> simp [b2] at h0 <;> norm_num at h0
    · fin_cases l <;> simp [b2] at h1 <;> norm_num at h1

end RationalRootPairing
