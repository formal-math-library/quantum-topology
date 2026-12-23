/-
On two lines, closing the lines into circles is not injective.
-/
import Canon.Models.ChordSupport.Circles
import Canon.Lemmas.ChordDiagram.Functional

/-!
# Two lines are not two circles

Closing a line into a circle is an isomorphism of the spaces of chord diagrams when the support
has one line. With two lines it is not: two chords that join the two lines may be parallel or
cross, and the two diagrams become the same diagram on two circles, but their classes on two
lines differ. They are told apart by joining the two lines end to end into one line, on which
the two chords then cross or do not cross (`ChordDiagram.SupportSpace.crossJoin`).
-/

noncomputable section

namespace ChordDiagram

open Finsupp

/-- The concatenation of a family of two words. -/
theorem flat_fin_two (w : Fin 2 → List ℕ) : flat w = w 0 ++ w 1 := by
  unfold flat
  simp [List.ofFn_succ]

/-- An index of a family of two words is the first or the second. -/
theorem fin_two_eq (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Putting a letter into a word of a family of two words, and then joining the two words. -/
theorem joined_insertAt (w : Fin 2 → List ℕ) (c : Fin 2) {i : ℕ} (hi : i ≤ (w c).length)
    (b : ℕ) :
    insertAt w c i b 0 ++ insertAt w c i b 1
      = (w 0 ++ w 1).insertIdx ((if c = 0 then 0 else (w 0).length) + i) b := by
  unfold insertAt
  rcases fin_two_eq c with rfl | rfl
  · have h1 : (1 : Fin 2) ≠ 0 := by decide
    rw [if_pos rfl, zero_add, Function.update_self, Function.update_of_ne h1,
      insertIdx_append_left _ _ hi]
  · have h0 : (0 : Fin 2) ≠ 1 := by decide
    rw [if_neg (by decide), Function.update_self, Function.update_of_ne h0,
      insertIdx_append_right]

/-- The letter at a place of a word of a family of two words, after joining the two words. -/
theorem joined_getElem? (w : Fin 2 → List ℕ) (c : Fin 2) {i a : ℕ}
    (h : (w c)[i]? = Option.some a) :
    (w 0 ++ w 1)[(if c = 0 then 0 else (w 0).length) + i]? = Option.some a := by
  have hi : i < (w c).length := (List.getElem?_eq_some_iff.mp h).1
  rcases fin_two_eq c with rfl | rfl
  · rw [if_pos rfl, zero_add, List.getElem?_append_left hi]
    exact h
  · rw [if_neg (by decide), List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    exact h

/-- A family of two words whose join is a pair of crossing chords is a Gauss code. -/
theorem isCode_of_isCross_joined {w : Fin 2 → List ℕ} (h : isCross (w 0 ++ w 1) = true) :
    IsCode w := by
  rw [isCode_iff_flat, flat_fin_two]
  have hl := length_eq_four_of_isCross h
  match hw : w 0 ++ w 1, hl with
  | [x, y, z, t], _ =>
    rw [hw] at h
    obtain ⟨rfl, rfl, hxy⟩ := isCross_iff.mp h
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [hxy, Ne.symm hxy]

variable (R : Type*) [CommRing R]

/-- The indicator of two crossing chords on the join of two lines respects the relations of the
space of chord diagrams on two lines. -/
theorem supportRelations_le_ker_crossJoined :
    supportRelations R 2 Finset.univ ≤ LinearMap.ker (Finsupp.lift R R (Fin 2 → List ℕ)
      fun w => if isCross (w 0 ++ w 1) = true then 1 else 0) := by
  refine Submodule.span_le.mpr ?_
  rintro x (((⟨w, hw, rfl⟩ | ⟨w, f, hf, rfl⟩) | ⟨w, c, n, hc, rfl⟩) |
    ⟨w, a, b, c₁, c₂, i₁, i₂, -, -, -, -, ha₁, ha₂, hne, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rw [if_neg fun h => hw (isCode_of_isCross_joined h)]
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_sub, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rw [← List.map_append, isCross_map, sub_self]
    intro x hx y hy hxy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
    · exact hf 0 0 x y hx hy hxy
    · exact hf 0 1 x y hx hy hxy
    · exact hf 1 0 x y hx hy hxy
    · exact hf 1 1 x y hx hy hxy
  · exact absurd (Finset.mem_univ c) hc
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hi₁ : i₁ < (w c₁).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w c₂).length := (List.getElem?_eq_some_iff.mp ha₂).1
    simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul]
    rw [joined_insertAt w c₁ hi₁.le, joined_insertAt w c₁ (Nat.succ_le_of_lt hi₁),
      joined_insertAt w c₂ hi₂.le, joined_insertAt w c₂ (Nat.succ_le_of_lt hi₂)]
    refine isCross_insertIdx_fourTerm R (w 0 ++ w 1) a b (joined_getElem? w c₁ ha₁)
      (joined_getElem? w c₂ ha₂) ?_
    intro h
    apply hne
    have h1 : ¬ ((1 : Fin 2) = 0) := by decide
    rcases fin_two_eq c₁ with rfl | rfl <;> rcases fin_two_eq c₂ with rfl | rfl
    · rw [if_pos rfl, zero_add, zero_add] at h
      rw [h]
    · rw [if_pos rfl, if_neg h1, zero_add] at h
      omega
    · rw [if_pos rfl, if_neg h1, zero_add] at h
      omega
    · rw [if_neg h1] at h
      rw [Nat.add_left_cancel h]

/-- Joining two lines end to end into one line and asking whether the diagram is then a pair of
crossing chords: a linear functional on the space of chord diagrams on two lines. -/
def SupportSpace.crossJoin : SupportSpace R 2 Finset.univ →ₗ[R] R :=
  (supportRelations R 2 Finset.univ).liftQ _ (supportRelations_le_ker_crossJoined R)

/-- The functional is one on the families of two words whose join is a pair of crossing chords,
and zero on the others. -/
theorem SupportSpace.crossJoin_of (w : Fin 2 → List ℕ) :
    SupportSpace.crossJoin R (SupportSpace.of R Finset.univ w)
      = if isCross (w 0 ++ w 1) = true then 1 else 0 := by
  show Finsupp.lift R R (Fin 2 → List ℕ) (fun w => if isCross (w 0 ++ w 1) = true then 1 else 0)
    (single w 1) = _
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

/-- Two parallel chords and two crossing chords joining two lines have different classes. -/
theorem SupportSpace.of_parallel_ne_of_crossed [Nontrivial R] :
    SupportSpace.of R (Finset.univ : Finset (Fin 2)) ![[0, 1], [0, 1]]
      ≠ SupportSpace.of R Finset.univ ![[0, 1], [1, 0]] := by
  intro h
  have h1 := congrArg (SupportSpace.crossJoin R) h
  rw [SupportSpace.crossJoin_of, SupportSpace.crossJoin_of, if_pos (by decide),
    if_neg (by decide)] at h1
  exact one_ne_zero h1

/-- After closing the two lines into circles, two parallel chords and two crossing chords that
join them are the same diagram. -/
theorem SupportSpace.toCircles_parallel_eq_crossed :
    SupportSpace.toCircles R Finset.univ (SupportSpace.of R Finset.univ ![[0, 1], [0, 1]])
      = SupportSpace.toCircles R Finset.univ (SupportSpace.of R Finset.univ ![[0, 1], [1, 0]]) := by
  rw [SupportSpace.toCircles_of, SupportSpace.toCircles_of]
  refine (Space.ofWords_of_isRotated R fun c => ?_).symm
  rcases fin_two_eq c with rfl | rfl
  · exact List.IsRotated.refl _
  · exact ⟨1, rfl⟩

end ChordDiagram

end
