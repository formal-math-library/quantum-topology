/-
The computable list of the candidates of the Haken test.
-/
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Lemmas.NormalSurfaces.Haken.Double

/-!
# The candidates

The compatible solutions without octagon below the bound on indecomposable solutions, together
with their doubles, form a list that is computable from the list of the gluing.  It holds the
connected coorientable candidate of every indecomposable solution.

## Main definitions and results

* `NormalSurfaces.Haken.candidateList`, with `NormalSurfaces.Haken.primrec_candidateList`.
* `NormalSurfaces.Haken.exists_of_mem_candidateList`: every listed candidate is a surface.
* `NormalSurfaces.Haken.exists_mem_candidateList`: the two-sided candidate is listed.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- The solutions without octagon below the bound, each with its double. -/
def candidateList (c : List ℕ) : List (List ℕ) :=
  ((sphereBox c).filter fun l =>
    isMatchingList c l && (isSquareList c l &&
      !allBelow (10 * c.headI) fun i => l.getD i 0 == 0)).flatMap fun l => [l, l.map (2 * ·)]

/-- The candidates are primitive recursive in the list of the gluing. -/
theorem primrec_candidateList : Primrec candidateList := by
  have hzero : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.2.getD q.2 0 == 0 :=
    Primrec.beq.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)
  have htest : Primrec₂ fun c l : List ℕ => isMatchingList c l && (isSquareList c l &&
      !allBelow (10 * c.headI) fun i => l.getD i 0 == 0) :=
    (Primrec.and.comp primrec_isMatchingList (Primrec.and.comp primrec_isSquareList
      (Primrec.not.comp (primrec_allBelow (α := List ℕ × List ℕ)
        (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.list_headI.comp Primrec.fst))
        hzero.to₂)))).to₂
  exact Primrec.list_flatMap (primrec_list_filter primrec_sphereBox htest)
    (Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp
      (Primrec.list_map Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂)
      (Primrec.const []))).to₂

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {h : Fin n × Fin 10 → ℕ}

/-- **A listed candidate is a non-zero compatible solution without octagon.** -/
theorem exists_of_mem_candidateList {l : List ℕ} (hl : l ∈ candidateList g.numberList) :
    ∃ y, coordinateList y = l ∧ SolvesAll g.matchingEquations y ∧ IsCompatible y ∧
      octagonCount y = 0 ∧ y ≠ 0 := by
  obtain ⟨l₀, hl₀, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨hbox, htest⟩ := List.mem_filter.1 hl₀
  rw [sphereBox, headI_numberList, mem_boxList] at hbox
  obtain ⟨x, rfl⟩ := exists_coordinateList_eq hbox.1
  simp only [Bool.and_eq_true, g.isMatchingList_iff, isSquareList_iff, headI_numberList,
    Bool.not_eq_true', ← Bool.not_eq_true, allBelow_iff, beq_iff_eq,
    getD_coordinateList_eq_zero_iff] at htest
  obtain ⟨hx, ⟨ho, hc⟩, h0⟩ := htest
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ⟨x, rfl, hx, hc, ho, h0⟩
  refine ⟨2 • x, (coordinateList_two_nsmul).symm, ?_, fun t k l hk hl hne => ?_, ?_, fun e => ?_⟩
  · rw [two_nsmul]
    exact (g.solvesAll_matchingEquations_iff _).2 (g.arcSum_add_eq_partner
      ((g.solvesAll_matchingEquations_iff x).1 hx) ((g.solvesAll_matchingEquations_iff x).1 hx))
  · rcases hc t k l hk hl hne with e | e
    · exact Or.inl (by simp [e])
    · exact Or.inr (by simp [e])
  · simp [octagonCount, apply_eq_zero_of_octagonCount ho]
  · exact h0 (funext fun p => by simpa using congrFun e p)

/-- **The two-sided candidate of an indecomposable solution is listed**: the solution or its
double, connected and coorientable. -/
theorem exists_mem_candidateList (hi : IsIndecomposableSolution g.matchingEquations h)
    (hc : IsCompatible h) (ho : octagonCount h = 0) :
    ∃ y, coordinateList y ∈ candidateList g.numberList ∧ (y = h ∨ y = 2 • h) ∧
      g.IsConnectedCoordinates y ∧ g.IsCoorientable y := by
  obtain ⟨m, hm, hcon, hco⟩ := exists_twoSided_candidate g
    (isConnectedCoordinates_of_indecomposable hi hc) (apply_eq_zero_of_octagonCount ho)
  have hm' : m • h = h ∨ m • h = 2 • h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Or.inl (one_smul ℕ h)
    · exact Or.inr rfl
  refine ⟨m • h, List.mem_flatMap.2 ⟨coordinateList h, List.mem_filter.2 ⟨?_, ?_⟩, ?_⟩, hm', hcon,
    hco⟩
  · rw [sphereBox, headI_numberList, mem_boxList, length_coordinateList]
    refine ⟨rfl, fun v hv => ?_⟩
    simp only [coordinateList, List.mem_flatMap, List.mem_ofFn] at hv
    obtain ⟨t, -, k, rfl⟩ := hv
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (t, k))).trans
      (g.sum_le_of_indecomposable hi)
  · simp only [Bool.and_eq_true, g.isMatchingList_iff, isSquareList_iff, headI_numberList,
      Bool.not_eq_true', ← Bool.not_eq_true, allBelow_iff, beq_iff_eq,
      getD_coordinateList_eq_zero_iff]
    exact ⟨hi.2.1, ⟨ho, hc⟩, hi.1⟩
  · rcases hm' with e | e <;> simp [e, coordinateList_two_nsmul]

end NormalSurfaces.Haken
