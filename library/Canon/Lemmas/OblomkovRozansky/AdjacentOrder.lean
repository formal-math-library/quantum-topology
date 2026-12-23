/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.BraidRelationsConcrete
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ClassesDistinct

/-!
# Adjacent crossings do not commute

The two products of the crossings of three strands are stabilisations whose characters differ in
one generator.  An element of the torus that fixes a pair of coordinate flags has on the product of
all the generators of the one an eigenvalue that the other does not have.

## Main results

* `OblomkovRozansky.isEmpty_iso_adjacent`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization

namespace OblomkovRozansky

/-- The matrix of a cyclic permutation of three coordinates. -/
def cycleMatrix : GL (Fin 3) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 0, 1; 1, 0, 0; 0, 1, 0] (by simp [det_fin_three])

/-- The point of `𝒳_2` over the zero matrix with the standard flag and its image under the cyclic
permutation. -/
def cyclePoint : (configurationSpace 3 2).Point :=
  ⟨0, ![1, cycleMatrix], fun _ => 0, fun _ _ _ _ => rfl⟩

/-- The entries of a torus element at the two flags. -/
def cycleTorus : Fin 2 → Fin 3 → ℂˣ :=
  ![![1, Units.mk0 2 two_ne_zero, 1], ![Units.mk0 2 two_ne_zero, 1, 1]]

/-- An element that fixes the two flags and scales the matrix. -/
def cycleElement : StrongGroup (GL (Fin 3) ℂ) 3 2 :=
  ((borelDiag (cycleTorus 0) : borelSubgroup 3), cycleTorus, Units.mk0 4 (by norm_num), 1)

theorem cycleElement_smul :
    strongIncl (GL (Fin 3) ℂ) 3 2 cycleElement • cyclePoint = cyclePoint := by
  show strongIncl (GL (Fin 3) ℂ) 3 2 cycleElement •
      (⟨0, ![1, cycleMatrix], fun _ => 0, fun _ _ _ _ => rfl⟩ : ConfigPoint 3 2) = _
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · rw [smul_X]; simp [cyclePoint]
  · rw [smul_g]
    refine mul_inv_eq_of_eq_mul (Units.ext ?_)
    fin_cases k
    · simp [cyclePoint, cycleElement, strongIncl]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [cyclePoint, cycleElement, strongIncl, cycleMatrix, cycleTorus, Matrix.mul_apply,
          diagonal]
  · rw [smul_Y]; simp [cyclePoint]

/-- The characters of the generators of both products are natural numbers, those of the ascending
one greater than one and, at the outer root, greater than those of the descending one. -/
theorem exists_characters (a : Root 3 2) :
    ∃ m m' : ℕ, 1 < m ∧ 0 < m' ∧ m' ≤ m ∧
      (a = outerRoot (n := 3) (i := 0) (j := 1) rfl → m' < m) ∧
      (ascendingPairCharacter (n := 3) 0 1 a cycleElement : ℂ) = m ∧
      (descendingPairCharacter (n := 3) (i := 0) (j := 1) rfl a cycleElement : ℂ) = m' := by
  obtain ⟨k, r, c, h⟩ := a
  fin_cases k <;> fin_cases r <;> fin_cases c <;> simp at h
  on_goal 1 => refine ⟨8, 8, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_⟩
  on_goal 4 => refine ⟨16, 16, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_⟩
  on_goal 7 => refine ⟨32, 32, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_⟩
  on_goal 10 => refine ⟨32, 32, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_⟩
  on_goal 13 => refine ⟨2, 1, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  on_goal 16 => refine ⟨16, 16, by norm_num, by norm_num, le_rfl, ?_, ?_, ?_⟩
  all_goals
    simp [ascendingPairCharacter, descendingPairCharacter, crossingRoot, outerRoot, leftStrand,
      rightStrand, crossingRowCharacter, unitRowCharacter, lastStrandCharacter, cycleElement,
      cycleTorus] <;> norm_num

/-- **The two products of the crossings of three strands have different classes.** -/
theorem isEmpty_iso_adjacent {P Q : MixedFactorization (configurationSpace 3 2) (potential 3)}
    (hP : IsNegativeCrossing (n := 3) 0 P) (hQ : IsNegativeCrossing (n := 3) 1 Q) :
    IsEmpty ((homotopyClass 3).obj (convolutionObj P Q) ≅
      (homotopyClass 3).obj (convolutionObj Q P)) := by
  obtain ⟨S, ⟨b, hb, hp, -⟩, ⟨eS⟩⟩ := exists_ascending_stabilisation rfl hP hQ
  obtain ⟨S', ⟨u, hu, -⟩, ⟨eS'⟩⟩ := exists_descending_stabilisation rfl hP hQ
  choose m m' hm hm' hle hlt ha hd using exists_characters
  have hχ := (adjacentBottomCharacter (n := 3) 0 cycleElement).ne_zero
  have hc : ∀ A : Finset (Root 3 2), A ≠ Finset.univ → ∏ a ∈ A, m a ≠ ∏ a, m a := fun A hA => by
    obtain ⟨a, -, h⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.2 hA)
    refine (lt_of_lt_of_le ?_ (Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.subset_univ (insert a A)) fun b _ _ => (hm b).le)).ne
    rw [Finset.prod_insert h]
    exact lt_mul_of_one_lt_left (Finset.prod_pos fun b _ => (zero_lt_one.trans (hm b))) (hm a)
  have hc' : ∀ A : Finset (Root 3 2), ∏ a ∈ A, m' a ≠ ∏ a, m a := fun A =>
    ((Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ A) fun b _ _ => hm' b).trans_lt
      (Finset.prod_lt_prod (fun b _ => hm' b) (fun b _ => hle b)
        ⟨_, Finset.mem_univ _, hlt _ rfl⟩)).ne
  refine ⟨fun i => (ClassesDistinct.isEmpty_iso_of_eigenvalue b u rfl cycleElement_smul
    (hb cycleElement) (hu cycleElement) (pow_ne_zero _ (by simp)) (hp Finset.univ) ?_ ?_).false
      (eS.symm ≪≫ i ≪≫ eS')⟩
  · intro A hA
    simpa [ha, hχ, ← Nat.cast_prod] using hc A hA
  · intro A
    simpa [ha, hd, hχ, ← Nat.cast_prod] using hc' A

end OblomkovRozansky
