/-
The certificate in genus three.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.ThreeBlock
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.ThreeEntries
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.ThreeTables
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.ThreeTwists
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.ThreeWords
import Canon.Lemmas.StableMappingClass.Torelli.ChainSupport

/-!
# Genus three

The products of conjugates of the seed given by `chainFactors` generate a subgroup that the seven
stages normalise; the stages give all twists, so that the subgroup holds the word Torelli group.

## Main results

* `StableMappingClass.WordTable.wordTorelli_le_triples_three`
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

/-- The programs of the products. -/
def threeGens : List (List ℕ) := chainFactors.map fun ws => (ws.map conjugateWord).flatten

/-- The tables are those of the programs and their inverses. -/
theorem threeTables_eq : (threeGens ++ threeGens.map invWord).map
    (programTable 6 threeBlock) = threeTables := by
  decide +kernel

/-- The first stage normalises. -/
theorem checkStage_three_zero : checkStage 6 threeBlock 86
    (walkRec (idTable 6) threeTables) threeStages 0 (threeEntries.getD 0 []) = true := by
  decide +kernel

/-- The second stage normalises. -/
theorem checkStage_three_one : checkStage 6 threeBlock 86
    (walkRec (idTable 6) threeTables) threeStages 1 (threeEntries.getD 1 []) = true := by
  decide +kernel

/-- The third stage normalises. -/
theorem checkStage_three_two : checkStage 6 threeBlock 86
    (walkRec (idTable 6) threeTables) threeStages 2 (threeEntries.getD 2 []) = true := by
  decide +kernel

/-- The fourth stage normalises. -/
theorem checkStage_three_three : checkStage 6 threeBlock 86
    (walkRec (idTable 6) threeTables) threeStages 3 (threeEntries.getD 3 []) = true := by
  decide +kernel

/-- The fifth stage normalises. -/
theorem checkStage_three_four : checkStage 6 threeBlock 86
    (walkRec (idTable 6) threeTables) threeStages 4 (threeEntries.getD 4 []) = true := by
  decide +kernel

/-- The sixth stage normalises. -/
theorem checkStage_three_five : checkStage 6 threeBlock 86
    (walkRec (idTable 6) threeTables) threeStages 5 (threeEntries.getD 5 []) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The last stage normalises. -/
theorem checkStage_three_six : checkStage 6 threeBlock 86
    (walkRec (idTable 6) threeTables) threeStages 6 (threeEntries.getD 6 []) = true := by
  decide +kernel

/-- The products of stages are the twists. -/
theorem threeTwists_check :
    (List.range 10).all (fun i => (threeTwists.getD i []).all (fun z => decide (z < 14)) &&
      programTable 6 threeBlock
        (stageProduct threeStages (threeTwists.getD i [])) ==
      programTable 6 threeBlock [2 * i]) = true := by
  decide +kernel

/-- The empty word is one of the chain words. -/
theorem nil_mem_chainWords : [] ∈ chainWords := List.mem_cons_self

/-- **In genus three the conjugates of the seed by the chain words generate the word Torelli
group.** -/
theorem wordTorelli_le_triples_three :
    Johnson.wordTorelli 3 ≤ Handles.triples 3 (conjugateSet chainWords) := by
  set M := Subgroup.closure {φ | ∃ e ∈ threeGens, φ = program (withInverses blockAuts) e}
  have hN := program_stage_mem_normalizer (k := 3) tabled_blockTables (M := M)
    (he := (congrArg (fun ts => (threeGens ++ threeGens.map invWord).map (programTable 6 ts))
      withInverseTables_blockTables).trans threeTables_eq) rfl
    (m := 86) (by decide +kernel) (look := walkRec (idTable 6) threeTables)
    (fun i _ => walkRec_eq _ _ i)
    (N := threeStages) (Ls := threeEntries) (by
      intro s hs
      have : s < 7 := hs
      rw [withInverseTables_blockTables]
      interval_cases s
      · exact checkStage_three_zero
      · exact checkStage_three_one
      · exact checkStage_three_two
      · exact checkStage_three_three
      · exact checkStage_three_four
      · exact checkStage_three_five
      · exact checkStage_three_six)
  have hM : M ≤ Handles.triples 3 (conjugateSet chainWords) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨ws, hws, rfl⟩ := List.mem_map.1 he
    exact program_conjugates_mem fun w hw =>
      List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨ws, hws, hw⟩)
  refine le_trans (wordTorelli_le_of_normalizer le_rfl hN (fun φ hφ => ?_)
    (σ := program (withInverses blockAuts) [3, 9, 5, 5])
    (program_mem withInverses_blockAuts_mem _) ?_) hM
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hφ
    have hi' : i < 10 := by simpa [length_twistAuts] using hi
    have hc := List.all_eq_true.1 threeTwists_check i (List.mem_range.2 hi')
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    refine ⟨threeTwists.getD i [], hc.1, ?_⟩
    rw [program_eq (fun _ hj => gen_eq_one hj) closure_range_gen
      (represents_getD tabled_blockTables.forall₂_withInverses)
      ((congrArg (programTable 6 · _) withInverseTables_blockTables).trans
        (hc.2.trans (congrArg (programTable 6 · _) withInverseTables_blockTables.symm)))]
    change (withInverses blockAuts).getD (2 * i) 1 * 1 = _
    rw [mul_one]
    exact withInverses_getD_two_mul _ _ hi
  · have h : threeGens.getD 0 [] = conjugateWord [3, 9, 5, 5] := by decide +kernel
    rw [← seedPair_aut, ← program_conjugateWord, ← h]
    refine Subgroup.subset_closure ⟨_, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide +kernel), Option.getD_some]
    exact List.getElem_mem _

end StableMappingClass.WordTable
