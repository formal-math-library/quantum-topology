/-
The certificate in genus four.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks0
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks1
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks2
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks3
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks4
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks5
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks6
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourMemberChecks7
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks0
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks1
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks2
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks3
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks4
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks5
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks6
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks7
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourStageChecks8
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTableChecks0
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTableChecks1
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTableChecks2
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourTableChecks3
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.ThreeChecks

/-!
# Genus four

The derived elements lie in the subgroup generated along the four triples of handles, which the
twists of single handles normalise.  Some of the elements generate a subgroup that the nine
stages normalise and that holds a conjugate of the bounding pair map of genus one; the stages give
all twists, so the word Torelli group of genus four lies in the subgroup of the triples.

## Main results

* `StableMappingClass.WordTable.wordTorelli_le_triples_four`
-/

open Surface Surface.Johnson

noncomputable section

namespace StableMappingClass.WordTable

/-- The programs of the elements, then of their inverses. -/
def fourElements : List (List ℕ) :=
  fourSteps.map MemberStep.element ++ (fourSteps.map MemberStep.element).map invWord

/-- The programs of the generators. -/
def fourGens : List (List ℕ) := fourPlaces.map fun p => fourElements.getD p []

/-- The tables in blocks are those of the elements and of their inverses. -/
theorem fourBlocks_eq :
    fourElements.map (programTable 8 (withInverseTables fourPairs)) = fourBlocks.flatten := by
  have hsplit : fourBlocks.flatten = fourTables0 ++ fourTables1 ++ fourTables2 ++ fourTables3 := by
    simp [fourBlocks, fourTables0, fourTables1, fourTables2, fourTables3, List.append_assoc]
  have hlast : (fourElements.drop 384).take 128 = fourElements.drop 384 :=
    List.take_of_length_le (by decide +kernel)
  have hparts : fourElements = fourElements.take 128 ++ (fourElements.drop 128).take 128 ++
      (fourElements.drop 256).take 128 ++ (fourElements.drop 384).take 128 := by
    rw [hlast]
    conv_lhs =>
      rw [← List.take_append_drop 128 fourElements, ← List.take_append_drop 128
        (fourElements.drop 128), ← List.take_append_drop 128 ((fourElements.drop 128).drop 128)]
    simp [List.drop_drop, List.append_assoc]
  rw [hparts, hsplit, List.map_append, List.map_append, List.map_append,
    show programTable 8 (withInverseTables fourPairs) = programRec 8 fourOps by
      funext l; rw [programRec_eq, withInverseTables_fourPairs]]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) fourTables0_eq fourTables1_eq)
    fourTables2_eq) fourTables3_eq

/-- The blocks are of sixteen, the last one perhaps shorter. -/
theorem fourBlocks_shape :
    (fourBlocks.dropLast.all fun b => b.length == 16) = true ∧
      (fourBlocks.all fun b => decide (b.length ≤ 16)) = true ∧
      (fourPlaceBlocks.dropLast.all fun b => b.length == 16) = true ∧
      (fourPlaceBlocks.all fun b => decide (b.length ≤ 16)) = true := by
  decide +kernel

/-- Lookup in the blocks of tables. -/
theorem blockEntry_fourBlocks (i : ℕ) :
    blockEntry (idTable 8) fourBlocks i = fourBlocks.flatten.getD i (idTable 8) :=
  blockEntry_eq _ _ (by simpa using List.all_eq_true.1 fourBlocks_shape.1)
    (by simpa using List.all_eq_true.1 fourBlocks_shape.2.1) i

/-- The generators and their inverses stand at the listed places. -/
theorem fourGens_eq :
    fourGens ++ fourGens.map invWord = fourPlaceBlocks.flatten.map (walkRec [] fourElements) := by
  decide +kernel

/-- The products of stages are the twists. -/
theorem fourTwists_check :
    (List.range 15).all (fun i => (fourTwists.getD i []).all (fun z => decide (z < 18)) &&
      tableEq (programRec 8 fourOps (stageProduct fourStages (fourTwists.getD i [])))
        (programRec 8 fourOps [2 * i])) = true := by
  decide +kernel

/-- The twists of single handles are supported along every triple. -/
theorem fourSupport_check :
    ((List.finRange 4).all fun m => fourSupport.all fun w =>
      checkSupport 4 (withInverseTables (twistTables 3)) (Fin.succAboveOrderEmb m)
        (programTable 8 fourOps w)) = true := by
  decide +kernel

/-- The first generator is the conjugate of the seed along the first three handles. -/
theorem fourGens_zero :
    (programTable 8 fourOps (fourGens.getD 0 []) == comp
      (programTable 8 (withInverseTables (twistTables 4)) [3, 9, 5, 5]) (comp
        (extTable (Fin.succAboveOrderEmb (3 : Fin 4)) seedPair.images)
        (programTable 8 (withInverseTables (twistTables 4)) (invWord [3, 9, 5, 5])))) = true := by
  decide +kernel

/-- The derived elements are in the subgroup of the triples. -/
theorem program_fourElements_mem {p : ℕ} (hp : p < 251) :
    program (withInverses fourAuts) (fourElements.getD p []) ∈
      Handles.triples 4 (conjugateSet chainWords) := by
  have hlen : fourSteps.length = 251 := by decide +kernel
  have h := program_mem_of_derivation tabled_fourPairs
    (K := Handles.triples 4 (conjugateSet chainWords)) (Ts := fourTriples)
    (fun T _ x hx => Handles.map_triples_le T _ ⟨x, wordTorelli_le_triples_three hx, rfl⟩)
    (N := fourSupport) (L := fourSteps) (fun i hi => ?_) fourBlocks_eq hlen
    (look := blockEntry (idTable 8) fourBlocks) (fun i _ => blockEntry_fourBlocks i) ?_ p
    (hlen ▸ hp)
  · rw [fourElements, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [hlen, hp]), List.getElem?_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hp)] at h
    simpa [List.getElem?_eq_getElem (hlen ▸ hp)] using h
  · refine program_mem_normalizer_triples tabled_fourPairs wordTorelli_le_triples_three _
      fun T => ?_
    obtain ⟨m, rfl⟩ := exists_eq_succAbove T
    have hc := List.all_eq_true.1 (List.all_eq_true.1 fourSupport_check m (List.mem_finRange m))
      (fourSupport.getD i []) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)
    rwa [withInverseTables_fourPairs]
  · intro q hq
    rw [hlen] at hq
    have key : ∀ a n, (List.range' a n).all (checkMember fourOps 251
        (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport fourSteps) = true →
        a ≤ q → q < a + n → checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples
          fourSupport fourSteps q = true := fun a n h h₁ h₂ =>
      List.all_eq_true.1 h q (List.mem_range'_1.2 ⟨h₁, h₂⟩)
    rw [withInverseTables_fourPairs]
    obtain ⟨r, hr₁, hr₂, hr⟩ : ∃ r, 4 * r ≤ q ∧ q < 4 * r + 4 ∧ r < 63 :=
      ⟨q / 4, by omega, by omega, by omega⟩
    interval_cases r
    · exact key 0 4 fourSteps0_check_0 (by omega) (by omega)
    · exact key 4 4 fourSteps0_check_4 (by omega) (by omega)
    · exact key 8 4 fourSteps0_check_8 (by omega) (by omega)
    · exact key 12 4 fourSteps0_check_12 (by omega) (by omega)
    · exact key 16 4 fourSteps0_check_16 (by omega) (by omega)
    · exact key 20 4 fourSteps0_check_20 (by omega) (by omega)
    · exact key 24 4 fourSteps0_check_24 (by omega) (by omega)
    · exact key 28 4 fourSteps0_check_28 (by omega) (by omega)
    · exact key 32 4 fourSteps1_check_32 (by omega) (by omega)
    · exact key 36 4 fourSteps1_check_36 (by omega) (by omega)
    · exact key 40 4 fourSteps1_check_40 (by omega) (by omega)
    · exact key 44 4 fourSteps1_check_44 (by omega) (by omega)
    · exact key 48 4 fourSteps1_check_48 (by omega) (by omega)
    · exact key 52 4 fourSteps1_check_52 (by omega) (by omega)
    · exact key 56 4 fourSteps1_check_56 (by omega) (by omega)
    · exact key 60 4 fourSteps1_check_60 (by omega) (by omega)
    · exact key 64 4 fourSteps2_check_64 (by omega) (by omega)
    · exact key 68 4 fourSteps2_check_68 (by omega) (by omega)
    · exact key 72 4 fourSteps2_check_72 (by omega) (by omega)
    · exact key 76 4 fourSteps2_check_76 (by omega) (by omega)
    · exact key 80 4 fourSteps2_check_80 (by omega) (by omega)
    · exact key 84 4 fourSteps2_check_84 (by omega) (by omega)
    · exact key 88 4 fourSteps2_check_88 (by omega) (by omega)
    · exact key 92 4 fourSteps2_check_92 (by omega) (by omega)
    · exact key 96 4 fourSteps3_check_96 (by omega) (by omega)
    · exact key 100 4 fourSteps3_check_100 (by omega) (by omega)
    · exact key 104 4 fourSteps3_check_104 (by omega) (by omega)
    · exact key 108 4 fourSteps3_check_108 (by omega) (by omega)
    · exact key 112 4 fourSteps3_check_112 (by omega) (by omega)
    · exact key 116 4 fourSteps3_check_116 (by omega) (by omega)
    · exact key 120 4 fourSteps3_check_120 (by omega) (by omega)
    · exact key 124 4 fourSteps3_check_124 (by omega) (by omega)
    · exact key 128 4 fourSteps4_check_128 (by omega) (by omega)
    · exact key 132 4 fourSteps4_check_132 (by omega) (by omega)
    · exact key 136 4 fourSteps4_check_136 (by omega) (by omega)
    · exact key 140 4 fourSteps4_check_140 (by omega) (by omega)
    · exact key 144 4 fourSteps4_check_144 (by omega) (by omega)
    · exact key 148 4 fourSteps4_check_148 (by omega) (by omega)
    · exact key 152 4 fourSteps4_check_152 (by omega) (by omega)
    · exact key 156 4 fourSteps4_check_156 (by omega) (by omega)
    · exact key 160 4 fourSteps5_check_160 (by omega) (by omega)
    · exact key 164 4 fourSteps5_check_164 (by omega) (by omega)
    · exact key 168 4 fourSteps5_check_168 (by omega) (by omega)
    · exact key 172 4 fourSteps5_check_172 (by omega) (by omega)
    · exact key 176 4 fourSteps5_check_176 (by omega) (by omega)
    · exact key 180 4 fourSteps5_check_180 (by omega) (by omega)
    · exact key 184 4 fourSteps5_check_184 (by omega) (by omega)
    · exact key 188 4 fourSteps5_check_188 (by omega) (by omega)
    · exact key 192 4 fourSteps6_check_192 (by omega) (by omega)
    · exact key 196 4 fourSteps6_check_196 (by omega) (by omega)
    · exact key 200 4 fourSteps6_check_200 (by omega) (by omega)
    · exact key 204 4 fourSteps6_check_204 (by omega) (by omega)
    · exact key 208 4 fourSteps6_check_208 (by omega) (by omega)
    · exact key 212 4 fourSteps6_check_212 (by omega) (by omega)
    · exact key 216 4 fourSteps6_check_216 (by omega) (by omega)
    · exact key 220 4 fourSteps6_check_220 (by omega) (by omega)
    · exact key 224 4 fourSteps7_check_224 (by omega) (by omega)
    · exact key 228 4 fourSteps7_check_228 (by omega) (by omega)
    · exact key 232 4 fourSteps7_check_232 (by omega) (by omega)
    · exact key 236 4 fourSteps7_check_236 (by omega) (by omega)
    · exact key 240 4 fourSteps7_check_240 (by omega) (by omega)
    · exact key 244 4 fourSteps7_check_244 (by omega) (by omega)
    · exact key 248 3 fourSteps7_check_248 (by omega) (by omega)

/-- **In genus four the conjugates of the seed along the triples generate the word Torelli
group.** -/
theorem wordTorelli_le_triples_four :
    Johnson.wordTorelli 4 ≤ Handles.triples 4 (conjugateSet chainWords) := by
  set M := Subgroup.closure {φ | ∃ e ∈ fourGens, φ = program (withInverses fourAuts) e}
  have hM : M ≤ Handles.triples 4 (conjugateSet chainWords) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    have hlt : (fourPlaces.all fun p => decide (p < 251)) = true := by decide +kernel
    exact program_fourElements_mem (by simpa using List.all_eq_true.1 hlt p hp)
  have het : (fourGens ++ fourGens.map invWord).map
      (programTable 8 (withInverseTables fourPairs)) =
        fourPlaceBlocks.flatten.map (blockEntry (idTable 8) fourBlocks) := by
    rw [fourGens_eq, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    rw [Function.comp_apply, walkRec_eq, blockEntry_fourBlocks, ← fourBlocks_eq,
      show idTable 8 = programTable 8 (withInverseTables fourPairs) [] from rfl, List.getD_map]
  have hlen : (fourPlaceBlocks.flatten.map (blockEntry (idTable 8) fourBlocks)).length = 460 := by
    rw [List.length_map]
    decide +kernel
  have hN := program_stage_mem_normalizer (k := 4) tabled_fourPairs (M := M) het rfl hlen
    (look := fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    (fun i hi => by
      have hi' : i < fourPlaceBlocks.flatten.length := by
        rw [List.length_map] at hlen
        omega
      rw [blockEntry_eq 0 fourPlaceBlocks
        (by simpa using List.all_eq_true.1 fourBlocks_shape.2.2.1)
        (by simpa using List.all_eq_true.1 fourBlocks_shape.2.2.2)]
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (hlen.symm ▸ hi),
        List.getElem_map])
    (N := fourStages) (Ls := [fourEntries0, fourEntries1, fourEntries2, fourEntries3, fourEntries4,
      fourEntries5, fourEntries6, fourEntries7, fourEntries8]) (by
      intro s hs
      have : s < 9 := hs
      rw [withInverseTables_fourPairs]
      interval_cases s
      · exact checkStage_four_zero
      · exact checkStage_four_one
      · exact checkStage_four_two
      · exact checkStage_four_three
      · exact checkStage_four_four
      · exact checkStage_four_five
      · exact checkStage_four_six
      · exact checkStage_four_seven
      · exact checkStage_four_eight)
  refine le_trans (wordTorelli_le_of_normalizer (by omega) hN (fun φ hφ => ?_)
    (σ := program (withInverses (twistAuts 4)) [3, 9, 5, 5]) (program_mem ?_ _) ?_) hM
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hφ
    have hi' : i < 15 := by simpa [length_twistAuts] using hi
    have hc := List.all_eq_true.1 fourTwists_check i (List.mem_range.2 hi')
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, tableEq_iff,
      programRec_eq] at hc
    refine ⟨fourTwists.getD i [], hc.1, ?_⟩
    rw [program_eq (fun _ hj => gen_eq_one hj) closure_range_gen
      (represents_getD tabled_fourPairs.forall₂_withInverses)
      ((congrArg (programTable 8 · _) withInverseTables_fourPairs).trans
        (hc.2.trans (congrArg (programTable 8 · _) withInverseTables_fourPairs.symm)))]
    change (withInverses fourAuts).getD (2 * i) 1 * 1 = _
    rw [mul_one, fourAuts, genusAuts, List.append_assoc]
    exact withInverses_getD_two_mul _ _ hi
  · intro φ hφ
    simp only [withInverses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hφ
    obtain ⟨ψ, hψ, hφ⟩ := hφ
    obtain ⟨U, -, β, hβ, rfl⟩ : ∃ U ∈ neighbourList 4, ∃ β ∈ twistPairs.map TablePair.aut,
        Handles.ext U β = ψ := by
      simpa [twistAuts] using hψ
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hβ
    have h := Handles.ext_mem_wordStabilizer U (twistPairs_mem hP)
    rcases hφ with rfl | rfl
    · exact h
    · exact inv_mem h
  · have hfirst : Fin.succAboveOrderEmb (3 : Fin 4) = Handles.firstHandles (by omega : 3 ≤ 4) :=
      RelEmbedding.ext (by decide)
    rw [← Torelli.ext_firstHandles_bpMap (by omega : 3 ≤ 4) (by omega : 1 < 3), ← seedPair_aut,
      ← hfirst]
    have hr := fun w => represents_programTable (x := gen 4) (fun _ hi => gen_eq_one hi)
      (represents_getD (tabled_twistTables 4).forall₂_withInverses) w
    have h₁ := (hr [3, 9, 5, 5]).mul
      ((represents_extTable (Fin.succAboveOrderEmb (3 : Fin 4)) seedPair.represents).mul
        (hr (invWord [3, 9, 5, 5])))
    have h₂ := represents_programTable (x := gen 4) (fun _ hi => gen_eq_one hi)
      (represents_getD tabled_fourPairs.forall₂_withInverses) (fourGens.getD 0 [])
    rw [withInverseTables_fourPairs, eq_of_beq fourGens_zero] at h₂
    rw [mul_assoc, ← program_invWord, Represents.eq closure_range_gen h₁ h₂]
    refine Subgroup.subset_closure ⟨_, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide +kernel), Option.getD_some]
    exact List.getElem_mem _

end StableMappingClass.WordTable
