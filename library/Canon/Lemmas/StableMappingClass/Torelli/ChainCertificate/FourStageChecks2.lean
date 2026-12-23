/-
The stage 2 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries2
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 2 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries2Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 fourEntries2Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `40` on are right. -/
theorem fourEntries2Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 fourEntries2Part1 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `73` on are right. -/
theorem fourEntries2Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 fourEntries2Part2 73 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `108` on are right. -/
theorem fourEntries2Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 fourEntries2Part3 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `150` on are right. -/
theorem fourEntries2Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 fourEntries2Part4 150 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `175` on are right. -/
theorem fourEntries2Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 fourEntries2Part5 175 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `200` on are right. -/
theorem fourEntries2Part6_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 fourEntries2Part6 200 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `2` normalises. -/
theorem checkStage_four_two : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 2 fourEntries2 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries2Part0_check rfl
      fourEntries2Part1_check) rfl
      fourEntries2Part2_check) rfl
      fourEntries2Part3_check) rfl
      fourEntries2Part4_check) rfl
      fourEntries2Part5_check) rfl
      fourEntries2Part6_check)
    (by decide +kernel)

end StableMappingClass.WordTable
