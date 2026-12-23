/-
The stage 7 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries7
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 7 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries7Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `31` on are right. -/
theorem fourEntries7Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part1 31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `63` on are right. -/
theorem fourEntries7Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part2 63 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `92` on are right. -/
theorem fourEntries7Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part3 92 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `138` on are right. -/
theorem fourEntries7Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part4 138 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `159` on are right. -/
theorem fourEntries7Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part5 159 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `182` on are right. -/
theorem fourEntries7Part6_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part6 182 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `216` on are right. -/
theorem fourEntries7Part7_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part7 216 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `230` on are right. -/
theorem fourEntries7Part8_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 fourEntries7Part8 230 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `7` normalises. -/
theorem checkStage_four_seven : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 7 fourEntries7 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries7Part0_check rfl
      fourEntries7Part1_check) rfl
      fourEntries7Part2_check) rfl
      fourEntries7Part3_check) rfl
      fourEntries7Part4_check) rfl
      fourEntries7Part5_check) rfl
      fourEntries7Part6_check) rfl
      fourEntries7Part7_check) rfl
      fourEntries7Part8_check)
    (by decide +kernel)

end StableMappingClass.WordTable
