/-
The stage 3 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries3
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 3 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries3Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 fourEntries3Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `40` on are right. -/
theorem fourEntries3Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 fourEntries3Part1 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `68` on are right. -/
theorem fourEntries3Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 fourEntries3Part2 68 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `108` on are right. -/
theorem fourEntries3Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 fourEntries3Part3 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `144` on are right. -/
theorem fourEntries3Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 fourEntries3Part4 144 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `169` on are right. -/
theorem fourEntries3Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 fourEntries3Part5 169 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `191` on are right. -/
theorem fourEntries3Part6_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 fourEntries3Part6 191 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `3` normalises. -/
theorem checkStage_four_three : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 3 fourEntries3 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries3Part0_check rfl
      fourEntries3Part1_check) rfl
      fourEntries3Part2_check) rfl
      fourEntries3Part3_check) rfl
      fourEntries3Part4_check) rfl
      fourEntries3Part5_check) rfl
      fourEntries3Part6_check)
    (by decide +kernel)

end StableMappingClass.WordTable
