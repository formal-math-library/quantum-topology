/-
The stage 4 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries4
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 4 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries4Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 fourEntries4Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `36` on are right. -/
theorem fourEntries4Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 fourEntries4Part1 36 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `69` on are right. -/
theorem fourEntries4Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 fourEntries4Part2 69 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `105` on are right. -/
theorem fourEntries4Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 fourEntries4Part3 105 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `141` on are right. -/
theorem fourEntries4Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 fourEntries4Part4 141 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `166` on are right. -/
theorem fourEntries4Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 fourEntries4Part5 166 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `192` on are right. -/
theorem fourEntries4Part6_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 fourEntries4Part6 192 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `4` normalises. -/
theorem checkStage_four_four : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 4 fourEntries4 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries4Part0_check rfl
      fourEntries4Part1_check) rfl
      fourEntries4Part2_check) rfl
      fourEntries4Part3_check) rfl
      fourEntries4Part4_check) rfl
      fourEntries4Part5_check) rfl
      fourEntries4Part6_check)
    (by decide +kernel)

end StableMappingClass.WordTable
