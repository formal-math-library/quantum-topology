/-
The stage 6 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries6
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 6 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries6Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 6 fourEntries6 fourEntries6Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `40` on are right. -/
theorem fourEntries6Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 6 fourEntries6 fourEntries6Part1 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `75` on are right. -/
theorem fourEntries6Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 6 fourEntries6 fourEntries6Part2 75 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `123` on are right. -/
theorem fourEntries6Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 6 fourEntries6 fourEntries6Part3 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `154` on are right. -/
theorem fourEntries6Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 6 fourEntries6 fourEntries6Part4 154 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `187` on are right. -/
theorem fourEntries6Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 6 fourEntries6 fourEntries6Part5 187 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `6` normalises. -/
theorem checkStage_four_six : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 6 fourEntries6 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries6Part0_check rfl
      fourEntries6Part1_check) rfl
      fourEntries6Part2_check) rfl
      fourEntries6Part3_check) rfl
      fourEntries6Part4_check) rfl
      fourEntries6Part5_check)
    (by decide +kernel)

end StableMappingClass.WordTable
