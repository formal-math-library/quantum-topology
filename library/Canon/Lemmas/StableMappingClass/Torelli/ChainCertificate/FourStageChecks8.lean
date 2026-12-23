/-
The stage 8 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries8
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 8 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries8Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `32` on are right. -/
theorem fourEntries8Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part1 32 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `52` on are right. -/
theorem fourEntries8Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part2 52 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `69` on are right. -/
theorem fourEntries8Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part3 69 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `96` on are right. -/
theorem fourEntries8Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part4 96 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `104` on are right. -/
theorem fourEntries8Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part5 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `116` on are right. -/
theorem fourEntries8Part6_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part6 116 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `123` on are right. -/
theorem fourEntries8Part7_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part7 123 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `130` on are right. -/
theorem fourEntries8Part8_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part8 130 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `158` on are right. -/
theorem fourEntries8Part9_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part9 158 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `190` on are right. -/
theorem fourEntries8Part10_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part10 190 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `204` on are right. -/
theorem fourEntries8Part11_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part11 204 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `208` on are right. -/
theorem fourEntries8Part12_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part12 208 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `213` on are right. -/
theorem fourEntries8Part13_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part13 213 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `218` on are right. -/
theorem fourEntries8Part14_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part14 218 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `222` on are right. -/
theorem fourEntries8Part15_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part15 222 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `227` on are right. -/
theorem fourEntries8Part16_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part16 227 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `232` on are right. -/
theorem fourEntries8Part17_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part17 232 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `236` on are right. -/
theorem fourEntries8Part18_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part18 236 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `242` on are right. -/
theorem fourEntries8Part19_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part19 242 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `251` on are right. -/
theorem fourEntries8Part20_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part20 251 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `287` on are right. -/
theorem fourEntries8Part21_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 fourEntries8Part21 287 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `8` normalises. -/
theorem checkStage_four_eight : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 8 fourEntries8 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries8Part0_check rfl
      fourEntries8Part1_check) rfl
      fourEntries8Part2_check) rfl
      fourEntries8Part3_check) rfl
      fourEntries8Part4_check) rfl
      fourEntries8Part5_check) rfl
      fourEntries8Part6_check) rfl
      fourEntries8Part7_check) rfl
      fourEntries8Part8_check) rfl
      fourEntries8Part9_check) rfl
      fourEntries8Part10_check) rfl
      fourEntries8Part11_check) rfl
      fourEntries8Part12_check) rfl
      fourEntries8Part13_check) rfl
      fourEntries8Part14_check) rfl
      fourEntries8Part15_check) rfl
      fourEntries8Part16_check) rfl
      fourEntries8Part17_check) rfl
      fourEntries8Part18_check) rfl
      fourEntries8Part19_check) rfl
      fourEntries8Part20_check) rfl
      fourEntries8Part21_check)
    (by decide +kernel)

end StableMappingClass.WordTable
