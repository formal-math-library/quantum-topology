/-
The stage 1 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries1
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 1 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries1Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 fourEntries1Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `30` on are right. -/
theorem fourEntries1Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 fourEntries1Part1 30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `62` on are right. -/
theorem fourEntries1Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 fourEntries1Part2 62 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `104` on are right. -/
theorem fourEntries1Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 fourEntries1Part3 104 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `151` on are right. -/
theorem fourEntries1Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 fourEntries1Part4 151 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `169` on are right. -/
theorem fourEntries1Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 fourEntries1Part5 169 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `182` on are right. -/
theorem fourEntries1Part6_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 fourEntries1Part6 182 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `1` normalises. -/
theorem checkStage_four_one : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 1 fourEntries1 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries1Part0_check rfl
      fourEntries1Part1_check) rfl
      fourEntries1Part2_check) rfl
      fourEntries1Part3_check) rfl
      fourEntries1Part4_check) rfl
      fourEntries1Part5_check) rfl
      fourEntries1Part6_check)
    (by decide +kernel)

end StableMappingClass.WordTable
