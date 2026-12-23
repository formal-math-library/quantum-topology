/-
The stage 5 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries5
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 5 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries5Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 5 fourEntries5 fourEntries5Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `39` on are right. -/
theorem fourEntries5Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 5 fourEntries5 fourEntries5Part1 39 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `74` on are right. -/
theorem fourEntries5Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 5 fourEntries5 fourEntries5Part2 74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `127` on are right. -/
theorem fourEntries5Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 5 fourEntries5 fourEntries5Part3 127 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `155` on are right. -/
theorem fourEntries5Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 5 fourEntries5 fourEntries5Part4 155 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `188` on are right. -/
theorem fourEntries5Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 5 fourEntries5 fourEntries5Part5 188 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `5` normalises. -/
theorem checkStage_four_five : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 5 fourEntries5 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries5Part0_check rfl
      fourEntries5Part1_check) rfl
      fourEntries5Part2_check) rfl
      fourEntries5Part3_check) rfl
      fourEntries5Part4_check) rfl
      fourEntries5Part5_check)
    (by decide +kernel)

end StableMappingClass.WordTable
