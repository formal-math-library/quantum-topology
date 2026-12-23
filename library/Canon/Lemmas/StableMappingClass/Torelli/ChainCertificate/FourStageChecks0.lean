/-
The stage 0 of genus four normalises.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourEntries0
import Canon.Lemmas.StableMappingClass.Torelli.NormaliserChecks

/-!
# Stage 0 of genus four

The entries of the stage pass the check against the tables of the generators, and the keys of all
conjugates follow from them.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The entries from the place `0` on are right. -/
theorem fourEntries0Part0_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 0 fourEntries0 fourEntries0Part0 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `64` on are right. -/
theorem fourEntries0Part1_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 0 fourEntries0 fourEntries0Part1 64 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `77` on are right. -/
theorem fourEntries0Part2_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 0 fourEntries0 fourEntries0Part2 77 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `108` on are right. -/
theorem fourEntries0Part3_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 0 fourEntries0 fourEntries0Part3 108 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `184` on are right. -/
theorem fourEntries0Part4_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 0 fourEntries0 fourEntries0Part4 184 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The entries from the place `195` on are right. -/
theorem fourEntries0Part5_check : checkEntries 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 0 fourEntries0 fourEntries0Part5 195 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The stage `0` normalises. -/
theorem checkStage_four_zero : checkStage 8 fourOps 460
    (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
    fourStages 0 fourEntries0 = true :=
  checkStage_of_entries
    (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append (checkEntries_append fourEntries0Part0_check rfl
      fourEntries0Part1_check) rfl
      fourEntries0Part2_check) rfl
      fourEntries0Part3_check) rfl
      fourEntries0Part4_check) rfl
      fourEntries0Part5_check)
    (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The stage `0` does not fix the generator `217`: it takes it to the generator `218`.  So the
entry with the key `434` names `218`, and an entry that names `217` there would be wrong. -/
theorem fourEntries0_at_434 :
    fourEntries0.getD 217 (0, []) = (434, [([], 218)]) ∧
    checkEntry 8 fourOps 460
      (fun i => blockEntry (idTable 8) fourBlocks (blockEntry 0 fourPlaceBlocks i))
      fourStages 0 fourEntries0 (434, [([], 217)]) 217 = false := by
  decide +kernel

end StableMappingClass.WordTable
