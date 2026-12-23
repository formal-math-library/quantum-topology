/-
The steps of membership from the place 0 on are right.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourBase
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData

/-!
# Membership, check of part 0

The steps in `fourSteps0` pass the check.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The steps from the place `0` on are right. -/
theorem fourSteps0_check_0 :
    (List.range' 0 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `4` on are right. -/
theorem fourSteps0_check_4 :
    (List.range' 4 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `8` on are right. -/
theorem fourSteps0_check_8 :
    (List.range' 8 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `12` on are right. -/
theorem fourSteps0_check_12 :
    (List.range' 12 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `16` on are right. -/
theorem fourSteps0_check_16 :
    (List.range' 16 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `20` on are right. -/
theorem fourSteps0_check_20 :
    (List.range' 20 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `24` on are right. -/
theorem fourSteps0_check_24 :
    (List.range' 24 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `28` on are right. -/
theorem fourSteps0_check_28 :
    (List.range' 28 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

end StableMappingClass.WordTable
