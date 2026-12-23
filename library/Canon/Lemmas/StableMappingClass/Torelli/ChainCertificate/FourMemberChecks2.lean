/-
The steps of membership from the place 64 on are right.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourBase
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData

/-!
# Membership, check of part 2

The steps in `fourSteps2` pass the check.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The steps from the place `64` on are right. -/
theorem fourSteps2_check_64 :
    (List.range' 64 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `68` on are right. -/
theorem fourSteps2_check_68 :
    (List.range' 68 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `72` on are right. -/
theorem fourSteps2_check_72 :
    (List.range' 72 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `76` on are right. -/
theorem fourSteps2_check_76 :
    (List.range' 76 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `80` on are right. -/
theorem fourSteps2_check_80 :
    (List.range' 80 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `84` on are right. -/
theorem fourSteps2_check_84 :
    (List.range' 84 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `88` on are right. -/
theorem fourSteps2_check_88 :
    (List.range' 88 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `92` on are right. -/
theorem fourSteps2_check_92 :
    (List.range' 92 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

end StableMappingClass.WordTable
