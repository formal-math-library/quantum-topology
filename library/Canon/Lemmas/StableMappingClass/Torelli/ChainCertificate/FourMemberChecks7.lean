/-
The steps of membership from the place 224 on are right.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourBase
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData

/-!
# Membership, check of part 7

The steps in `fourSteps7` pass the check.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The steps from the place `224` on are right. -/
theorem fourSteps7_check_224 :
    (List.range' 224 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `228` on are right. -/
theorem fourSteps7_check_228 :
    (List.range' 228 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `232` on are right. -/
theorem fourSteps7_check_232 :
    (List.range' 232 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `236` on are right. -/
theorem fourSteps7_check_236 :
    (List.range' 236 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `240` on are right. -/
theorem fourSteps7_check_240 :
    (List.range' 240 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `244` on are right. -/
theorem fourSteps7_check_244 :
    (List.range' 244 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `248` on are right. -/
theorem fourSteps7_check_248 :
    (List.range' 248 3).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

end StableMappingClass.WordTable
