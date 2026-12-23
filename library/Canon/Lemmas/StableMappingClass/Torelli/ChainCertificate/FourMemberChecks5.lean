/-
The steps of membership from the place 160 on are right.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourBase
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData

/-!
# Membership, check of part 5

The steps in `fourSteps5` pass the check.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The steps from the place `160` on are right. -/
theorem fourSteps5_check_160 :
    (List.range' 160 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `164` on are right. -/
theorem fourSteps5_check_164 :
    (List.range' 164 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `168` on are right. -/
theorem fourSteps5_check_168 :
    (List.range' 168 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `172` on are right. -/
theorem fourSteps5_check_172 :
    (List.range' 172 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `176` on are right. -/
theorem fourSteps5_check_176 :
    (List.range' 176 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `180` on are right. -/
theorem fourSteps5_check_180 :
    (List.range' 180 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `184` on are right. -/
theorem fourSteps5_check_184 :
    (List.range' 184 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `188` on are right. -/
theorem fourSteps5_check_188 :
    (List.range' 188 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

end StableMappingClass.WordTable
