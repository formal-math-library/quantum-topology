/-
The steps of membership from the place 128 on are right.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourBase
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData

/-!
# Membership, check of part 4

The steps in `fourSteps4` pass the check.
-/

noncomputable section

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The steps from the place `128` on are right. -/
theorem fourSteps4_check_128 :
    (List.range' 128 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `132` on are right. -/
theorem fourSteps4_check_132 :
    (List.range' 132 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `136` on are right. -/
theorem fourSteps4_check_136 :
    (List.range' 136 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `140` on are right. -/
theorem fourSteps4_check_140 :
    (List.range' 140 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `144` on are right. -/
theorem fourSteps4_check_144 :
    (List.range' 144 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `148` on are right. -/
theorem fourSteps4_check_148 :
    (List.range' 148 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `152` on are right. -/
theorem fourSteps4_check_152 :
    (List.range' 152 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The steps from the place `156` on are right. -/
theorem fourSteps4_check_156 :
    (List.range' 156 4).all
      (checkMember fourOps 251 (blockEntry (idTable 8) fourBlocks) fourTriples fourSupport
        fourSteps) = true := by
  decide +kernel

end StableMappingClass.WordTable
