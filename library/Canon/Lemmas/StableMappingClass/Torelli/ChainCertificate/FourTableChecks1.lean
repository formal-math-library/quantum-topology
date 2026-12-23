/-
The tables of the derived elements from the place 128 on are right.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.KernelTables

/-!
# Element tables, check of part 1

The tables in `fourTables1` are those of the programs of the elements and their inverses.
-/

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The tables from the place `128` on are right. -/
theorem fourTables1_eq :
    (((fourSteps.map MemberStep.element ++ (fourSteps.map MemberStep.element).map invWord).drop
      128).take 128).map (programRec 8 fourOps) = fourTables1 := by
  decide +kernel

end StableMappingClass.WordTable
