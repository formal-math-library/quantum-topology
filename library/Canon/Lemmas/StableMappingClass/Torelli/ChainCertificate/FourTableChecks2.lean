/-
The tables of the derived elements from the place 256 on are right.
-/
import Canon.Lemmas.StableMappingClass.Torelli.ChainCertificate.FourData
import Canon.Lemmas.StableMappingClass.Torelli.KernelTables

/-!
# Element tables, check of part 2

The tables in `fourTables2` are those of the programs of the elements and their inverses.
-/

namespace StableMappingClass.WordTable

set_option maxRecDepth 100000 in
/-- The tables from the place `256` on are right. -/
theorem fourTables2_eq :
    (((fourSteps.map MemberStep.element ++ (fourSteps.map MemberStep.element).map invWord).drop
      256).take 128).map (programRec 8 fourOps) = fourTables2 := by
  decide +kernel

end StableMappingClass.WordTable
