import Canon.Models.CoherentNerve.Join
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem

universe u

namespace SSet

/-- The nerve `kanComplexNerve` of the simplicial category of Kan complexes is a
quasi-category (HTT 1.1.5.10, 1.2.16.1). -/
theorem quasicategory_kanComplexNerve : kanComplexNerve.{u}.Quasicategory :=
  Canon.Models.CoherentNerve.quasicategory_kanComplexNerve.{u}

end SSet
