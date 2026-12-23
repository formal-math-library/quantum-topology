import Canon.Models.TangleStacking.InterchangeCompactSupport

open CategoryTheory MonoidalCategory

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- The monoidal category of ribbon tangles up to isotopy with compact support: the tensor product
concatenates words of labelled ends and juxtaposes classes of tangles, the unit is the empty word,
and the associator and unitors are `eqToIso` along the equalities of concatenated words. -/
instance instMonoidalCategoryTangObjCS : MonoidalCategory (TangObjCS Lab) :=
  monoidalCategoryCS interchangeCS

end TangleStacking

end
