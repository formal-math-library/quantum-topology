import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyRing

/-!
# The inverse image of a constant sheaf

The inverse image of a constant sheaf is constant.
-/

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable (k : Type u) [CommRing k]

/-- The inverse image of a constant sheaf is constant. -/
def pullbackConstantSheafIso {X Y : TopCat.{u}} (f : X ⟶ Y) :
    constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{u} k) ⋙ TopCat.Sheaf.pullback _ f ≅
      constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) :=
  ((constantSheafAdj _ _ isTerminalTop).comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction _ f)).leftAdjointUniq
      (constantSheafAdj _ _ isTerminalTop)

end StatementNotions.WebsterWilliamson
