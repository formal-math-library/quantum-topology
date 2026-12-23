/-
The associator of a dicategory object in terms of companions.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.Associator
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.AssociatorCanonical
import Canon.Lemmas.StatementNotions.Tricategory.AssociatorCompanions

/-!
# The associator and companions

The associator of the tricategory of a dicategory object comes from squares in the bicategories of
morphisms with their companion systems.

## Main definitions

* `StatementNotions.HomBicategory.associatorCompanions C`: the data of the associator.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults AlgebraicTricategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} (C : Dicategory K)

/-- The squares of the associator. -/
def assocNatural (a b c d : ZeroCell C) : (companions C a d).Natural
    (assocSource (composition C) a b c d) (assocTarget (composition C) a b c d) where
  app X := assocTight X.1.1 X.1.2 X.2
  core f := some (assocCell f.1.1 f.1.2 f.2)
  isOver f := ⟨rfl, isOver_assocCell f.1.1 f.1.2 f.2⟩
  naturality₂ x := assocSquare_naturality x.1.1 x.1.2 x.2
  naturality_id X := assocSquare_id X.1.1 X.1.2 X.2
  naturality_comp f g := assocSquare_comp f.1.1 g.1.1 f.1.2 g.1.2 f.2 g.2

/-- The data of the associator. -/
def associatorCompanions : AssociatorCompanions (companions C) (composition C) where
  assoc := assocNatural C
  exists_equivalence X := exists_equivalence_of_isIso (assocOne X.1.1 X.1.2 X.2)
  assoc_canonical φ ψ χ := isCanonical_companionCell rfl _ (markedArrow_comp_assocCell
    ((companions C _ _).companion φ) ((companions C _ _).companion ψ)
    ((companions C _ _).companion χ))
  pentagon_app A B D E := assocTight_pentagon A B D E
  pentagon_core f g h k := core_pentagon f g h k

end StatementNotions.HomBicategory
