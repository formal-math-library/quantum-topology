import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BasePoint
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Point
import Canon.StatementNotions.WebsterWilliamson.LisseEtale

/-!
# The lisse-étale site of a point

The spectrum of the field is the last object of the lisse-étale site of a point.

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale.base k F`: the spectrum of the field `F`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

theorem isPoint_basePoint (k : Type) [Field k] : (basePoint k).IsPoint := fun _ _ _ ↦
  ⟨inferInstanceAs (Nonempty PUnit), fun _ _ ↦
    ⟨1, Subsingleton.elim (α := PUnit) _ _, fun _ _ ↦ Subsingleton.elim (α := PUnit) _ _⟩⟩

namespace LisseEtale

variable (k : Type) [Field k] (F : Type) [Field F] [Algebra k F] [Algebra.IsSeparable k F]

/-- The spectrum of the field `F`, as a scheme over the point. -/
def base : LisseEtale (basePoint k) F :=
  ⟨⟨.of k F, AlgHom.id k F, PUnit.unit⟩, .id F, by
    have : Algebra.FormallyEtale k F := .of_isSeparable k F
    exact (isPoint_basePoint k).isSmooth (A := F) _⟩

variable {k F}

/-- The map from a scheme over the point to the spectrum of the field. -/
def toBase (p : LisseEtale (basePoint k) F) : p ⟶ base k F :=
  .mk (q := base k F) p.structureMap (AlgHom.comp_id _) PUnit.unit rfl

end LisseEtale

end WebsterWilliamson.QuotientStack
