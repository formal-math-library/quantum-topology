import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Constant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.GluedContexts
import Canon.Lemmas.StatementNotions.Supercohomology.SuperspaceComponents

/-!
# Strings of Witt equivalences between super vector spaces

The connective cover of the Witt space consists of the strings of Witt equivalences between braided
fusion categories that are equivalent to super vector spaces.

## Main definitions

* `StatementNotions.contexts`: the contexts on finite sets with the parity.
* `StatementNotions.isSuper`: the contexts on one object that is a copy of super vector spaces.
* `StatementNotions.superContexts`: the contexts all of whose objects are such copies.

## Main results

* `StatementNotions.isEquivariantWeakEquivalence_toWittCover`: they are the connective cover.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion WittContext
open FurtherProofs FurtherProofs.FiniteSets FurtherProofs.MultifusionClassification
open ComplementaryLemmas.SuperFusion (smallSuper)
open ShortProofs.HigherFusion.WittVertices (toContextUnit)

namespace StatementNotions

/-- The contexts on finite sets with the parity. -/
noncomputable def contexts : FiniteSetsᵒᵖ ⥤ InvolutiveCat.{1} where
  obj S :=
    { carrier := WittContext.{0, 0} ℂ S.unop.last
      involution := WittContext.parityAction S.unop.last }
  map f := ⟨WittContext.reindex f.unop, fun _ => rfl⟩
  map_id S := Subtype.ext (reindex_wittContext_id ℂ S.unop.last)
  map_comp f g := Subtype.ext (reindex_wittContext_comp ℂ g.unop f.unop)

/-- The contexts on one object that is a copy of super vector spaces. -/
def isSuper : ObjectProperty (contexts.obj (op ⟨0⟩)).carrier :=
  fun X : WittContext.{0, 0} ℂ 0 => (X.1.central.fn 0).IsEquivalence

theorem isSuper_iff_of_hom {X Y : WittContext.{0, 0} ℂ 0} (f : X ⟶ Y) : isSuper X ↔ isSuper Y :=
  BimoduleContext.isEquivalence_central_iff (.of_hom ((BimoduleContext.ofWitt ℂ 0).map f)) 0

theorem isSuper_smallSuper : isSuper (Delooping.context (smallSuper ℂ)) := by
  have : (smallSuper ℂ).embedding.IsEquivalence := { }
  let f := toContextUnit (smallSuper ℂ)
  have : f.functor.IsEquivalence := f.equivalence.2.2
  exact (Functor.isEquivalence_iff_of_iso f.iso).1 (Functor.isEquivalence_trans _ _)

/-- Copies of super vector spaces are Witt equivalent. -/
theorem zigzag_of_isSuper (X Y : WittContext.{0, 0} ℂ 0) (hX : isSuper X) (hY : isSuper Y) :
    Zigzag X Y :=
  zigzag_of_isEquivalence X Y (fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0])
    fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0]

theorem component_of_isSuper (X : WittContext.{0, 0} ℂ 0) (hX : isSuper X) :
    classOf contexts X = component (Delooping.context (smallSuper ℂ)) :=
  classOf_eq_of_zigzag contexts (zigzag_of_isSuper _ _ hX isSuper_smallSuper)

/-- The contexts of super vector spaces, as a simplicial category with an involution. -/
noncomputable def superContexts : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{1} :=
  ofSimplex.op ⋙ part contexts isSuper

/-- The contexts of super vector spaces in the connective cover of the Witt space. -/
noncomputable def toWittCover :
    Superspace.diagonal.obj (superContexts ⋙ InvolutiveCat.superspace) ⟶ wittCover :=
  Superspace.liftComponent (superspaceι contexts isSuper) _
    (classOf_eq contexts component_of_isSuper)

/-- **The contexts of super vector spaces are the connective cover** of the Witt space. -/
theorem isEquivariantWeakEquivalence_toWittCover : IsEquivariantWeakEquivalence toWittCover :=
  isEquivariantWeakEquivalence_liftComponent contexts (gluesUpToHomotopy ℂ)
    (fun f => isSuper_iff_of_hom f) component_of_isSuper zigzag_of_isSuper _ isSuper_smallSuper

end StatementNotions
