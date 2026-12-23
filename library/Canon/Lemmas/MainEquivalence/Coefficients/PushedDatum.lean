import Canon.MainEquivalence.FreeAtlas

/-!
# Coefficient data along a change of the type

A coefficient depends on a family of bundles for `M`, its type. A base change of the type gives data
of the same kind.

## Main definitions

* `MainEquivalence.CoefficientDatum.push`: the data for a base change of the type.
* `MainEquivalence.CoefficientDatum.toPush`: the base change of the data.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory.BunPicard

namespace MainEquivalence.CoefficientDatum

variable {k : Type u} [CommRing k] {X P M G : Over (Spec (.of k))} [GrpObj P] [GrpObj M] [GrpObj G]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {L : StackLine (bunStack X G)} (D : CoefficientDatum π j L) {V : BunPoint X M} (m : D.type ⟶ V)

/-- The data for a base change of the type. -/
@[simps]
def push : CoefficientDatum π j L where
  type := V
  point := StructuredArrow.map m ⋙ D.point
  iso := Functor.isoWhiskerLeft (StructuredArrow.map m) D.iso
  function E := D.function ((StructuredArrow.map m).obj E)
  map_function f := D.map_function ((StructuredArrow.map m).map f)

/-- The base change of the data. -/
@[simps]
def toPush : D.Hom (D.push m) where
  type := m
  point := Iso.refl _
  toPoint_map _ := (congrArg (_ ≫ ·) ((squareRootGerbe L).p.map_id _)).trans (Category.comp_id _)
  function_map _ := rfl

end MainEquivalence.CoefficientDatum

end
