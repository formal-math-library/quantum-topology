import Canon.LanglandsStatement.Hecke.Restriction
import Canon.Lemmas.ClassicalLanglands.GraphsIdeal
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.UnitChains

/-!
# Modifications that are glued by a cocharacter

A modification of a bundle on a curve at a tuple of points is glued by a cocharacter `κ` if it is,
in frames of the two bundles on the disc around the points, the value of `κ` at the product of
equations of the points.  The points may meet.

## Main definitions

* `MainEquivalence.IsDiscEquation`: equations of the points of a tuple.
* `MainEquivalence.IsGluedBy`: the modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement HopfAlgebra
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Type} [Fintype ι]

/-- The restriction of functions from the disc around a tuple to the punctured disc. -/
@[reducible] def offPoints {R : CommAlgCat.{u} k} (x : ι → (testScheme R ⟶ X)) :
    functionsFunctor.obj (tupleDisc x ∅) ⟶ functionsFunctor.obj (tupleDisc x Set.univ) :=
  functionsFunctor.map (tupleDiscHom (𝟙 R)
    (fun i => by rw [PuncturedDiscData.testHom_id, Category.id_comp]) (Set.subset_univ ∅))

/-- The functions `f i` on the disc around a tuple are equations of its points. -/
def IsDiscEquation {R : CommAlgCat.{u} k} (x : ULift.{u} ι → (testScheme R ⟶ X))
    (f : ι → functionsFunctor.obj (tupleDisc (x ∘ ULift.up) ∅)) : Prop :=
  ∀ i, (graphsIdeal fun _ : PUnit.{u + 1} => x ⟨i⟩).comap (tupleDiscToCurve x).left =
    .ofIdealTop (Ideal.span {(Scheme.ΓSpecIso _).inv (f i)})

/-- A modification is *glued by* the cocharacter `κ` at its points: its bundles have sections on the
disc around the points, and off the points the first one, moved by the value of `κ` at the product
of equations of the points, goes to the second one. -/
def IsGluedBy (T : BorelTorus k H Λ) (κ : Λ →+ ℤ)
    (C : HeckePoint X (hopfGroup k H) (ULift.{u} ι)) : Prop :=
  ∃ (f : ι → functionsFunctor.obj (tupleDisc (C.points ∘ ULift.up) ∅))
    (v : (functionsFunctor.obj (tupleDisc (C.points ∘ ULift.up) Set.univ) : Type u)ˣ)
    (s : tupleDiscScheme (C.points ∘ ULift.up) ∅ ⟶ C.source.tot)
    (t : tupleDiscScheme (C.points ∘ ULift.up) ∅ ⟶ C.target.tot)
    (w : tupleDiscScheme (C.points ∘ ULift.up) Set.univ ⟶
      (C.source.pullback (graphsComplementι C.points)).tot),
    IsDiscEquation C.points f ∧ (offPoints (C.points ∘ ULift.up)).hom (∏ i, f i) = v ∧
      s ≫ C.source.proj = tupleDiscToCurve C.points ∧
      t ≫ C.target.proj = tupleDiscToCurve C.points ∧
      w ≫ C.source.pullbackFst _ = tuplePuncture (C.points ∘ ULift.up) ≫ s ∧
      (lift w (cocharacterPoint T κ v) ≫ (C.source.pullback _).act) ≫
          C.modification.hom.hom ≫ C.target.pullbackFst _ =
        tuplePuncture (C.points ∘ ULift.up) ≫ t

end MainEquivalence

end
