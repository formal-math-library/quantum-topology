import Canon.Lemmas.SatakeTheory.Tori.Localisation.FibreMarks
import Canon.Lemmas.SatakeTheory.Tori.Localisation.RelabelledSystems
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionsOverFibre

/-!
# Sheaves with marked points as sections over further labels

A sheaf on local systems with a finite subset of the curve and `n` marks in it restricts to the
tuples of points whose labels are under the `n` marks.  So it gives a section of the spectral family
over the non-empty finite sets of labels under those of the module alone with `n` labels.

## Main definitions

* `SatakeTheory.markedSections`: the sections of a sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsTheory.SpectralFibration

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k) (n : ℕ)

/-- The values of a sheaf on local systems with marks at the tuples with labels under the marks. -/
def markedReading :
    (Prestack.QCoh (Prestack.prod (localSystems X W) (markedRan X (ULift.{u} (Fin n)))) :
      SSet.{u + 1}) ⊗ nerve (LabelledOperator.proj.{u + 1}.Fiber (PlainOperator.moduleObject n)) ⟶
        spectralFamily X W :=
  reading (dgOperations X W) (dgAlgebrasOf X W) (moduleFamilyProj k) (Prestack.dgPoints.algebra _)
    (LabelledOperator.underMarks n).hasOnePosition
    ((LabelledOperator.underMarks n).toRan X W (LabelledOperator.keepsLabels_underModule n))
    ((LabelledOperator.underMarks n).toRan_algebra X W _)

/-- **The sections of a sheaf** on local systems with a finite subset and `n` marks, over the
non-empty finite sets of labels under the marks. -/
def markedSections :
    (Prestack.QCoh (Prestack.prod (localSystems X W) (markedRan X (ULift.{u} (Fin n)))) :
      SSet.{u + 1}) ⟶ fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
        (pullback.snd (pullback.snd (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
          (nerveMap LabelledOperator.relabel))) (nerveEquiv.symm (PlainOperator.moduleObject n)) :=
  SectionFamily.overFiber
    (toRelabelled (fst _ _ ≫ nerveMap Functor.Fiber.fiberInclusion)
      ((β_ _ _).hom ≫ markedReading X W n) rfl) (pullback.lift_snd _ _ _)

end SatakeTheory

end
