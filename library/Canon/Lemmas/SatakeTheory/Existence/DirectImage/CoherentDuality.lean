import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjection
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityShift

/-!
# Duality and shifted inverse images of coherent complexes along smooth maps

Let `f : X ⟶ Y` be smooth of relative dimension `d`.  Duality commutes with the inverse image on
the bounded complexes with coherent cohomology, not only on the holonomic ones; with shifts, it
takes `Lf^*[d]` to `Lf^*[-d]`.

## Main results

* `SatakeTheory.nonempty_duality_shiftedInverseImage_iso`
-/

noncomputable section

universe w w' u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite ClassicalLanglands DerivedCategory

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]
  {P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))}

/-- Duality takes `Lf^*[d]` to `Lf^*[-d]` on bounded complexes with coherent cohomology. -/
theorem nonempty_duality_shiftedInverseImage_iso
    (hP : P ≤ boundedHomologyIn (IsCoherentDModule (X := Y))) :
    Nonempty (P.ι.op ⋙ duality Y ⋙ derivedInverseImage f ⋙ shiftFunctor _ (-(d : ℤ)) ≅
      P.ι.op ⋙ (derivedInverseImage f ⋙ shiftFunctor _ (d : ℤ)).op ⋙ duality X) := by
  obtain ⟨γ⟩ := nonempty_duality_derivedInverseImage_iso f d hP
  exact ⟨Functor.isoWhiskerRight γ (shiftFunctor _ (-(d : ℤ))) ≪≫
    Functor.isoWhiskerLeft (P.ι.op ⋙ (derivedInverseImage f).op) (dualityShiftIso X d).symm⟩

end SatakeTheory

end
