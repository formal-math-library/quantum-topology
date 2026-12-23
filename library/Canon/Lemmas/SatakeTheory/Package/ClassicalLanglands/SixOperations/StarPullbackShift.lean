import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.ClassicalLanglands.DModule.StarPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ComponentShiftPropertiesOperations

/-!
# The inverse image conjugated by duality as a shift

Let `f : X ⟶ Y` be a map whose derived inverse image commutes with duality on bounded complexes
with holonomic cohomology, as it does for projections.  Since duality turns componentwise shifts
round and is involutive on these complexes, `f^* = D f^! D` is there the derived inverse image
shifted by `dim Y − dim X` on each part.  So `f^* ⊣ f_*` on these complexes as soon as that
shifted inverse image is left adjoint to `f_*`.

## Main results

* `ClassicalLanglands.starPullbackShiftIso`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

omit [QuasiCompact X.hom] in
/-- Biduality is invertible on bounded complexes with holonomic cohomology. -/
theorem isIso_biduality_app_of_holonomicComplexes
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hM : holonomicComplexes X M) : IsIso ((biduality X).app M) :=
  isIso_biduality_app X M ⟨hM.1, fun i => (hM.2 i).1⟩

variable (f : X ⟶ Y)

/-- The derived inverse image shifted by `dim Y − dim X` on each part of `X`. -/
abbrev shiftedInverseImage :
    DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  derivedInverseImage f ⋙
    componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
      (iSup_dimensionPairLocus f) (-fun p => (p.1 : ℤ) - p.2)

variable (hdual : ∀ N, holonomicComplexes Y N → holonomicComplexes Y ((duality Y).obj (op N)))
  (hcomm : (holonomicComplexes Y).ι.op ⋙ (derivedInverseImage f).op ⋙ duality X ≅
    (holonomicComplexes Y).ι.op ⋙ duality Y ⋙ derivedInverseImage f)

/-- The inverse image conjugated by duality is a shift of the derived inverse image, where that
commutes with duality. -/
def starPullbackShiftIso :
    (holonomicComplexes Y).ι ⋙ starPullback f ≅
      (holonomicComplexes Y).ι ⋙ shiftedInverseImage f :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  haveI (N : (holonomicComplexes Y).FullSubcategory) :
      IsIso ((Functor.whiskerLeft (holonomicComplexes Y).ι (biduality Y)).app N) :=
    isIso_biduality_app_of_holonomicComplexes N.obj N.property
  haveI : IsIso (Functor.whiskerLeft (holonomicComplexes Y).ι (biduality Y)) :=
    NatIso.isIso_of_isIso_app _
  let S := componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
    (iSup_dimensionPairLocus f) (-fun p => (p.1 : ℤ) - p.2)
  let L := ((holonomicComplexes Y).lift ((holonomicComplexes Y).ι.op ⋙ duality Y)
    fun M => hdual M.unop.obj M.unop.property).rightOp
  Functor.isoWhiskerLeft ((holonomicComplexes Y).ι ⋙ (duality Y).rightOp ⋙
      (derivedInverseImage f).op)
      (dualityComponentShiftIso (pairwise_disjoint_dimensionPairLocus f)
        (iSup_dimensionPairLocus f) fun p => (p.1 : ℤ) - p.2) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft L hcomm) S ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight
      (asIso (Functor.whiskerLeft (holonomicComplexes Y).ι (biduality Y))).symm
        (derivedInverseImage f)) S

end SatakePackage.ClassicalLanglands
