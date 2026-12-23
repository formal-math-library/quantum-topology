import Canon.Lemmas.CategoryTheory.Monoidal.LinearConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# The convolution product of framed sheaves

Let `x` be a point of a proper curve.  The triangulated category of sheaves on the framed prestack
of all finite subsets that contain `x` is symmetric monoidal for convolution, and the convolution
product is linear over the ground field.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedConvolution.monoidalCategory`,
  `SatakeTheory.CoarseFunctor.FramedConvolution.symmetricCategory`: the monoidal structure.
* `SatakeTheory.CoarseFunctor.FramedConvolution.monoidalLinear`: linearity.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
open LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor.FramedConvolution

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections} {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e))

instance [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {A B : FramedFamily x} (f : A ⟶ B) : ((framedPullbacks hm e he).map f).Additive :=
  inferInstanceAs (pullbackColourMap hm ((framedSpreads x e he).map f)).Additive

instance [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
    {A B : FramedFamily x} (f : A ⟶ B) : ((framedPullbacks hm e he).map f).Linear k :=
  linear_pullbackColourMap hm ((framedSpreads x e he).map f)

variable [IsProper X.hom]

/-- **The convolution product** of framed sheaves. -/
instance monoidalCategory : MonoidalCategory
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x)))) :=
  have := quasicategory_dgAlgebra k
  convolution (framedPullbacks (isCoCartesianFamily_moduleFamilyProj k) e he) (toColours _ _)

/-- The convolution product is symmetric. -/
instance symmetricCategory : SymmetricCategory
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x)))) :=
  have := quasicategory_dgAlgebra k
  symmetricConvolution (framedPullbacks (isCoCartesianFamily_moduleFamilyProj k) e he)
    (toColours _ _)

/-- The convolution product is additive. -/
instance monoidalPreadditive : MonoidalPreadditive
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x)))) :=
  have := quasicategory_dgAlgebra k
  monoidalPreadditive_convolution
    (framedPullbacks (isCoCartesianFamily_moduleFamilyProj k) e he) (toColours _ _)

/-- The convolution product is linear. -/
instance monoidalLinear : MonoidalLinear k
    (StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (FramedFamily.all x)))) :=
  have := quasicategory_dgAlgebra k
  monoidalLinear_convolution
    (framedPullbacks (isCoCartesianFamily_moduleFamilyProj k) e he) (toColours _ _)

end SatakeTheory.CoarseFunctor.FramedConvolution

end
