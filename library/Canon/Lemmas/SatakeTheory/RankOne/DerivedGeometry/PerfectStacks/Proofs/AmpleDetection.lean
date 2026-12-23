import Canon.Lemmas.DerivedGeometry.PerfectStacks.AmpleGenerators
import Canon.Lemmas.DerivedGeometry.PerfectStacks.HomotopyCriterion
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.AffineProjection
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem

/-!
# Duals of powers of an ample linearisation detect zero sheaves

For a line bundle on `Z` that pulls back along `q : X ⟶ Z` to one with ample coordinates on the
charts of `X`, countably many dualisable sheaves on `Z` pull back to sheaves detecting zero
objects of `X`.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_detecting_duals_of_lineBundle`: the sheaves.
-/

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.Operators
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {X Z : Prestack k}

omit [Quasicategory (DGAlgebra k)] in
/-- Two is invertible at every dg point in characteristic zero. -/
theorem isUnit_two_schemeRing (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    IsUnit (2 : schemeRing y) :=
  (map_ofNat (algebraMap k (algebraOf ((dgPoints.algebra X).app _ y)).1.zeroHomology) 2) ▸
    (Ne.isUnit (two_ne_zero (α := k))).map _

variable [Preadditive (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X))]
  [MonoidalPreadditive (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X))]
  [HasZeroObject (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X))]
  [HasShift (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X)) ℤ]
  [∀ n : ℤ,
    (shiftFunctor (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X)) n).Additive]
  [Pretriangulated (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X))]
  [∀ M : HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X), (tensorLeft M).CommShift ℤ]
  [∀ M : HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X), (tensorLeft M).IsTriangulated]
  [∀ M : HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X),
    (MonoidalCategory.tensorRight M).CommShift ℤ]
  [∀ M : HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X),
    (MonoidalCategory.tensorRight M).IsTriangulated]
  [Limits.HasColimitsOfShape (Discrete (ULift.{u} ℕ))
    (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X))]
  [∀ M : HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X),
    Limits.PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (tensorLeft M)]
  [∀ M : HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X),
    Limits.PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (MonoidalCategory.tensorRight M)]

/-- **Duals of powers of a line bundle that is ample upstairs detect zero sheaves there.** -/
theorem exists_detecting_duals_of_lineBundle (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdiag : HasAffineDiagonal X.proj) (q : X ⟶ Z) (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (hL : IsLineBundle Z L)
    (S : (schemeChartSystem hT hdiag).Sheaves
      (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X)))
    (A : AmpleCoordinates S ((pullbackColourMap hm q).obj
      (PerfectStacks.homotopyClass (isSymmetricMonoidal_qcohProj hm Z) L)))
    (hone : factorsFiniteSums.{u} (HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X)) (𝟙_ _)) :
    ∃ (G Gd : ULift.{u} ℕ → HomotopyQCoh Z (isSymmetricMonoidal_qcohProj hm Z))
      (_ : ∀ i, ExactPairing (G i) (Gd i)),
      ∀ N : HomotopyQCoh X (isSymmetricMonoidal_qcohProj hm X),
        (∀ i (n : ℤ) (f : ((pullbackColourMap hm q).obj (G i))⟦n⟧ ⟶ N), f = 0) → IsZero N := by
  have hZ := isSymmetricMonoidal_qcohProj hm Z
  obtain ⟨L', ⟨_⟩⟩ :=
    isDualisable_iff_exactPairing (C := qcohTensorCategory Z hZ).1 (hL.isDualisable hZ)
  exact A.exists_detecting_duals (pullbackColourMap hm q) _ L'
    (fun a _ => isUnit_two_schemeRing _) hone

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks
