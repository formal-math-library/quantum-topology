import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.MainEquivalence.Resolutions.Proofs.SheafDegrees

/-!
# Duals of fibres of classes

A quasi-coherent sheaf has a dual as soon as its pullbacks to the affines of all points do.  On an
affine the sheaves with duals are the compact ones, so they form a triangulated subcategory.  Hence
fibres of classes of crystals have duals.

## Main results

* `SatakeTheory.CoarseFunctor.exists_exactPairing_of_pointSlice`: duals on affines.
* `SatakeTheory.Transforms.exists_exactPairing_of_distTriang`: fibres of classes.
-/

universe u

open CategoryTheory MonoidalCategory Pretriangulated Simplicial SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Duals are local**: it is enough to look at the affines of all points. -/
theorem CoarseFunctor.exists_exactPairing_of_pointSlice [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {V : Prestack k} {N : ColoursQCoh hm V}
    (h : ∀ y : V.points _⦋0⦌, ∃ P, Nonempty (ExactPairing
      ((pullbackColourMap hm (pointSlice.toBase V y)).obj N) P)) :
    ∃ P, Nonempty (ExactPairing N P) := by
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm V) N
  suffices hx : IsDualisable (qcohProj V) x by
    obtain ⟨P, ⟨_⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm V)).1 hx
    exact ⟨P, ⟨exactPairingCongrLeft i.symm⟩⟩
  refine (isDualisable_iff_isPerfectObject V).2 fun y => ?_
  let t := pointSlice.toBase V y.1.1
  obtain ⟨P, ⟨_⟩⟩ := h y.1.1
  let j := (underlyingToColoursIso (C := qcohMonoidal hm V)
    (D := qcohMonoidal hm (pointSlice V y.1.1)) (isSymMonFunctor_pullback hm t)).app (hoObj x)
  have hd := (isDualisable_iff_exactPairing (C := qcohMonoidal hm (pointSlice V y.1.1))
    (x := (underlyingPullback t).app _ x)).2
      ⟨P, ⟨exactPairingCongrLeft (j.symm ≪≫ (pullbackColourMap hm t).mapIso i)⟩⟩
  have hp := isPerfect_evaluation_dgPointsMap t (isPerfectObject_of_isDualisable _ hd)
    (pointSlice.identityDGPoint V y)
  rw [pointSlice.dgPointsMap_identityDGPoint] at hp
  exact hp

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  CoarseFunctor.hasCoproductsColours

/-- **Fibres of classes** of crystals have duals. -/
theorem Transforms.exists_exactPairing_of_distTriang {X : ClassicalPrestack k} {n : ℤ}
    {ξ : 𝟙_ (Crystals X) ⟶ (𝟙_ (Crystals X))⟦n⟧} {K : Crystals X} {p : K ⟶ 𝟙_ _}
    {h : (𝟙_ (Crystals X))⟦n⟧ ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk p ξ h ∈ distTriang (Crystals X)) :
    ∃ D, Nonempty (ExactPairing K D) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  refine CoarseFunctor.exists_exactPairing_of_pointSlice (hm := hm) (V := X.deRham) (N := K)
    fun y => ?_
  have hW := CoarseFunctor.isPerfectArtinStack_pointSlice X.deRham y
  let F := pullbackColourMap hm (pointSlice.toBase X.deRham y)
  let P := factorsFiniteSums.{u} (ColoursQCoh hm (pointSlice X.deRham y))
  have h1 : P (F.obj (𝟙_ _)) := (factorsFiniteSums_iff_exactPairing hW _).2
    ⟨𝟙_ _, ⟨exactPairingCongrLeft (Functor.Monoidal.εIso F).symm⟩⟩
  exact (factorsFiniteSums_iff_exactPairing hW _).1 (P.ext_of_isTriangulatedClosed₁ _
    (F.map_distinguished _ hT) h1 (P.prop_of_iso ((F.commShiftIso n).app _).symm
      (P.le_shift _ _ h1)))

end SatakeTheory

end
