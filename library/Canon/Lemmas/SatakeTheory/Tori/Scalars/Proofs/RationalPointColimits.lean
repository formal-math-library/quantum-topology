import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.VertexRestriction
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RationalPoint

/-!
# Restriction of sheaves on spectral spaces to a rational point keeps colimits

## Main results

* `SatakeTheory.preservesSmallColimits_atRationalPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k} {B' B₁ : SSet.{u + 1}}
  {a' : B' ⟶ spectralFamily X W} {qB : B' ⟶ nerve PlainOperator.{u + 1}} {b' : B₁ ⟶ B'}
  {q₁ : B₁ ⟶ nerve HeckeActionOperad.{u + 1}}
  (sB : IsPullback a' qB (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
  (s₁ : IsPullback b' q₁ qB (nerveMap scalarsAsColours))

/-- **The restriction keeps small colimits** over an operator. -/
theorem preservesSmallColimits_atRationalPoint [CharZero k]
    (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap (atRationalPoint x₀ sB.w s₁.w)
      (atRationalPoint_proj x₀ sB.w s₁.w) s) := by
  have hq := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have : SSet.InnerFibration (correspondenceFamily.proj (dgPointsToOperation X W)
    (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (moduleFamilyProj k)) := hq.1
  have : SSet.InnerFibration (pullback.fst (nerveMap RationalReading.source.{u})
      (spectralFamily.proj X W)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _).flip hq).1
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (isPullback_toReadings sB s₁) (s := s) rfl
  have h := preservesSmallColimits_span_moduleFamilyProj RationalReading.positions
    (readDGPoints x₀ W) (readDGPoints_toOperation x₀ W) (readDGPoints_snd x₀ W)
    ((nerveMap scalarReading).app _ s)
  have hβ : InfinityCat.fibreMap (atRationalPoint x₀ sB.w s₁.w) (atRationalPoint_proj x₀ sB.w s₁.w)
      s = e.hom ≫ fibreMapOver (nerveMap RationalReading.target) (readSheaves x₀ W)
        (readSheaves_proj x₀ W) ((nerveMap scalarReading).app _ s) := by
    refine (cancel_mono (fibre (spectralFamily.proj X W) s).ι).1 ?_
    refine (Subcomplex.lift_ι _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (e.hom ≫ ·) (Subcomplex.lift_ι _ _))).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ readSheaves x₀ W) he.symm).trans
      (Category.assoc _ _ _))
  have := quasicategory_fibre (pullback.fst (nerveMap RationalReading.source.{u})
    (spectralFamily.proj X W)) ((nerveMap scalarReading).app _ s)
  have : SSet.InnerFibration q₁ :=
    (IsCoCartesianFibration.of_isPullback (s₁.paste_horiz sB) hq).1
  have := quasicategory_fibre q₁ s
  have hi := isEquivalence_of_isIso e.hom
  rw [hβ]
  exact PresentableObj.preservesSmallColimits_comp hi.preservesSmallColimits h

end SatakeTheory
