import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CarriedColimits
import Canon.Lemmas.SatakeTheory.Tori.Fibres.LabelPullback

/-!
# Change of labels on the spectral side

Quasi-coherent sheaves on local systems with a tuple of points are the fibre of the spectral family
over the module with as many labels.  Transport along a map of labels is pullback of sheaves, so it
preserves small colimits.

## Main results

* `SatakeTheory.preservesSmallColimits_of_carries_spectralFamily`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n m : ℕ} (f : HeckeActionOperad.moduleObject.{u + 1} n ⟶ HeckeActionOperad.moduleObject m)

/-- **Transport along a map of labels preserves small colimits.** -/
theorem preservesSmallColimits_of_carries_spectralFamily {K : SSet.{u + 1}}
    {a : K ⟶ (fibre (spectralFamily.proj X W) (nerveEquiv.symm _) : SSet.{u + 1})}
    {b : K ⟶ (fibre (spectralFamily.proj X W) _ : SSet.{u + 1})}
    (h : Carries (spectralFamily.proj X W) f a b) (ha : SSet.PreservesSmallColimits.{u} a) :
    SSet.PreservesSmallColimits.{u} b := by
  refine h.preservesSmallColimits (isCoCartesianFibration_spectralFamily X W)
    (isEquivalence_fromTupleSheaves X W n) (isEquivalence_fromTupleSheaves X W m)
    (Prestack.preservesSmallColimits_underlyingPullback_field
      (tupleChange X W (moduleLabelMap f))) ?_ ha
  have h := carries_labelPullback (X := X) (W := W) f (M := 𝟙 _) (areNaturallyEquivalent_refl _)
  rwa [Category.id_comp, Category.id_comp] at h

end SatakeTheory

end
