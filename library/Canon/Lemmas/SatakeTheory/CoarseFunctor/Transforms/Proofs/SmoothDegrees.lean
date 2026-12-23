import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothImages

/-!
# Degrees of smooth inverse images

The inverse image of a crystal along a map of prestacks has no cohomology module in a degree at a
chart that maps smoothly to a chart on which the crystal has none.  So formally smooth maps keep the
degrees of crystals.

## Main results

* `SatakeTheory.Transforms.isZero_chartCohomology_map`
* `SatakeTheory.Transforms.isZero_chartCohomology_map_of_isFormallySmooth`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open SmoothCrystals (inverseImage)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {M : StableHomotopy (isStableCategory_qcoh Y.deRham)} {i : ℤ}

/-- **Cohomology modules that vanish on a chart** vanish for the inverse image on charts that map
smoothly to it. -/
theorem isZero_chartCohomology_map {b : Y.obj} {w : X.obj} [Algebra.Smooth k (Y.p.obj b)]
    [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w) (hm : (imageMap f m).hom.toRingHom.Smooth)
    (h : IsZero ((chartCohomology b i).obj M)) :
    IsZero ((chartCohomology w i).obj ((StableHomotopy.map (isStableCategory_qcoh _)
      (isStableCategory_qcoh _) (underlyingPullback (deRhamMap f))).obj M)) := by
  obtain ⟨e⟩ := nonempty_chartCohomology_pull f m hm i
  obtain ⟨j⟩ := nonempty_pull_toStable f
  let u := (Crystals.ofStable Y).asEquivalence.unitIso.app M
  let := (imageMap f m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (Y.p.obj b) (X.p.obj w) :=
    IsScalarTower.of_algebraMap_eq fun c => ((imageMap f m).hom.commutes c).symm
  have h' := ((inverseImage k (Y.p.obj b) (X.p.obj w)).map_isZero
    (h.of_iso ((chartCohomology b i).mapIso u.symm))).of_iso (e.app _).symm
  exact h'.of_iso ((chartCohomology w i).mapIso (Functor.mapIso _ u ≪≫ j.app _))

/-- **Formally smooth maps** keep the degrees of crystals. -/
theorem isZero_chartCohomology_map_of_isFormallySmooth (hf : IsFormallySmooth f)
    (h : ∀ (b : Y.obj) [Algebra.Smooth k (Y.p.obj b)], Y.HasInfinitesimalLifting b →
      IsZero ((chartCohomology b i).obj M)) (w : X.obj) [hs : Algebra.Smooth k (X.p.obj w)]
    (hw : X.HasInfinitesimalLifting w) :
    IsZero ((chartCohomology w i).obj ((StableHomotopy.map (isStableCategory_qcoh _)
      (isStableCategory_qcoh _) (underlyingPullback (deRhamMap f))).obj M)) := by
  have : Algebra.Smooth k (Y.p.obj (f.obj w)) := (f.w_obj w).symm ▸ hs
  exact isZero_chartCohomology_map (𝟙 (f.obj w))
    (.of_bijective (ConcreteCategory.bijective_of_isIso (imageMap f (𝟙 (f.obj w)))))
    (h _ (hf.hasInfinitesimalLifting hw))

end SatakeTheory.Transforms

end
