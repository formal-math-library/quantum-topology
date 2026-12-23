import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.Crystals.InverseImageLocal
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Derived inverse and direct images are linear

Derived inverse images of complexes of modules over the differential operators are inverse images of
semifree resolutions.  A multiple of a complex lifts to the resolution, up to homotopy, as this
multiple.  So derived inverse images are linear over the ground field, and so are their adjoints,
the direct images.

## Main results

* `DerivedCategory.nonempty_homotopy_of_isKProjective`: equality in the derived category.
* `SatakeTheory.CoarseFunctor.Joint.linear_derivedPullback`: inverse images.
* `SatakeTheory.CoarseFunctor.Joint.linear_directImage`: direct images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals

namespace DerivedCategory

/-- Maps out of a K-projective complex that agree in the derived category are homotopic. -/
theorem nonempty_homotopy_of_isKProjective {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {P L : CochainComplex C ℤ} [P.IsKProjective] {u v : P ⟶ L}
    (h : Q.map u = Q.map v) : Nonempty (Homotopy u v) := by
  refine ⟨_root_.HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKProjective.Qh_map_bijective P _).1 ?_)⟩
  let e := quotientCompQhIso C
  exact (cancel_mono (e.hom.app L)).1 ((e.hom.naturality u).trans
    ((congrArg (e.hom.app P ≫ ·) h).trans (e.hom.naturality v).symm))

end DerivedCategory

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]
  [Algebra.Smooth k B] (f : A →ₐ[k] B)

open CochainComplex in
/-- **Derived inverse images are linear.** -/
instance linear_derivedPullback : (derivedPullback f).Linear k := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨e⟩ : IsDerivedInverseImage k A B (derivedPullback f) :=
    isInverseImageAlong_derivedPullback f
  let S := SemifreeResolution.functor (differentialOperators k A)
  let π : S ⟶ 𝟭 _ := SemifreeResolution.augmentation (differentialOperators k A)
  let Ψ := PointModels.inverseImageComplexes k A B
  have h (L : CochainComplex (ModuleCat.{u} (differentialOperators k A)) ℤ) (c : k) :
      DerivedCategory.Q.map (Ψ.map (S.map (c • 𝟙 L))) = c • 𝟙 _ := by
    have : (S.obj L).IsKProjective := SemifreeResolution.isKProjective_complex L
    have : QuasiIso (π.app L) := SemifreeResolution.quasiIso_augmentation_app _ L
    obtain ⟨s⟩ := DerivedCategory.nonempty_homotopy_of_isKProjective
      (u := S.map (c • 𝟙 L)) (v := c • 𝟙 (S.obj L)) (by
        rw [← cancel_mono (DerivedCategory.Q.map (π.app L)), ← Functor.map_comp,
          ← Functor.map_comp, π.naturality]
        simp)
    refine (DerivedCategory.Q_map_eq_of_homotopy _ ((inverseImage k A B).mapHomotopy s)).trans ?_
    simp [Ψ]
  have h' (L : CochainComplex (ModuleCat.{u} (differentialOperators k A)) ℤ) (c : k) :
      (derivedPullback f).map (DerivedCategory.Q.map (c • 𝟙 L)) = c • 𝟙 _ := by
    refine (cancel_mono (e.hom.app L)).1 ((e.hom.naturality (c • 𝟙 L)).trans ?_)
    refine (congrArg (e.hom.app L ≫ ·) (h L c)).trans ?_
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
    exact congrArg (c • ·) (Category.comp_id _)
  refine (Functor.linear_iff _ _).2 fun K c => ?_
  let i : DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage K) ≅ K :=
    DerivedCategory.Q.objObjPreimageIso K
  have hi : i.hom ≫ (c • 𝟙 K) = DerivedCategory.Q.map (c • 𝟙 _) ≫ i.hom := by simp
  rw [← cancel_epi ((derivedPullback f).map i.hom), ← Functor.map_comp, hi, Functor.map_comp, h']
  simp

/-- **Direct images are linear.** -/
instance linear_directImage : (directImage f).Linear k :=
  StatementNotions.WebsterWilliamson.linear_of_adjunction_right (directImageAdjunction f)

end SatakeTheory.CoarseFunctor.Joint

end
