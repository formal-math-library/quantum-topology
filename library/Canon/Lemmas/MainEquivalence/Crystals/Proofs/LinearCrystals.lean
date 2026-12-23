import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineComplexes
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearInverseImage
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SheafMultiples

/-!
# The complexes of crystals are linear in the crystal

The crystal of a multiple of a complex of modules over the differential operators is this multiple
of the crystal of the complex.  On spectra of algebras with coordinates this is known for complexes
of D-modules, and all smooth algebras are retracts of such algebras.

## Main results

* `DerivedGeometry.SmoothCrystals.linear_openSections`: sections of D-modules over affine opens.
* `SatakeTheory.CoarseFunctor.Joint.moduleCrystal_map_smul_id`: crystals of multiples.
* `SatakeTheory.CoarseFunctor.Joint.linear_chartComplex`: complexes of crystals at points.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)

variable {k : Type u} [Field k]

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

/-- **Sections over an affine open are linear.** -/
instance linear_openSections {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {W : X.left.Opens}
    (hW : IsAffineOpen W) : (openSections hW).Linear k where
  map_smul {_ N} f c := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun P : (differentialOperatorSheaf X).obj.obj (.op W) =>
      P • (show N.obj.val.obj (.op W) from ((openSections hW).map f).hom x))
        ((openOperatorsEquiv hW).symm.toAlgHom.commutes c).symm)

end DerivedGeometry.SmoothCrystals

namespace SatakeTheory.CoarseFunctor.Joint

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]

section Coordinates

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Crystals of multiples, in coordinates. -/
theorem moduleCrystal_map_smul_id_of_coordinates {n : ℕ} (x : CoordinateSystem k R (Fin n))
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (c : k) :
    (moduleCrystal k R).map (c • 𝟙 K) = sectionScalar _ c := by
  have (X : (smoothSeparatedFiniteType k).FullSubcategory) : HasDerivedCategory (DModule X.obj) :=
    HasDerivedCategory.standard _
  obtain ⟨E, hE, hloc, -, hlin, -, -, hred⟩ := exists_monoidal_isCrystalComparison k
  have := hloc (algebraSpec k R)
  obtain ⟨e⟩ := hred.nonempty_algebraSpec_iso x
  let T := (openSections (isAffineOpen_algebraSpec k R)).mapDerivedCategory ⋙
    derivedPullback (spectrumFunctions k R).toAlgHom
  have : T.IsEquivalence := by
    have := (hE (algebraSpec k R)).isEquivalence
    have : (T ⋙ moduleCrystal k R).IsEquivalence := Functor.isEquivalence_of_iso e
    exact Functor.isEquivalence_of_comp_right T (moduleCrystal k R)
  refine map_smul_eq_sectionScalar_of_localization (Q := T) (E := moduleCrystal k R)
    (e := fun x => c • 𝟙 x) (fun x => ?_) (fun x => ?_) K
  · exact (T.map_smul c _).trans (congrArg (c • ·) (T.map_id x))
  · exact map_eq_sectionScalar_of_iso e (hlin _ x c)

end Coordinates

variable (k) in
/-- **The crystals of multiples** of complexes of modules over the operators. -/
theorem moduleCrystal_map_smul_id
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (c : k) :
    (moduleCrystal k R).map (c • 𝟙 K) = sectionScalar _ c := by
  obtain ⟨n, V, _, _, _, i, r, hir, ⟨x⟩⟩ := exists_coordinateSystem_retraction k R
  obtain ⟨e⟩ := nonempty_iso_of_retraction (Iso.refl _) (derivedPullbackCompModuleCrystal i)
    (algHomPullback_retraction (deRhamSpec k) hir)
  refine map_eq_sectionScalar_of_iso e.symm ?_
  have h : (derivedPullback i ⋙ moduleCrystal k V).map (c • 𝟙 K) = sectionScalar _ c :=
    (congrArg (moduleCrystal k V).map (((derivedPullback i).map_smul c _).trans
      (congrArg (c • ·) ((derivedPullback i).map_id K)))).trans
        (moduleCrystal_map_smul_id_of_coordinates x _ c)
  exact (congrArg (algHomPullback (deRhamSpec k) r).map h).trans
    (map_underlyingPullback_sectionScalar _ _ c)

variable {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- The complexes of a crystal at a point are additive in the crystal. -/
instance additive_chartComplex : (chartComplex w).Additive := by
  have h {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Additive := inferInstance
  have : (chartRestriction w).Additive := h _
  have : (toComplex w).Additive := Functor.additive_of_preserves_binary_products _
  exact inferInstanceAs ((chartRestriction w ⋙ toComplex w).Additive)

/-- **The complexes of a crystal at a point are linear in the crystal.** -/
instance linear_chartComplex : (chartComplex w).Linear k := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) ⥤
      StableHomotopy (isStableCategory_qcoh
        (LanglandsStatement.schemeDeRham (ClassicalPrestack.pointSpec w))) :=
    moduleCrystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w)
  have : E.asEquivalence.functor.Linear k := (Functor.linear_iff _ _).2 fun K c =>
    (moduleCrystal_map_smul_id k K c).trans (sectionScalar_eq_smul_id (E.obj K) c)
  have : E.inv.Linear k := E.asEquivalence.inverseLinear k
  have h {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Linear k := inferInstance
  have : (chartRestriction w).Linear k := h _
  exact inferInstanceAs ((chartRestriction w ⋙ E.inv).Linear k)

end SatakeTheory.CoarseFunctor.Joint

end
