import Canon.Lemmas.DerivedGeometry.SimplicialModules.FamilyTransport
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PullbackColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCEvaluation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.RelativeLocalization.FamilySegal
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.InfinityCat.Stable.StablePullbacks
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections
import Canon.Models.FurtherTheory.SimplicialModules.TotalReflection

/-!
# Quasi-coherent sheaves form a stable infinity-category with small colimits

The modules over a simplicial algebra form a stable infinity-category with small colimits, and base
change along a map of algebras preserves these.  A quasi-coherent sheaf on a prestack is a family of
modules that base change respects, so the sheaves form a stable infinity-category with small
colimits as well, and colimits of sheaves are taken point by point.

## Main results

* `FurtherTheory.SimplicialModules.isStableCategory_qc`.
* `FurtherTheory.SimplicialModules.hasSmallColimits_qc`.
* `FurtherTheory.SimplicialModules.isColimitCocone_qc_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation SimplicialDifferential
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple

namespace FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k]

variable (k) in
/-- The modules over a simplicial algebra. -/
noncomputable abbrev modulesOver
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) : SSet.{u + 1} :=
  (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1)) A : SSet.{u + 1})

/-- The modules over a simplicial algebra are the complexes of simplicial modules, localised at the
total quasi-isomorphisms. -/
theorem exists_iso_localisation (A : SimplicialObject (CommAlgCat.{u} k)) :
    ∃ (D : SSet.QCat.{u + 1}) (_ : D.obj ≅ modulesOver k (nerveEquiv.symm A))
      (j : nerve (ModuleComplex (A ⋙ forget₂ (CommAlgCat k) CommRingCat)) ⟶ D.obj),
      IsLocalizationAt (nerveEdges (totalQuasiIsos _)) j := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  obtain ⟨hr, _, -, -, hfib⟩ := exists_toBase_fibre_localizations
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
    (nerveEdges_verticalQuasiIso_iff k)
  obtain ⟨l, -, hl⟩ := hfib (singleBase A)
  have : Quasicategory (InfinityCat.fibre (simplicialModuleFamilyProj k)
      ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ (singleBase A))) : SSet.{u + 1}) :=
    @quasicategory_fibre _ _ _ hr.1 _
  exact ⟨⟨_, this⟩, (fibreIsoOfIsPullback
    (isPullback_familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) (nerveEquiv.symm A)).symm,
    _, isLocalizationAt_nerveMap_fibreResolution_comp A hl⟩

/-- The modules over a simplicial algebra form a stable infinity-category. -/
theorem isStableCategory_modulesOver
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) :
    IsStableCategory (modulesOver k A) := by
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨D, e, j, hj⟩ := exists_iso_localisation A
  exact isStableCategory_of_iso e (isStableCategory_totalQuasiIsos_localisation hj)

/-- The modules over a simplicial algebra have small colimits. -/
theorem hasColimitsOfShape_modulesOver (L : SSet.{u + 1}) (hL : ∀ n, Small.{u} (L.obj n))
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) :
    HasColimitsOfShape L (modulesOver k A) := by
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨D, e, j, hj⟩ := exists_iso_localisation A
  have := D.property
  exact (hasColimitsOfShape_of_isCocomplete
    (isCocomplete_totalQuasiIsos_localisation hj) hL).of_iso e

/-- Base change along a map of simplicial algebras preserves colimits and zero objects. -/
theorem exists_baseChange (L : SSet.{u + 1})
    {A B : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌} (φ : Edge A B) :
    ∃ F : modulesOver k A ⟶ modulesOver k B,
      IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) φ F ∧
        PreservesColimitsOfShape L F ∧
          ∀ v, IsZeroVertex (modulesOver k A) v → IsZeroVertex (modulesOver k B) (F.app _ v) := by
  have hsA := isStableCategory_modulesOver A
  have hsB := isStableCategory_modulesOver B
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective B
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective φ
  obtain ⟨DA, DB, i, j, F, eA, eB, hA, hB, hP, hF⟩ := exists_isAssociatedFunctor_pushFunctor k φ
  obtain ⟨G, R, hG, -, ⟨adj⟩⟩ := exists_adjunction_pushFunctor φ hA hB
  have : Quasicategory DA.obj := DA.property
  have : Quasicategory DB.obj := DB.property
  have := hsA.quasicategory
  have := hsB.quasicategory
  have hFG : AreNaturallyEquivalent G.hom F :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hA DB.property
      (natEquiv_trans (areNaturallyEquivalent_iff_natEquiv.1 hG)
        (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 hP))))
  have hcol : ∀ K : SSet.{u + 1}, PreservesColimitsOfShape K (eA.hom ≫ F ≫ eB.hom) := fun K =>
    PreservesColimitsOfShape.iso_comp_iso eA eB fun c x hc =>
      (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hFG hc.1).1 (adj.isColimitCocone_comp hc)
  exact ⟨_, hF, hcol L, fun v hv => isZeroVertex_app_of_preservesSmallColimits
    ((preservesSmallColimits_iff.{u} _).2 fun K _ => hcol K) hsB.exists_zero hv⟩

variable (k) in
/-- The modules over simplicial algebras form a coCartesian fibration. -/
theorem isCoCartesianFibration_modulesOver :
    IsCoCartesianFibration (familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1)) :=
  (isCoCartesianFamily_simplicialModuleFamilyProj k).1.of_isPullback (isPullback_familyAt _ _)

/-- Base change along a map of simplicial algebras preserves colimits. -/
theorem exists_baseChange_preservesColimits (L : SSet.{u + 1})
    {A B : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌} (φ : Edge A B) :
    ∃ F : modulesOver k A ⟶ modulesOver k B,
      IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) φ F ∧
        PreservesColimitsOfShape L F :=
  have ⟨F, hF, h, _⟩ := exists_baseChange L φ
  ⟨F, hF, h⟩

/-- Sheaves on a prestack are the coCartesian sections of the family of modules over the algebras of
its simplicial points. -/
theorem exists_iso_coCartesianSections (Y : Prestack k) :
    ∃ Ψ : (coCartesianSections (familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1))
      (fst _ (Δ[0] : SSet.{u + 1}) ≫ simplicialPointsOf.algebra Y) : SSet.{u + 1}) ≅
        (QC Y : SSet.{u + 1}), ∀ y, Ψ.hom ≫ (QC Y).ι ≫
      coCartesianSectionsEval (simplicialModuleFamilyProj k)
        (simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y =
      coCartesianSectionsEval (familyAt (simplicialModuleFamilyProj k) (NFin.pt.{u + 1} 1))
        (fst _ _ ≫ simplicialPointsOf.algebra Y) y ≫
          (InfinityCat.fibre (simplicialModuleFamilyProj k ≫ snd _ _) (NFin.pt.{u + 1} 1)).ι :=
  exists_iso_fibre_coCartesianSections (isCoCartesianFamily_simplicialModuleFamilyProj k).1
    (NFin.pt.{u + 1} 1) _

/-- **Quasi-coherent sheaves on a prestack form a stable infinity-category.** -/
theorem isStableCategory_qc (Y : Prestack k) : IsStableCategory (QC Y : SSet.{u + 1}) := by
  obtain ⟨Ψ, -⟩ := exists_iso_coCartesianSections Y
  have hsmall : ∀ n, Small.{u} ((Λ[2, 0] : SSet.{u + 1}).obj n) := fun n => by
    have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj n) := Subtype.finite
    exact Countable.toSmall _
  exact isStableCategory_of_iso Ψ (isStableCategory_coCartesianSections
    (isCoCartesianFibration_modulesOver k) rfl isStableCategory_modulesOver
    (fun A => exists_isFinalCone_of_isStableCategory (isStableCategory_modulesOver A))
    (hasColimitsOfShape_modulesOver _ hsmall) (fun φ => exists_baseChange _ φ))

/-- **Quasi-coherent sheaves on a prestack have small colimits.** -/
theorem hasSmallColimits_qc (Y : Prestack k) : HasSmallColimits.{u} (QC Y : SSet.{u + 1}) := by
  intro K hK p
  obtain ⟨Ψ, -⟩ := exists_iso_coCartesianSections Y
  have := (isStableCategory_qc Y).quasicategory
  obtain ⟨h, x, rfl, hh⟩ := HasColimitsOfShape.of_iso Ψ (hasColimitsOfShape_coCartesianSections
    (L := K) (isCoCartesianFibration_modulesOver k) rfl (hasColimitsOfShape_modulesOver K hK)
    (exists_baseChange_preservesColimits K)) p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨c, hh.sset⟩

/-- **Colimits of quasi-coherent sheaves are taken point by point**: a cocone under a small diagram
is a colimit if and only if its value at every simplicial point is one. -/
theorem isColimitCocone_qc_iff (Y : Prestack k) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) (d : K ⊗ Δ[1] ⟶ (QC Y : SSet.{u + 1}))
    (x : (QC Y : SSet.{u + 1}) _⦋0⦌) (hx : ι₁ ≫ d = const x) :
    InfinityCat.IsColimitCocone d x ↔ ∀ y, InfinityCat.IsColimitCocone
      (d ≫ fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt 1))
      ((fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt 1)).app _ x) := by
  let q := simplicialModuleFamilyProj k
  let M := simplicialPointsOf.algebra Y
  obtain ⟨Ψ, hΨ⟩ := exists_iso_coCartesianSections Y
  let e := fun y => fibreFibreIso (q ≫ fst _ _) (q ≫ snd _ _) (M.app _ y) (NFin.pt.{u + 1} 1)
  let E := fun y => fibreMap (qcEvaluation Y y) (qcEvaluation_proj Y y) (NFin.pt.{u + 1} 1)
  rw [← isColimitCocone_comp_iso_iff Ψ.inv d x, isColimitCocone_coCartesianSections_iff (L := K)
    (isCoCartesianFibration_modulesOver k) rfl (hasColimitsOfShape_modulesOver K hK)
    (exists_baseChange_preservesColimits K)
    (fun y => Ψ.hom ≫ E y ≫ (e y).inv) (fun y => ?_) (ι₁_comp_comp_eq_const Ψ.inv hx)]
  · refine forall_congr' fun y => ?_
    rw [← isColimitCocone_comp_iso_iff (e y).inv (d ≫ E y) _]
    refine iff_of_eq (congrArg₂ InfinityCat.IsColimitCocone
      (by rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]) ?_)
    exact congrArg (fun z => (e y).inv.app _ ((E y).app _ z))
      (ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.inv_hom_id (op ⦋0⦌)) x)
  · rw [← cancel_mono (InfinityCat.fibre (q ≫ snd _ _) (NFin.pt.{u + 1} 1)).ι]
    refine Eq.trans ?_ (hΨ y)
    simp only [Category.assoc]
    rw [← fibreFibreIso_hom_ι, Iso.inv_hom_id_assoc]
    exact congrArg (Ψ.hom ≫ ·) (fibreMap_qcEvaluation_ι Y y)

end FurtherTheory.SimplicialModules
