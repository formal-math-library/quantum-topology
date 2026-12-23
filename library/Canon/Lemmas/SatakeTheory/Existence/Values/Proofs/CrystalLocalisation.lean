import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CrystalComplexes

/-!
# Crystals of complexes of D-modules, with their values

The crystals on a smooth separated scheme of finite type are the localisation of K-flat complexes
of quasi-coherent D-modules, and the value of the crystal of a complex at a point of finite type
has homology exactly in the degrees in which the module of the complex at that point has.

## Main results

* `SatakeTheory.exists_crystalLocalisation`: the localisation with its values.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.MarkedPair AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open SatakeTheory.SmoothCrystalsLight (crystalPointSections)
open SatakeTheory.SmoothCrystalsLight.ReductionPoint (crystalFamily)

noncomputable section

namespace SatakeTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  (X : (smoothSeparatedFiniteType k).FullSubcategory)

/-- **Complexes of D-modules localise to crystals**, the value at a point of finite type having
homology exactly where the module of the complex at that point has. -/
theorem exists_crystalLocalisation (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    ∃ L : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
        (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) L ∧
      ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
        (∀ a, ((valueTuple (schemePrestack X.obj).deRham (L.app _ (nerveEquiv.symm K))
            (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
            (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n := by
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := hM.1
  let v : nerve (ReductionPoint X.obj) ⟶ DGAlgebra k :=
    nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k
  let g := Prestack.dgPoints.algebra (schemePrestack X.obj).deRham ▷ NFin.{u + 1}
  let g' : nerve (ReductionPoint X.obj) ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1} :=
    finiteTypePoints X.obj ▷ NFin.{u + 1} ≫ g
  have hg' : g' = v ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (finiteTypePoints_algebra X.obj))
  let t : NFin.{u + 1} _⦋0⦌ := NFin.pt.{u + 1} 1
  have hb : baseAt g' t = CartesianMonoidalCategory.lift v (SSet.const t) := by
    rw [hg', baseAt, lift_whiskerRight, Category.id_comp]
  obtain ⟨φ, hφ, hφf⟩ := exists_isIso_sectionsAt_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) g' t (by
      rw [hb, baseAt_fst, comp_lift, Category.comp_id, SSet.comp_const])
  have : InnerFibration (moduleOneProj k) :=
    (hM.of_isPullback isPullback_moduleOneProj).1
  let n := crystalPointSections X ≫ φ
  have := quasicategory_sectionsOver (q := moduleOneProj k) ‹_› v
  have := quasicategory_sectionsAt (g := g') (t := t) hM.1
  have hn : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) n :=
    isLocalizationAt_comp_of_isEquivalence
      (SatakeTheory.SmoothCrystalsLight.isLocalizationAt_crystalPointSections X X.property)
      (isEquivalence_of_isIso φ)
  have hΓ : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g) :=
    hM.isCoCartesianFibration_familiesProj
  have hΓ' : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) g') :=
    hM.isCoCartesianFibration_familiesProj
  have := hΓ.1
  have := hΓ'.1
  let a := coCartesianSectionsRestrict (moduleFamilyProj k) g (finiteTypePoints X.obj)
  have ha := coCartesianSectionsRestrict_proj (moduleFamilyProj k) g (finiteTypePoints X.obj)
  let ρ : (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}) ⟶
      (MarkedPair.sectionsAt (moduleFamilyProj k) g' t : SSet.{u + 1}) := fibreMap a ha t
  have hρ : InfinityCat.IsEquivalence ρ :=
    ((isEquivalence_restrict_ofReductionPoint X.obj hT).isEquivalenceOver hΓ hΓ'
      ha).isEquivalence_fibreMap t
  obtain ⟨_, hS, G, hG, hG'⟩ := hρ
  have hGeq : InfinityCat.IsEquivalence G :=
    ⟨hS, ‹_›, ρ, hG'.symm, hG.symm⟩
  refine ⟨n ≫ G, isLocalizationAt_comp_of_isEquivalence hn hGeq, fun K z m => ?_⟩
  let y : (nerve (ReductionPoint X.obj) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm z
  let E : (MarkedPair.sectionsAt (moduleFamilyProj k) g' t : SSet.{u + 1}) ⟶ moduleFamily k :=
    CartesianMonoidalCategory.lift (SSet.const y) (𝟙 _) ≫
      MarkedPair.sectionFamily (moduleFamilyProj k) g' t
  have hE : E ≫ moduleFamilyProj k =
      CartesianMonoidalCategory.lift (SSet.const (v.app _ y)) (SSet.const t) := by
    rw [Category.assoc, MarkedPair.sectionFamily_comp, lift_fst_assoc, hb, comp_lift,
      SSet.const_comp, SSet.comp_const]
  let F := (n ≫ G).app (op ⦋0⦌) (nerveEquiv.symm K)
  have hFval : valueTuple (schemePrestack X.obj).deRham F
      (dgPoint ((ofReductionPoint X.obj).obj z)) = tupleOf (E.app _ (ρ.app _ F)) := by
    have hy : (finiteTypePoints X.obj).app (op ⦋0⦌) y =
        dgPoint ((ofReductionPoint X.obj).obj z) :=
      congrArg ((toDgPoints _).app _) (ComposableArrows.ext₀ rfl)
    rw [← hy]
    refine congrArg tupleOf ?_
    refine (InfinityCat.sectionFamily_fibreMap_restrict_app_zero g (finiteTypePoints X.obj) t y
      F).symm.trans ?_
    exact congrArg (fun w => (MarkedPair.sectionFamily (moduleFamilyProj k) g' t).app (op ⦋0⦌)
      (w, ρ.app _ F)) (const_app_zero y (ρ.app _ F)).symm
  let K₀ : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm K
  have hnK : E.app _ (n.app _ K₀) = (crystalFamily X).app (op ⦋0⦌) (nerveEquiv.symm (z, K)) := by
    have h := congrArg (nerve (ReductionPoint X.obj) ◁ crystalPointSections X ≫ ·) hφf
    rw [← MonoidalCategory.whiskerLeft_comp_assoc] at h
    have h' := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (h.trans (SatakeTheory.SmoothCrystalsLight.crystalPointSections_sectionFamily X)) (op ⦋0⦌))
      ((y, K₀) : (nerve (ReductionPoint X.obj) ⊗
        nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌)
    exact h'.trans (congrArg ((crystalFamily X).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  have := quasicategory_of_innerFibration (moduleFamilyProj k)
  have key : ∀ {p q : (MarkedPair.sectionsAt (moduleFamilyProj k) g' t : SSet.{u + 1}) _⦋0⦌}
      (e : SSet.Edge p q), IsInvertibleEdge e →
      (∀ a, ((tupleOf (E.app _ p)).obj a).toDGModule.HomologyVanishes m) →
        ∀ a, ((tupleOf (E.app _ q)).obj a).toDGModule.HomologyVanishes m := by
    intro p q e he hm
    have hqE := congrArg (fun f => f.app (op ⦋1⦌) e.edge) hE
    refine homologyVanishes_of_constantEdge (v := v.app _ y) (e.map E) ?_ ?_ ?_ hm
    · exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) _
        ((isInvertibleEdge_iff_edge _).1 (he.map E))
    · exact (congrArg Prod.fst hqE).trans (congrArg
        (fun φ => (DGAlgebra k).map (Quiver.Hom.op φ) _) (Subsingleton.elim _ _))
    · exact (congrArg Prod.snd hqE).trans
        (congrArg (fun φ => NFin.{u + 1}.map (Quiver.Hom.op φ) _) (Subsingleton.elim _ _))
  rw [hFval, ← hnK]
  obtain ⟨e, he⟩ := hG'.exists_edge (n.app _ K₀)
  obtain ⟨e', he'⟩ := hG'.symm.exists_edge (n.app _ K₀)
  exact ⟨key e he, key e' he'⟩

end SatakeTheory

end
