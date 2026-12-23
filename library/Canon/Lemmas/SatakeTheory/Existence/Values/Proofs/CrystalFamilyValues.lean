import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalFamily
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence

/-!
# The comparison of all crystals with D-modules, with its values

The family that compares complexes of D-modules with crystals on all smooth separated schemes of
finite type has at points of finite type the homology of the complexes there.  So the equivalences
of derived categories of D-modules with homotopy categories of crystals are all restrictions of one
family.

## Main results

* `SatakeTheory.forall_homologyVanishes_iff_of_reductionPoints`: the values of the family.
* `SatakeTheory.exists_familyLocalisation`: the localisation of all complexes on each scheme.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.MarkedPair AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

open SmoothCrystalsLight SmoothCrystalsLight.ReductionPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] smooth_hom isSeparated_hom

/-- Families of single modules that are equivalent over the algebras have homology in the same
degrees. -/
theorem forall_homologyVanishes_iff_of_equivalentOver {K : SSet.{u + 1}} {F F' : K ⟶ moduleFamily k}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) F F') {x : K _⦋0⦌} {v : (DGAlgebra k) _⦋0⦌}
    (hx : (F ≫ moduleFamilyProj k).app _ x = (v, NFin.pt.{u + 1} 1)) (n : ℤ) :
    (∀ a, ((tupleOf (F.app _ x)).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((tupleOf (F'.app _ x)).obj a).toDGModule.HomologyVanishes n := by
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  have := quasicategory_of_innerFibration (moduleFamilyProj k)
  have key : ∀ {F F' : K ⟶ moduleFamily k}, AreNaturallyEquivalentOver (moduleFamilyProj k) F F' →
      (F ≫ moduleFamilyProj k).app _ x = (v, NFin.pt.{u + 1} 1) →
      (∀ a, ((tupleOf (F.app _ x)).obj a).toDGModule.HomologyVanishes n) →
        ∀ a, ((tupleOf (F'.app _ x)).obj a).toDGModule.HomologyVanishes n := by
    intro F F' h hx hn
    obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
    let e : SSet.Edge (F.app _ x) (F'.app _ x) :=
      SSet.Edge.mk (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H))
        ((δ_one_component H x).trans (by rw [h₀])) ((δ_zero_component H x).trans (by rw [h₁]))
    have he := (app_component_eq hq x).trans (congrArg _ hx)
    exact homologyVanishes_of_constantEdge (v := v) e
      (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k) e
        ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hH x)))
      (congrArg Prod.fst he) (congrArg Prod.snd he) hn
  exact ⟨key h hx, key (CatTransfer.areNaturallyEquivalentOver_symm hM h)
    ((congrArg (fun f => f.app _ x) (CatTransfer.comp_eq_of_areNaturallyEquivalentOver h)).trans
      hx)⟩

variable {G : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  {j : ReductionPoint.diagram (smoothSeparatedFiniteType k).ι ⟶ G ⋙ Prestack.dgPointsFunctor k}

/-- **The values of a family extending the crystals at points in reductions** have homology where
the modules of the complexes at these points have. -/
theorem forall_homologyVanishes_iff_of_reductionPoints
    {Φ : (familyPairs DModuleTuple.proj G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X, (dModuleOver X).toSSet ⟶ Prestack.QCohTensor (G.obj X)}
    (hΦ : IsFamilyOver DModuleTuple.proj G Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k) (pairsMap j ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (G.obj X)}
    (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))
    (hl : l ≫ (QCoh (G.obj X)).ι = s ≫ Λ X) (K : (isKFlatDModuleComplex X.obj).FullSubcategory)
    (z : ReductionPoint X.obj) (n : ℤ) :
    (∀ a, ((valueTuple (G.obj X) (l.app _ (nerveEquiv.symm K))
        ((j.app X).app _ (nerveEquiv.symm z))).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
        (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n := by
  let z₀ : (nerve (ReductionPoint X.obj) : SSet.{u + 1}) _⦋0⦌ := nerveEquiv.symm z
  let K₀ : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm K
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerve (ReductionPoint X.obj) ◁ s) (CatTransfer.areNaturallyEquivalentOver_comp_left
      (pairsAt DModuleTuple.proj (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) X) he)
  have e₁ : nerve (ReductionPoint X.obj) ◁ s ≫
      pairsAt DModuleTuple.proj (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) X ≫
        pairsMap j ≫ Φ =
      nerve (ReductionPoint X.obj) ◁ s ≫ j.app X ▷ _ ≫
        MonoidalClosed.uncurry (Λ X ≫ (QCohTensor (G.obj X)).ι ≫ fst _ _) := by
    rw [hΦ.restrict X, ← pairsAt_dgPointsFunctor]
    exact congrArg (nerve (ReductionPoint X.obj) ◁ s ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ)
        (pairsAt_pairsMap DModuleTuple.proj j X)).trans (Category.assoc _ _ _)))
  have e₂ : (MonoidalClosed.uncurry (Λ X ≫ (QCohTensor (G.obj X)).ι ≫ fst _ _)).app (op ⦋0⦌)
      ((j.app X).app _ z₀, s.app _ K₀) =
        ((evaluation (G.obj X) ((j.app X).app _ z₀)).app _ (l.app _ K₀).1).1 := by
    have hK : (l.app _ K₀).1 = (Λ X).app _ (s.app _ K₀) :=
      congrArg (fun f => f.app (op ⦋0⦌) K₀) hl
    rw [MonoidalClosed.uncurry_natural_left]
    refine Eq.trans ?_ (congrArg (fun w => (MonoidalClosed.uncurry
      ((QCohTensor (G.obj X)).ι ≫ fst _ _)).app (op ⦋0⦌) (w, (l.app _ K₀).1))
        (const_app_zero ((j.app X).app _ z₀) (l.app _ K₀).1).symm)
    rw [hK]
    rfl
  rw [crystalPairs_single X s hs, e₁] at h
  have h' := forall_homologyVanishes_iff_of_equivalentOver h
    (x := ((z₀, K₀) : (nerve (ReductionPoint X.obj) ⊗
        nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌))
    (v := (Prestack.dgPoints.algebra (G.obj X)).app _ ((j.app X).app _ z₀)) ?_ n
  · have e₃ : (nerveProdMap (ReductionPoint X.obj) (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        crystalFamily X).app (op ⦋0⦌) (z₀, K₀) =
          (crystalFamily X).app (op ⦋0⦌) (nerveEquiv.symm (z, K)) :=
      congrArg ((crystalFamily X).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    have ht : ∀ {t t' : SemifreeTuple k}, t = t' →
        ((∀ a, (t.obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, (t'.obj a).toDGModule.HomologyVanishes n) := by
      rintro _ _ rfl
      rfl
    exact (ht (congrArg tupleOf e₂)).symm.trans (h'.trans (ht (congrArg tupleOf e₃)))
  · refine (congrArg ((moduleFamilyProj k).app _) e₂).trans (Prod.ext ?_ ?_)
    · exact (vertex_mem_fibre_iff _ _ _).1
        ((evaluation (G.obj X) ((j.app X).app _ z₀)).app _ (l.app _ K₀).1).2
    · exact (congrArg (fun f => f.app (op ⦋0⦌) (l.app _ K₀).1)
        (evaluation_proj (G.obj X) ((j.app X).app _ z₀))).trans
          ((vertex_mem_fibre_iff _ _ _).1 (l.app _ K₀).2)

/-- **The comparison of all crystals with D-modules localises the complexes on each scheme**, and
its values have homology where the modules of the complexes have. -/
theorem exists_familyLocalisation
    {Φ : (familyPairs DModuleTuple.proj ((smoothSeparatedFiniteType k).ι ⋙
      Prestack.schemeDeRham k) : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (dModuleOver X).toSSet ⟶ Prestack.QCohTensor ((Prestack.schemeDeRham k).obj X.obj)}
    (hΦ : IsFamilyOver DModuleTuple.proj _ Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (pairsMap (finiteTypePointsFamily (smoothSeparatedFiniteType k).ι) ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
      (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
        QCoh (schemePrestack X.obj).deRham),
      s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
      l ≫ (QCoh (schemePrestack X.obj).deRham).ι = s ≫ Λ X ∧
      IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) l ∧
      ∀ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (z : ReductionPoint X.obj) (n : ℤ),
        (∀ a, ((valueTuple (schemePrestack X.obj).deRham (l.app _ (nerveEquiv.symm K))
            (dgPoint ((ofReductionPoint X.obj).obj z))).obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((tupleOf ((crystalFamily X).app (op ⦋0⦌)
            (nerveEquiv.symm (z, K)))).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨s, l, hs, hl, hloc⟩ := exists_isLocalizationAt_of_reductionPoints
    (finiteTypePointsFamily_algebras _) (fun X =>
      isEquivalence_restrict_ofReductionPoint X.obj (isEquivalence_toAnimated k)) hΦ he X
  refine ⟨s, l, hs, hl, hloc, fun K z n => ?_⟩
  have hz : (finiteTypePoints X.obj).app (op ⦋0⦌) (nerveEquiv.symm z) =
      dgPoint ((ofReductionPoint X.obj).obj z) :=
    congrArg ((toDgPoints _).app _) (ComposableArrows.ext₀ rfl)
  rw [← hz]
  exact forall_homologyVanishes_iff_of_reductionPoints hΦ he hs hl K z n

end SatakeTheory

end
