import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Unit
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalFamilyValues
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OpenChartValues

/-!
# The functions as a crystal

The equivalence of the derived category of D-modules on a smooth separated scheme of finite type
with the crystals on it can be chosen to send the functions to the structure sheaf.

## Main results

* `SatakeTheory.isUnitVertex_family`: families of crystals of D-modules carry the functions to units.
* `SatakeTheory.nonempty_structureSheaf_iso`, `SatakeTheory.exists_isCrystalComparison_unit`: the
  equivalence.
-/

universe u w

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsTheory
  LanglandsTheory.CrystalPoint
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open DerivedGeometry.SmoothCrystals (fromKFlat fromKFlatIso qcInclusion)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **A family of crystals of D-modules carries the functions to a unit.** -/
theorem isUnitVertex_family {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {G : P.FullSubcategory ⥤ Prestack k}
    {Φ : (familyPairs (DModuleTuple.proj (P := P)) G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X, (dModuleOver X).toSSet ⟶ QCohTensor (G.obj X)} (hP : ∀ X, P X → Smooth X.hom)
    (hΛ : IsFamilyOver DModuleTuple.proj G Φ Λ) (X : P.FullSubcategory)
    (t : (dModuleOver X : SSet.{u + 1}) _⦋0⦌)
    (ht : t.1 = ComposableArrows.mk₀ (DModuleTuple.singleObj X (structureKFlat X.obj))) :
    IsUnitVertex (qcohProj (G.obj X)) ((Λ X).app _ t) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let e₀ : (dModuleOver X : SSet.{u + 1}) _⦋1⦌ :=
    ⟨ComposableArrows.mk₁ (DModuleTuple.unitMap X), unitMap_mem_operatorFibre X⟩
  refine ⟨(Λ X).app _ e₀, ?_, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hΛ.proj X) (op ⦋1⦌)) e₀).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact funext fun i => Fin.elim0 i
  · refine ((isCoCartesianFamily_moduleFamilyProj k).1.isCoCartesianEdge_familiesProj_iff
      (g := dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}) _).2 fun z => ?_
    let D : SSet.{u + 1} := dgPoints (G.obj X)
    have hw : IsCoCartesianEdge (moduleFamilyProj k)
        (Φ.app _ ((pairsOver DModuleTuple.proj G X).app _ (D.σ 0 z, e₀))) :=
      hΛ.isCoCartesianEdge _ (DModuleTuple.isStronglyCocartesian_unitMap hP X)
        ⟨(dgPoints.algebra (G.obj X)).app _ z, (NatTrans.naturality_apply
          (dgPoints.algebra (G.obj X)) (SimplexCategory.σ 0).op z).symm.trans rfl⟩
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr hw
    let g := dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}
    let l : (dModuleOver X : SSet.{u + 1}) ⟶
        (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}) := Λ X
    have h₂ : MonoidalClosed.uncurry (l ≫ (coCartesianSections (moduleFamilyProj k) g).ι ≫
        fst _ _) = pairsOver DModuleTuple.proj G X ≫ Φ := hΛ.restrict X
    exact congrArg (fun f : D ⊗ (dModuleOver X : SSet.{u + 1}) ⟶ moduleFamily k =>
      f.app (op ⦋1⦌) (D.σ 0 z, e₀)) ((uncurry_eq_familiesMap (q := moduleFamilyProj k) (g := g)
        l).symm.trans h₂)
  · refine (δ_naturality_apply (Λ X) 0 e₀).symm.trans (congrArg ((Λ X).app _) (Subtype.ext ?_))
    refine Eq.trans ?_ ht.symm
    exact ComposableArrows.ext₀ rfl

section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

omit [CharZero k] in
/-- The functions in degree zero, among the K-flat complexes and among all. -/
theorem nonempty_fromKFlat_structureKFlat_iso (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    Nonempty ((fromKFlat X).obj (structureKFlat X) ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf X)) :=
  ⟨(qcInclusion X).preimageIso ((fromKFlatIso X).app (structureKFlat X) ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex (isQuasicoherentDModule X).ι
      (ComplexShape.up ℤ) 0).app (DModule.structureSheaf X)).symm)⟩

/-- **The crystal of the functions** is the structure sheaf. -/
theorem nonempty_structureSheaf_iso {Φ : (familyPairs DModuleTuple.proj
      ((smoothSeparatedFiniteType k).ι ⋙ Prestack.schemeDeRham k) : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (dModuleOver X).toSSet ⟶ Prestack.QCohTensor ((Prestack.schemeDeRham k).obj X.obj)}
    (hΦ : IsFamilyOver DModuleTuple.proj _ Φ Λ) {X : (smoothSeparatedFiniteType k).FullSubcategory}
    [HasDerivedCategory.{w} (DModule X.obj)]
    {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (schemePrestack X.obj).deRham}
    (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))
    (hl : l ≫ (QCoh (schemePrestack X.obj).deRham).ι = s ≫ Λ X)
    {E : DerivedCategory (DModule X.obj) ⥤
      SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (e : fromKFlat X.obj ⋙ DerivedCategory.Q ⋙ E ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map l)) :
    Nonempty (E.obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf X.obj)) ≅
      hoObj (structureSheaf (schemePrestack X.obj).deRham)) := by
  obtain ⟨j⟩ := nonempty_fromKFlat_structureKFlat_iso X.obj
  let K := structureKFlat X.obj
  let a : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm K
  have hu : IsUnitVertex (qcohProj (schemePrestack X.obj).deRham) (l.app (op ⦋0⦌) a).1 := by
    have h₁ : (l.app (op ⦋0⦌) a).1 = (Λ X).app (op ⦋0⦌) (s.app (op ⦋0⦌) a) :=
      congrArg (fun f => f.app (op ⦋0⦌) a) hl
    have h₂ : (s.app (op ⦋0⦌) a).1 = (nerveMap (DModuleTuple.single X)).app (op ⦋0⦌) a :=
      congrArg (fun f : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) ⟶
        nerve (DModuleTuple (smoothSeparatedFiniteType k)) => f.app (op ⦋0⦌) a) hs
    rw [h₁]
    exact isUnitVertex_family (fun _ h => h.1) hΦ X _ (h₂.trans (ComposableArrows.ext₀ rfl))
  have := quasicategory_dgAlgebra k
  obtain ⟨i⟩ := hu.nonempty_iso
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _)
    (isUnitVertex_structureSheaf (schemePrestack X.obj).deRham)
  exact ⟨E.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫
    DerivedCategory.Q.mapIso j.symm) ≪≫ e.app K ≪≫ i⟩

/-- **Crystals are the derived category of D-modules**, the structure sheaf being the crystal of the
functions. -/
theorem exists_isCrystalComparison_unit (X : (smoothSeparatedFiniteType k).FullSubcategory)
    [HasDerivedCategory.{w} (DModule X.obj)] :
    ∃ E : DerivedCategory (DModule X.obj) ⥤
        SSet.hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1}),
      IsCrystalComparison X E ∧
        Nonempty (E.obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf X.obj)) ≅
          hoObj (structureSheaf (schemePrestack X.obj).deRham)) := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyComparison_schemeDeRham k
  obtain ⟨s, l, hs, hl, hloc, hL⟩ := exists_familyLocalisation hΦ.1 he X
  rw [show @smooth_hom k _ = @smooth_of_fullSubcategory k _ from rfl,
    show @isSeparated_hom k _ = @isSeparated_of_fullSubcategory k _ from rfl] at hL
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_isCrystalComparison X hL hloc
  exact ⟨E, hE, nonempty_structureSheaf_iso hΦ.1 hs hl e⟩

end

end SatakeTheory

end
