import Canon.Lemmas.DerivedGeometry.SmoothCrystals.PointComparisons
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.UnitTuple

/-!
# The structure sheaf is the unit crystal

A comparison of D-modules with quasi-coherent sheaves on de Rham prestacks sends the coCartesian
map from the empty tuple to the structure sheaf to a coCartesian edge of sections, so on a smooth
scheme the structure sheaf with its action goes to the unit, also in a compatible localisation of
all complexes of D-modules.

## Main results

* `DerivedGeometry.isUnitVertex_structureKFlat`;
* `DerivedGeometry.exists_isUnitObject_of_isCompatibleLocalization`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open Prestack

variable {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (AlgebraicGeometry.Spec (CommRingCat.of k)))}

omit [CharZero k] in
/-- The map from the empty tuple to the structure sheaf lies over one scheme. -/
theorem unitMap_mem_operatorFibre (X : P.FullSubcategory) :
    (ComposableArrows.mk₁ (DModuleTuple.unitMap X) : ComposableArrows (DModuleTuple P) 1) ∈
      (operatorFibre (DModuleTuple.proj (P := P)) X).obj (op ⦋1⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

variable [Algebra ℚ k] {F : P.FullSubcategory ⥤ Prestack k}
  {Φ : crystalPairs F ⟶ moduleFamily k} {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}

/-- The value of a comparison on the structure sheaf is a unit vertex. -/
theorem isUnitVertex_structureKFlat (hP : ∀ X, P X → Smooth X.hom)
    (hΛ : IsCrystalPointComparison F Φ Λ) (X : P.FullSubcategory)
    (t : (dModuleOver X : SSet.{u + 1}) _⦋0⦌)
    (ht : t.1 = ComposableArrows.mk₀ (DModuleTuple.singleObj X (structureKFlat X.obj))) :
    IsUnitVertex (qcohProj (deRham (F.obj X))) ((Λ X).app _ t) := by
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
      (g := dgPoints.algebra (deRham (F.obj X)) ▷ NFin.{u + 1}) _).2 fun z => ?_
    let D : SSet.{u + 1} := dgPoints (deRham (F.obj X))
    let w : (crystalPairs F) _⦋1⦌ :=
      (pairsOver DModuleTuple.proj (F ⋙ deRhamFunctor k) X).app _ (D.σ 0 z, e₀)
    have hw : IsCoCartesianEdge (moduleFamilyProj k) (Φ.app _ w) := by
      refine hΛ.isCoCartesianEdge w (DModuleTuple.isStronglyCocartesian_unitMap hP X)
        ⟨(dgPoints.algebra (deRham (F.obj X))).app _ z, ?_⟩
      exact (NatTrans.naturality_apply (dgPoints.algebra (deRham (F.obj X)))
        (SimplexCategory.σ 0).op z).symm.trans rfl
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr hw
    let g := dgPoints.algebra (deRham (F.obj X)) ▷ NFin.{u + 1}
    let l : (dModuleOver X : SSet.{u + 1}) ⟶
        (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}) := Λ X
    have h₂ : MonoidalClosed.uncurry (l ≫ (coCartesianSections (moduleFamilyProj k) g).ι ≫
        fst _ _) = pairsOver DModuleTuple.proj (F ⋙ deRhamFunctor k) X ≫ Φ := hΛ.restrict X
    have h₁ : D ◁ l ≫ familiesMap (moduleFamilyProj k) g =
        pairsOver DModuleTuple.proj (F ⋙ deRhamFunctor k) X ≫ Φ :=
      (uncurry_eq_familiesMap (q := moduleFamilyProj k) (g := g) l).symm.trans h₂
    have h₃ : (D ◁ l ≫ familiesMap (moduleFamilyProj k) g).app (op ⦋1⦌) (D.σ 0 z, e₀) =
        (pairsOver DModuleTuple.proj (F ⋙ deRhamFunctor k) X ≫ Φ).app (op ⦋1⦌) (D.σ 0 z, e₀) :=
      congrArg (fun f : D ⊗ (dModuleOver X : SSet.{u + 1}) ⟶ moduleFamily k =>
        f.app (op ⦋1⦌) (D.σ 0 z, e₀)) h₁
    exact h₃
  · refine (δ_naturality_apply (Λ X) 0 e₀).symm.trans (congrArg ((Λ X).app _) (Subtype.ext ?_))
    refine Eq.trans ?_ ht.symm
    exact ComposableArrows.ext₀ rfl

/-- In a localisation of all complexes of D-modules compatible with a comparison, the structure
sheaf with its action goes to the unit object. -/
theorem exists_isUnitObject_of_isCompatibleLocalization (hP : ∀ X, P X → Smooth X.hom)
    (hΛ : IsCrystalPointComparison F Φ Λ) (X : P.FullSubcategory)
    {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DMod (F.obj X)}
    (hL : IsCompatibleLocalization (Λ X) L) :
    ∃ h K, Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K ≅
          (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
            (DModule.structureSheaf X.obj).obj) ∧
      SymmetricMonoidalInfinityCategory.IsUnitObject
        ⟨_, qcohProj (deRham (F.obj X)), h⟩ (L.app _ (ComposableArrows.mk₀ K)) := by
  obtain ⟨-, s, i, ⟨φ⟩, hs, hnat⟩ := hL
  have := quasicategory_dgAlgebra k
  refine ⟨isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _,
    i.obj (structureKFlat X.obj), ⟨φ.app (structureKFlat X.obj)⟩, IsUnitVertex.isUnitObject _ ?_⟩
  let a : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (structureKFlat X.obj)
  have hu := IsUnitVertex.of_areNaturallyEquivalentOver hnat (a := a)
    (isUnitVertex_structureKFlat hP hΛ X (s.app _ a) (by
      have e : ((s.app (op ⦋0⦌)) a).1 = (nerveMap (DModuleTuple.single X)).app (op ⦋0⦌) a :=
        congrArg (fun f : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) ⟶
          nerve (DModuleTuple P) => f.app (op ⦋0⦌) a) hs
      refine e.trans ?_
      exact ComposableArrows.ext₀ rfl))
  refine Eq.mp (congrArg (IsUnitVertex _) ?_) hu
  exact congrArg (fun y => (L.app _ y).1) (ComposableArrows.ext₀ rfl :
    (nerveMap i).app (op ⦋0⦌) a = ComposableArrows.mk₀ (i.obj (structureKFlat X.obj)))

end SatakeTheory.RankOne.DerivedGeometry
