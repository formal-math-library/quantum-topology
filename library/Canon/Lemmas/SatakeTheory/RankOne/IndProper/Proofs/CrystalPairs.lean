import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FibrePairs
import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.FamilyIso
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Descent.PointTuples
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Family

/-!
# Crystals at points in reductions, on the complexes of one scheme

A chain of classical points of a scheme with a chain of complexes of D-modules on it is a chain of
affine crystal points, and restricting the diagram of tuples of global sections along this gives
the family of crystals at the classical points.

## Main results

* `SatakeTheory.crystalPairs_single`: the family at points in reductions on single complexes.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.diagramMappingSimplex SSet DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne

open SatakeTheory.RankOne.SmoothCrystalsLight

variable {k : Type u} [Field k] [CharZero k]

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- Restriction of a family of global sections to equal diagrams. -/
theorem nerveMap_comp_affineFamily {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
    (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k)) (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    (F : C' ⥤ C) {G' : C' ⥤ Scheme.KFlatTuple (qcsSchemes k)}
    {b' : C' ⥤ CommAlgCat.{u} k × FinPtd.{u + 1}} (hG : F ⋙ G = G') (hb : F ⋙ b = b')
    (h' : G' ⋙ Scheme.KFlatTuple.proj = b' ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) :
    nerveMap F ≫ affineFamily G b h = affineFamily G' b' h' := by
  subst hG hb
  exact affineFamily_comp F G b h h'

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] (X : P.FullSubcategory)

/-- The family of crystals at classical points is that of the affine points. -/
theorem nerveMap_affinePoint_family :
    nerveMap (ReductionPoint.affineCrystalPoint X) ≫ AffineCrystalPoint.family P =
      ReductionPoint.crystalFamily X :=
  nerveMap_comp_affineFamily (IndexedCrystalPoint.crystal P (affineSchemes k))
    (IndexedCrystalPoint.base P (affineSchemes k)) (IndexedCrystalPoint.crystal_proj P _)
    (ReductionPoint.affineCrystalPoint X) (Functor.assoc _ _ _).symm rfl _

omit [CharZero k] in
/-- The chain of affine points at a chain of schemes which is that of given tuples. -/
theorem chainAt_of_heq {n : ℕ} {σ σ' : ComposableArrows (DModuleTuple P) n} (hσ : σ = σ')
    (c : ComposableArrows P.FullSubcategoryᵒᵖ n)
    (e : σ ⋙ DModuleTuple.proj ⋙ CategoryTheory.Prod.fst _ _ = c)
    (t : ComposableArrows (ReductionPoint (c.obj (Fin.last n)).unop.obj) n)
    (t' : ComposableArrows (ReductionPoint (σ'.obj (Fin.last n)).base.obj) n) (h : HEq t t') :
    reductionPairs.chainAt σ c e t = reductionPairs.chain σ' t' := by
  subst hσ e
  obtain rfl := eq_of_heq h
  rfl

omit [CharZero k] in
/-- The map to chains of affine points, evaluated. -/
theorem toAffinePoint_apply {d : SimplexCategoryᵒᵖ}
    (x : (reductionPairs P : SSet.{u + 1}).obj d) :
    (reductionPairs.toAffinePoint P).app d x =
      reductionPairs.chainAt x.1.1 x.1.2.1 x.2 x.1.2.2 :=
  rfl

omit [CharZero k] in
/-- A chain of complexes on `X` with a chain of points gives a chain of affine crystal points. -/
theorem chain_comp_single {n : ℕ}
    (σ : ComposableArrows (isKFlatDModuleComplex X.obj).FullSubcategory n)
    (s : ComposableArrows (ReductionPoint X.obj) n) :
    reductionPairs.chain (σ ⋙ DModuleTuple.single X) s =
      Functor.prod' s σ ⋙ ReductionPoint.affineCrystalPoint X := by
  have key : ∀ (a a' b b' : AffineCrystalPoint P) (_ : a = a') (_ : b = b') (f : a ⟶ b)
      (f' : a' ⟶ b'), HEq f.point.tuple f'.point.tuple → HEq f.index f'.index → HEq f f' := by
    rintro a _ b _ rfl rfl f f' ht hi
    exact heq_of_eq (IndexedCrystalPoint.hom_ext (eq_of_heq ht) (eq_of_heq hi))
  have ho : ∀ i, (reductionPairs.chain (σ ⋙ DModuleTuple.single X) s).obj i =
      (Functor.prod' s σ ⋙ ReductionPoint.affineCrystalPoint X).obj i := fun i =>
    congrArg (fun q => (⟨(DModuleTuple.single X).obj (σ.obj i), (s.obj i).1.obj, q⟩ :
      AffineCrystalPoint P)) (congrArg (ReductionPoint.pointLift (s.obj i).1) (Category.comp_id _))
  exact CategoryTheory.Functor.hext ho fun i j g => key _ _ _ _ (ho i) (ho j) _ _
    ((heq_of_eq (reductionPairs.chain_map_tuple (σ ⋙ DModuleTuple.single X) s g)).trans
      (heq_of_eq (IndexedCrystalPoint.functorMk_map_tuple (S := affineSchemes k)
        (CategoryTheory.Prod.snd _ _ ⋙ DModuleTuple.single X)
        (CategoryTheory.Prod.fst _ _ ⋙ ReductionPoint.forget X.obj)
        (fun x => ReductionPoint.lift x.1) (ReductionPoint.crystalPoint_close X)
        ((Functor.prod' s σ).map g)).symm))
    ((heq_of_eq (reductionPairs.chain_map_index (σ ⋙ DModuleTuple.single X) s g)).trans
      (heq_of_eq (IndexedCrystalPoint.functorMk_map_index (S := affineSchemes k)
        (CategoryTheory.Prod.snd _ _ ⋙ DModuleTuple.single X)
        (CategoryTheory.Prod.fst _ _ ⋙ ReductionPoint.forget X.obj)
        (fun x => ReductionPoint.lift x.1) (ReductionPoint.crystalPoint_close X)
        ((Functor.prod' s σ).map g)).symm))

omit [CharZero k] in
/-- A functor on pairs, evaluated on chains. -/
theorem nerveProdMap_comp_app {A B C : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] (F : A × B ⥤ C) {d : SimplexCategoryᵒᵖ} (z : (nerve A).obj d)
    (σ : (nerve B).obj d) :
    (nerveProdMap A B ≫ nerveMap F).app d (z, σ) = Functor.prod' z σ ⋙ F :=
  rfl

variable (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
  (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))

omit [CharZero k] in
include hs in
/-- The chains of affine points of the pairs on `X`. -/
theorem toAffinePoint_single :
    nerve (ReductionPoint X.obj) ◁ s ≫
        pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫
          reductionPairs.toAffinePoint P =
      nerveProdMap (ReductionPoint X.obj) (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        nerveMap (ReductionPoint.affineCrystalPoint X) := by
  ext d ⟨z, σ⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hs d) σ
  have h₀ : (s.app d σ).1 =
      (σ ⋙ DModuleTuple.single X : ComposableArrows (DModuleTuple P) d.unop.len) := h₁
  change (reductionPairs.toAffinePoint P).app d
    ((pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X).app d (z, s.app d σ)) = _
  rw [toAffinePoint_apply]
  exact ((chainAt_of_heq (σ' := σ ⋙ DModuleTuple.single X) h₀ _ _ _ z HEq.rfl).trans
    (chain_comp_single X σ z)).trans
      (nerveProdMap_comp_app (ReductionPoint.affineCrystalPoint X) z σ).symm

include hs in
/-- **The family at points in reductions, on complexes on one scheme**: the family of crystals
of the complexes at the classical points. -/
theorem crystalPairs_single :
    nerve (ReductionPoint X.obj) ◁ s ≫
        pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫ reductionPairs.family P =
      nerveProdMap (ReductionPoint X.obj) (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        ReductionPoint.crystalFamily X := by
  have h := congrArg (· ≫ AffineCrystalPoint.family P) (toAffinePoint_single X s hs)
  simp only [Category.assoc] at h
  rw [← nerveMap_affinePoint_family X]
  exact h

end SatakeTheory.RankOne

end
