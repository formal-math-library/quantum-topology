import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibreProductComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingGenerator
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.LineBundleMaps.RigidifiedComponents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GeneratorDetects

/-!
# Families of rigidified local systems of rank one from classes on the product with the curve

A class on `O × X_dR` that is trivial on affine prestacks and along a rational point gives a map
from `O` to the local systems of rank one rigidified at the point, along which the universal
bundle of any generating line bundle on `pt/𝔾ₘ` pulls back to the class or to its inverse.  At
the points of `O` where the class is trivial the map is the constant family.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.LineBundleMaps.exists_classMap`
* `LanglandsSpectral.LineBundleMaps.pullbackClass_universalBundle`
* `LanglandsSpectral.LineBundleMaps.mapπ₀_eq_rigidifiedUnit_of_point`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack SatakeTheory.RankOne.DerivedGeometry.Prestack LanglandsStatement
  InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {Z : Prestack k}

/-- **The universal bundle along a family is the pullback along its map to the target.** -/
theorem pullbackClass_universalBundle {Y : Prestack k} (f : Y.obj ⟶
    (LanglandsStatement.localSystems X Z).obj)
    (g : Prestack.prod Y (LanglandsStatement.schemeDeRham X) ⟶ Z) (hf : (uncurry f).left =
      Hom.points g)
    (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    pullbackClass (Prestack.prod.map (ObjectProperty.homMk f : Y ⟶
      LanglandsStatement.localSystems X Z)
      (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) =
      pullbackClass g (sheafClass L) := by
  rw [universalBundle, ← pullbackClass_sheafClass, pullbackClass_pullbackClass]
  refine congrArg (fun a => pullbackClass a (sheafClass L))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_))
  exact hf

variable (p : Over.mk (𝟙 (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)

variable {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hv : e.left.app (op ⦋0⦌) ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (nerveEquiv.symm (CommAlgCat.of k k))) =
      η.left.app (op ⦋0⦌) (trivialTorsor k (AddMonoidAlgebra k ℤ)))

omit [CharZero k] in
include hv in
/-- A section through the trivial torsor lies in its component. -/
theorem section_mem_componentSet (s : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    e.left.app _ s ∈ componentSet Z.obj (torsorVertex (AddMonoidAlgebra k ℤ) η) := by
  have hi : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (nerveEquiv.symm (CommAlgCat.of k k))) :=
    (congrArg IsStronglyInitial (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)
  obtain ⟨c⟩ := hi.nonempty_edge s
  exact ⟨(c.map e.left).ofEq hv rfl⟩

include hv in
/-- **The map of a class to the rigidified local systems.**  A class on `O × X_dR` trivial on
affine prestacks and along the rational point is the class of the universal bundle, or inverse to
it, along one map, which is the constant family at the points where the class is trivial. -/
theorem exists_classMap (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) {O : Prestack k}
    (c : SheafClasses (Prestack.prod O (LanglandsStatement.schemeDeRham X)))
    (hc : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Prestack.Spec A ⟶
      Prestack.prod O (LanglandsStatement.schemeDeRham X)),
      pullbackClass f c = 1)
    (hp : pullbackClass (Prestack.prod.lift (𝟙 O)
      (toPoint O ≫ (ObjectProperty.homMk (LanglandsStatement.pointSection p) : Prestack.point k ⟶
        LanglandsStatement.schemeDeRham X))) c = 1) :
    ∃ b : O.obj ⟶ pathFibreProduct (evalSection (LanglandsStatement.pointSection p) Z.obj) e,
      (∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsGeneratingLineBundle Z L →
        pullbackClass (Prestack.prod.map
            (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶
              LanglandsStatement.localSystems X Z)
            (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) = c ∨
          pullbackClass (Prestack.prod.map
            (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶
              LanglandsStatement.localSystems X Z)
            (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) * c = 1) ∧
      ∀ z : Prestack.point k ⟶ O, pullbackClass
        (Prestack.prod.map z (𝟙 (LanglandsStatement.schemeDeRham X))) c = 1 →
        ∀ v, SSet.π₀.mk (LanglandsSpectral.sectionValue (z.hom ≫ b) v) =
          SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) v) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨L₁, hL₁, hlift, hinj, hline⟩ := exists_classifyingSheaf hη
  obtain ⟨g, hg, hgc⟩ := hlift c hc
  let e' : Prestack.point k ⟶ Z := ObjectProperty.homMk e
  have hpt : ∀ {Y : Prestack k} (a : Y ⟶ Prestack.point k),
      pullbackClass (a ≫ e') (sheafClass L₁) = 1 := fun a => by
    rw [← pullbackClass_pullbackClass, RK1.pullbackClass_point_eq_one hL₁, map_one]
  obtain ⟨g₀, hg₀⟩ := exists_uncurry_eq (N := (LanglandsStatement.schemeDeRham X).obj) O.property
    g.hom
  have h₀ : AreNaturallyEquivalentOver Z.obj.hom (g₀ ≫
    evalSection (LanglandsStatement.pointSection p) Z.obj).left
      ((toPoint O).hom ≫ e).left := by
    have h := hinj (Prestack.prod.lift (𝟙 O) (toPoint O ≫
        (ObjectProperty.homMk (LanglandsStatement.pointSection p) : Prestack.point k ⟶
          LanglandsStatement.schemeDeRham X)) ≫ g)
      (toPoint O ≫ e') (fun y => hg _) (fun y => section_mem_componentSet e hv _)
      (by rw [← pullbackClass_pullbackClass, hgc, hp, hpt])
    rw [comp_evalSection, hg₀]
    exact h
  obtain ⟨-, G, hG₀, hG₁, hG, -⟩ := h₀
  let b : O.obj ⟶ pathFibreProduct (evalSection (LanglandsStatement.pointSection p) Z.obj) e :=
    pathFibreProduct.ofPath g₀ (toPoint O).hom G
      (hG.trans (congrArg (_ ≫ ·) (Over.w (g₀ ≫
        evalSection (LanglandsStatement.pointSection p) Z.obj)))) hG₀ hG₁
  have hb : b ≫ pathFibreProduct.fst (evalSection (LanglandsStatement.pointSection p) Z.obj) e =
    g₀ :=
    pathFibreProduct.ofPath_fst _ _ _ _ _ _
  refine ⟨b, fun L hL => ?_, fun z hz v => ?_⟩
  · have hU : pullbackClass (Prestack.prod.map
        (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶
          LanglandsStatement.localSystems X Z)
        (𝟙 (LanglandsStatement.schemeDeRham X))) (sheafClass (universalBundle L)) =
        pullbackClass g (sheafClass L) :=
      pullbackClass_universalBundle _ g
        ((congrArg (fun a => (uncurry a).left) hb).trans (congrArg CommaMorphism.left hg₀)) L
    rw [hU, ← hgc]
    exact (eq_or_mul_eq_one_of_isGeneratingLineBundle hη hL₁ hline hL).imp
      (congrArg (pullbackClass g)) fun h => by rw [← map_mul, h, map_one]
  · obtain ⟨m, hm, he, hcm⟩ := exists_shearMap_of_value e hη hv
    have hu : rigidifiedUnit p e ≫ pathFibreProduct.fst
      (evalSection (LanglandsStatement.pointSection p) Z.obj) e =
        constantsSection (LanglandsStatement.schemeDeRham X).obj e :=
      (pathFibreProduct.ofPath_fst _ _ _ _ _ _).trans
        (congrArg (constantsSection (LanglandsStatement.schemeDeRham X).obj) (Category.id_comp e))
    refine injective_mapπ₀_fst (LanglandsStatement.schemeDeRham X).property Z.property
      (LanglandsStatement.pointSection p) e m hm he
      hcm v ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk,
      overFibreMap_sectionValue _ (c' := z.hom ≫ g₀)
        ((Category.assoc _ _ _).trans (congrArg (z.hom ≫ ·) hb)),
      overFibreMap_sectionValue _ hu]
    have h := hinj (Prestack.prod.map z (𝟙 (LanglandsStatement.schemeDeRham X)) ≫ g)
      (Prestack.prod.snd (Prestack.point k) (LanglandsStatement.schemeDeRham X) ≫
        toPoint (LanglandsStatement.schemeDeRham X) ≫ e')
      (fun y => hg _) (fun y => section_mem_componentSet e hv _)
      (by rw [← pullbackClass_pullbackClass, hgc, hz, ← Category.assoc, hpt])
    have h' : AreNaturallyEquivalentOver (LanglandsStatement.localSystems X Z).obj.hom (z.hom ≫
      g₀).left
        (constantsSection (LanglandsStatement.schemeDeRham X).obj e).left := by
      refine areNaturallyEquivalentOver_of_uncurry (Prestack.point k).property Z.property ?_
      rw [uncurry_comp, hg₀]
      have hc' : uncurry (constantsSection (LanglandsStatement.schemeDeRham X).obj e) =
          Over.homMk (pullback.snd _ _ ≫ (LanglandsStatement.schemeDeRham X).obj.hom) ≫ e :=
        (congrArg uncurry (Category.id_comp _).symm).trans
          (uncurry_constantsSection (T := (Prestack.point k).obj) e)
      exact (congrArg (fun a => AreNaturallyEquivalentOver Z.obj.hom _ a)
        ((congrArg CommaMorphism.left hc').trans (Category.assoc _ _ _))).mpr h
    have := congrFun (mapπ₀_overFibreMap_eq (f := z.hom ≫ g₀)
      (g := constantsSection (LanglandsStatement.schemeDeRham X).obj e) h' v)
      (SSet.π₀.mk (identityFibrePoint v))
    exact (SSet.mapπ₀_mk _ _).symm.trans (this.trans (SSet.mapπ₀_mk _ _))

omit [CharZero k] in
/-- A map that is the constant family at one point is constant over a connected fibre. -/
theorem mapπ₀_eq_rigidifiedUnit_of_point {O : Prestack k}
    (b : O.obj ⟶ pathFibreProduct (evalSection (LanglandsStatement.pointSection p) Z.obj) e)
    {v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    [Subsingleton (SSet.π₀ (Limits.pullback O.obj.hom (SSet.const (X := Δ[0]) v)))]
    (z : Prestack.point k ⟶ O)
    (hz : SSet.π₀.mk (LanglandsSpectral.sectionValue (z.hom ≫ b) v) =
      SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) v))
    (s : SSet.π₀ (Limits.pullback O.obj.hom (SSet.const (X := Δ[0]) v))) :
    SSet.mapπ₀ (SSet.overFibreMap b v) s = SSet.π₀.mk
      (LanglandsSpectral.sectionValue (rigidifiedUnit p e) v) := by
  rw [Subsingleton.elim s (SSet.π₀.mk (LanglandsSpectral.sectionValue z.hom v)), SSet.mapπ₀_mk]
  exact (congrArg SSet.π₀.mk (overFibreMap_sectionValue b (c := z.hom) rfl)).trans hz

end SatakeTheory.RankOne.LanglandsSpectral.LineBundleMaps

end
