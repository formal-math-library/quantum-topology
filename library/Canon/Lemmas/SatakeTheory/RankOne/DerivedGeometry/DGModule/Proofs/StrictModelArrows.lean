import Canon.Lemmas.InfinityCat.Proofs.TowerModelCriterion
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.ModuleArrows

/-!
# Strict maps between base changes as arrows at an object

At every object the maps between base changes are the arrows between the sections.  A strict map
between the base changes at an object is an arrow there, and composing with it is precomposing
with it.

## Main definitions and results

* `DerivedGeometry.StrictModels.exists_comparison_atPoint`: the comparison at every object;
* `DerivedGeometry.StrictModels.mapArrow`: the arrow of a map at an object, with
  `DerivedGeometry.StrictModels.cylinder_mapArrow`;
* `DerivedGeometry.StrictModels.precompValues`: precomposition with it;
* `DerivedGeometry.StrictModels.compClass_mapArrow`: the two correspond.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open CategoryTheory.Limits (pullback)
open InfinityCat.Monadicity (objVertex valueIncl)
open InfinityCat.sectionArrows (objPoint atPoint toPt)

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

namespace StrictModels

open _root_.DerivedGeometry.StrictModels

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  (φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _) (M N : SemifreeModule R.obj)

/-- The comparison is a weak equivalence to the arrows at every object. -/
theorem exists_comparison_atPoint :
    ∃ (μ : Export.relativeNerve (valueDiagram φ M N) ⟶
        sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N))
      (hμ : μ ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _),
      sectionArrows.arrow μ = (valueArrows φ M N).cylinder ∧
        ∀ i, HigherCat.IsWeakEquivalence (sectionArrows.valueArrows μ hμ i) := by
  obtain ⟨μ, hμ, hμ'⟩ := exists_comparison φ M N
  refine ⟨μ, hμ, hμ', fun i => ?_⟩
  let q := moduleFamilyProj k
  let a := strictSection φ M
  let b := strictSection φ N
  let w : Δ[0] ⟶ nerve J := objPoint i
  let e := (InfinityCat.Monadicity.isPullback_valueIncl (valueDiagram φ M N) i).isoPullback
  let G : pullback (sectionArrows.proj q a b) w ⟶ sectionArrows q (w ≫ a) (w ≫ b) :=
    atPoint (Limits.pullback.fst _ _) (w := w) (Limits.pullback.condition.trans (congrArg (· ≫ w)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))) rfl rfl
  have hG : IsIso G := by
    let H : sectionArrows q (w ≫ a) (w ≫ b) ⟶ pullback (sectionArrows.proj q a b) w :=
      Limits.pullback.lift (sectionArrows.reindex (𝟙 _) (toPt _ ≫ w)
        (by rw [Category.assoc, Category.id_comp,
          SSet.stdSimplex.isTerminalObj₀.hom_ext (sectionArrows.proj q _ _) (toPt _)])
        (by rw [Category.assoc, Category.id_comp,
          SSet.stdSimplex.isTerminalObj₀.hom_ext (sectionArrows.proj q _ _) (toPt _)]))
        (toPt _) (sectionArrows.reindex_proj _ _ _ _)
    refine ⟨H, ?_, sectionArrows.hom_ext_point ?_⟩
    · refine Limits.pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, Limits.pullback.lift_fst]
      refine Eq.trans ?_ (Category.id_comp _).symm
      refine sectionArrows.hom_ext_cylinder ?_ ?_
      · rw [Category.assoc, sectionArrows.reindex_proj, Limits.pullback.condition,
          ← Category.assoc]
        exact congrArg (· ≫ w) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · rw [sectionArrows.cylinder_comp, sectionArrows.cylinder_reindex,
          ← sectionArrows.cylinder_comp, Category.comp_id, sectionArrows.cylinder_atPoint]
    · rw [sectionArrows.cylinder_comp, sectionArrows.cylinder_atPoint,
        ← sectionArrows.cylinder_comp, Limits.pullback.lift_fst, sectionArrows.cylinder_reindex]
  refine Eq.mp (congrArg HigherCat.IsWeakEquivalence ?_)
    (((HigherCat.isWeakEquivalence_of_isIso e.hom).comp
      (isWeakEquivalence_fibre_comparison_objVertex hμ hμ' i)).comp
        (HigherCat.isWeakEquivalence_of_isIso G))
  refine (sectionArrows.comp_atPoint _ _ _ _).trans (sectionArrows.hom_ext_point ?_)
  rw [sectionArrows.cylinder_atPoint, sectionArrows.valueArrows, sectionArrows.cylinder_atPoint]
  refine congrArg sectionArrows.cylinder ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (e.hom ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ) ?_)))
  exact IsPullback.isoPullback_hom_fst _

section MapArrows

variable {φ} {L : SemifreeModule R.obj} {i : J}
  (g : (moduleAt φ L i).toDGModule ⟶ (moduleAt φ M i).toDGModule)

/-- A map between the base changes at an object, as an arrow there. -/
def mapArrow :
    Δ[0] ⟶ sectionArrows (moduleFamilyProj k) (objPoint i ≫ strictSection φ L)
      (objPoint i ≫ strictSection φ M) :=
  atPoint (SSet.const (X := Δ[0]) (ModuleArrows.mapVertex g) ≫
      ModuleArrows.mapsArrows (strictSection_app_objVertex φ L i)
        (strictSection_app_objVertex φ M i))
    ((ModuleArrows.comp_mapsArrows_proj _ _ _).trans (SSet.comp_const _ _).symm) rfl rfl

/-- Its cylinder is the edge of the map. -/
theorem cylinder_mapArrow :
    sectionArrows.cylinder (mapArrow M g) = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (R := A.obj i) g)) :=
  (sectionArrows.cylinder_atPoint _ _ _).trans (ModuleArrows.cylinder_const_mapsArrows _ _ _)

/-- Precomposition with a map, on the maps into a module at an object. -/
def precompValues : (valueDiagram φ M N).obj i ⟶ (valueDiagram φ L N).obj i where
  app d := ↾fun x => ULift.up (DGModule.levelHom g d ≫
    (show DGModule.LevelHom (moduleAt φ M i) (moduleAt φ N i) d from x.down))
  naturality d e θ := by
    ext x
    refine congrArg ULift.up ?_
    refine Eq.trans ?_ (DGModule.pullbackMap_comp θ _ _).symm
    exact congrArg (· ≫ _) (DGModule.pullbackMap_levelHom θ g).symm

variable [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})]
  [InnerFibration (moduleFamilyProj k)] in
/-- **Composition with the arrow of a map is precomposition with the map.** -/
theorem compClass_mapArrow
    {μ : Export.relativeNerve (valueDiagram φ M N) ⟶
      sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N)}
    (hμ : μ ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
    (hμ' : sectionArrows.arrow μ = (valueArrows φ M N).cylinder)
    {μ₁ : Export.relativeNerve (valueDiagram φ L N) ⟶
      sectionArrows (moduleFamilyProj k) (strictSection φ L) (strictSection φ N)}
    (hμ₁ : μ₁ ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
    (hμ₁' : sectionArrows.arrow μ₁ = (valueArrows φ L N).cylinder)
    (h : (objPoint i ≫ strictSection φ L) ≫ moduleFamilyProj k =
      (objPoint i ≫ strictSection φ M) ≫ moduleFamilyProj k) :
    sectionArrows.compClass h (sectionArrows.constClass _ (mapArrow M g))
        (HigherCat.HomotopyClass.mk (sectionArrows.valueArrows μ hμ i)) =
      HigherCat.HomotopyClass.mk
        (precompValues M N g ≫ sectionArrows.valueArrows μ₁ hμ₁ i) := by
  let ha := strictSection_app_objVertex φ L i
  let hb := strictSection_app_objVertex φ M i
  let hc := strictSection_app_objVertex φ N i
  let K := (valueDiagram φ M N).obj i
  have hbc : (objPoint i ≫ strictSection φ M) ≫ moduleFamilyProj k =
      (objPoint i ≫ strictSection φ N) ≫ moduleFamilyProj k := by
    rw [Category.assoc, Category.assoc, strictSection_proj_eq φ M N]
  let f : K ⟶ ModuleArrows.liftedMaps (moduleAt φ M i) (moduleAt φ N i) := 𝟙 _
  let e : K ⟶ ModuleArrows.liftedMaps (moduleAt φ L i) (moduleAt φ M i) :=
    SSet.const (ModuleArrows.mapVertex g)
  have hcomp : sectionArrows.IsComposite (e ≫ ModuleArrows.mapsArrows ha hb)
      (f ≫ ModuleArrows.mapsArrows hb hc) (precompValues M N g ≫ ModuleArrows.mapsArrows ha hc) :=
    ModuleArrows.isComposite_mapsArrows ha hb hc e f (precompValues M N g) fun d t =>
      congrArg (· ≫ _) (DGModule.pullbackMap_levelHom _ g).symm
  have he : (e ≫ ModuleArrows.mapsArrows ha hb) ≫ sectionArrows.proj _ _ _ =
      toPt K ≫ objPoint i :=
    (ModuleArrows.comp_mapsArrows_proj _ _ _).trans (SSet.comp_const _ _).symm
  have key := sectionArrows.compClass_mk h hbc (hcomp.atPoint he rfl rfl rfl)
  refine Eq.trans ?_ (key.trans (congrArg HigherCat.HomotopyClass.mk ?_))
  · refine congrArg₂ (sectionArrows.compClass h) (congrArg HigherCat.HomotopyClass.mk ?_)
      (congrArg HigherCat.HomotopyClass.mk ?_)
    · refine sectionArrows.hom_ext_point ?_
      rw [sectionArrows.cylinder_comp, cylinder_mapArrow, sectionArrows.cylinder_atPoint,
        ModuleArrows.cylinder_const_mapsArrows, whiskerRight_snd_assoc]
    · refine sectionArrows.hom_ext_point ?_
      rw [sectionArrows.valueArrows, sectionArrows.cylinder_atPoint,
        sectionArrows.cylinder_atPoint]
      exact congrArg sectionArrows.cylinder
        ((ModuleArrows.valueIncl_comp_eq_mapsArrows hμ hμ' i).trans (Category.id_comp _).symm)
  · refine sectionArrows.hom_ext_point ?_
    rw [sectionArrows.cylinder_comp, sectionArrows.valueArrows, sectionArrows.cylinder_atPoint,
      sectionArrows.cylinder_atPoint, ← sectionArrows.cylinder_comp]
    exact congrArg (fun m => sectionArrows.cylinder (precompValues M N g ≫ m))
      (ModuleArrows.valueIncl_comp_eq_mapsArrows hμ₁ hμ₁' i).symm

end MapArrows

end StrictModels

end SatakeTheory.RankOne.DerivedGeometry

end
