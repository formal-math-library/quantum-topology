import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps
import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.StrictModelsPrecomposition

/-!
# Maps of modules as vertical arrows at one point

Let two maps to the family of modules take at one point modules `X` and `Y` over one semifree
algebra.  The simplicial set of maps from `X` to `Y` gives a family of vertical arrows at that
point.  Composites of maps give composites of arrows, a strict map gives the edge of its map of
tuples, and homotopic maps out of a module with zero differential on generators give homotopic
arrows.

## Main definitions and results

* `DerivedGeometry.ModuleArrows.mapsArrows`: the family, with `mapsArrows_proj`,
  `cylinder_mapsArrows` and `eq_mapsArrows`.
* `DerivedGeometry.ModuleArrows.isComposite_mapsArrows`: composites.
* `DerivedGeometry.ModuleArrows.valueIncl_comp_eq_mapsArrows`: between strict base changes it is
  the comparison.
* `DerivedGeometry.ModuleArrows.cylinder_const_mapsArrows`: the arrow of a strict map.
* `DerivedGeometry.ModuleArrows.exists_homotopy_mapsArrows`: homotopies.
-/

universe v u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.CoherentNerve.BottomAction

open _root_.CoherentNerve _root_.CoherentNerve.BottomAction
open InfinityCat.KanExtensions (isConstantAtZero_const)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A constant family of maps gives the edge of its map. -/
theorem edges_const {K : SSet.{max u v}} {f n : C} (g : f ⟶ n) :
    edges (SSet.const (X := K) (ULift.up (homEquiv' f n g) : (liftedHom f n) _⦋0⦌)) =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) := by
  refine nerveMap_eq _ _ _ (fun d x hx => ?_) (fun d x hx => ?_) ?_
  · refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
    refine (edgeCylinder_sigma g _ x a b w).trans
      (Eq.trans ?_ (vertexOf_sigma _ _ _ (Chains.push _ w)).symm)
    generalize (thr (snd _ Δ[1]) x).monotone (SimplicialThickening.Path.le (w.obj 0)) = hab
    revert hab
    rw [hx a, hx b]
    intro hab
    rw [Subsingleton.elim (homOfLE hab) (𝟙 _), CategoryTheory.Functor.map_id, constSimplex_id]
    rfl
  · refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
    refine (vertexOf_sigma n _ _ (Chains.push _ w)).trans
      (Eq.trans ?_ (edgeCylinder_sigma g _ x a b w).symm)
    generalize (thr (snd _ Δ[1]) x).monotone (SimplicialThickening.Path.le (w.obj 0)) = hab
    revert hab
    rw [hx a, hx b]
    intro hab
    rw [Subsingleton.elim (homOfLE hab) (𝟙 _), CategoryTheory.Functor.map_id, constSimplex_id]
    rfl
  · intro d x a b ha hb d' w
    refine Eq.trans ?_ (edgeCylinder_sigma g _ x a b w).symm
    generalize (thr (snd _ Δ[1]) x).monotone (SimplicialThickening.Path.le (w.obj 0)) = hab
    revert hab
    rw [ha, hb]
    intro hab
    have hleg : ((isConstantAtZero_const n (snd K Δ[1])).isBottomed x).leg ha hb w ⟨⟩ = sId n d' :=
      eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
        (vertexOf_sigma n _ _
          (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
    exact congrArg (fun z => (⟨f, n, z⟩ : Σ A B : C, (sHom A B).obj d'))
      ((congrArg (sComp _) hleg).trans (sComp_id _))

/-- A family of edges starts at the source. -/
theorem ι₀_edges {K : SSet.{max u v}} {f n : C} (x : K ⟶ liftedHom f n) :
    SSet.ι₀ ≫ edges x = SSet.const (vertexOf f) :=
  (comp_nerveMap _ _ _).trans (nerveMap_eq_const _ _ (lift_snd _ _))

/-- A family of edges ends at the target. -/
theorem ι₁_edges {K : SSet.{max u v}} {f n : C} (x : K ⟶ liftedHom f n) :
    SSet.ι₁ ≫ edges x = SSet.const (vertexOf n) :=
  ((comp_nerveMap _ _ _).trans (nerveMap_eq_self _ _ (lift_snd _ _))).trans (SSet.comp_const _ _)

end SatakeTheory.RankOne.CoherentNerve.BottomAction

namespace SatakeTheory.RankOne.DerivedGeometry.ModuleArrows

open _root_.DerivedGeometry
open _root_.CoherentNerve (vertexOf)
open _root_.CoherentNerve.BottomAction (edges)
open _root_.InfinityCat (sectionArrows endIncl)
open _root_.InfinityCat.Monadicity (valueIncl objVertex)
open DerivedGeometry.DGModule (LevelHom levelHom mapSpace)

variable {k : Type u} [CommRing k] {S : {A : CommDGAlgCat.{u} k // IsSemifree A}}

/-- The simplices of maps between two modules, one universe up. -/
abbrev liftedMaps (X Y : SemifreeModule S.1.obj) : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj (mapSpace X Y ⋙ forget AddCommGrpCat.{u})

/-- The maps between two modules, in the mapping object of the simplicial category of modules. -/
abbrev toLiftedHom (X Y : SemifreeModule S.1.obj) :
    liftedMaps X Y ⟶ CoherentNerve.liftedHom (C := (semifreeModules S).Obj) X Y :=
  SSet.uliftFunctor.{u + 1, u}.map (mapSpaceIso (R := S) X Y).inv

/-- The family of edges of the maps between two modules, in the family of modules. -/
abbrev mapsCylinder (X Y : SemifreeModule S.1.obj) :
    liftedMaps X Y ⊗ Δ[1] ⟶ moduleFamily k :=
  edges (toLiftedHom X Y) ≫ moduleNerveMap S

variable {Z : SSet.{u + 1}} {a b c : Z ⟶ moduleFamily k} {z : Z _⦋0⦌}
  {X Y W : SemifreeModule S.1.obj}

/-- The modules over the algebra lie over the point of a map at a point with such a value. -/
theorem moduleNerveMap_proj_point
    (ha : a.app _ z = (moduleNerveMap S).app _ (vertexOf (C := (semifreeModules S).Obj) X)) :
    moduleNerveMap S ≫ moduleFamilyProj k =
      SSet.const ((a ≫ moduleFamilyProj k).app _ z) := by
  rw [show (a ≫ moduleFamilyProj k).app _ z = (moduleFamilyProj k).app _ (a.app _ z) from rfl, ha,
    RanContractible.moduleNerveMap_proj]
  exact congrArg SSet.const ((congr($(congr($(RanContractible.moduleNerveMap_proj S).app
    (op ⦋0⦌))) (vertexOf (C := (semifreeModules S).Obj) X))).trans
      (SSet.const_app_vertex _ _)).symm

variable (ha : a.app _ z = (moduleNerveMap S).app _ (vertexOf (C := (semifreeModules S).Obj) X))
  (hb : b.app _ z = (moduleNerveMap S).app _ (vertexOf (C := (semifreeModules S).Obj) Y))

include ha hb in
/-- The maps give vertical arrows at the point. -/
theorem exists_mapsArrows :
    ∃ ν : liftedMaps X Y ⟶ sectionArrows (moduleFamilyProj k) a b,
      ν ≫ sectionArrows.proj _ _ _ = SSet.const z ∧
        sectionArrows.cylinder ν = mapsCylinder X Y := by
  refine sectionArrows.exists_lift_cylinder (SSet.const z) _ ?_ ?_ ?_
  · rw [SSet.const_comp, ha, ← Category.assoc]
    exact (congrArg (· ≫ moduleNerveMap S)
      (CoherentNerve.BottomAction.ι₀_edges (toLiftedHom X Y))).trans (SSet.const_comp _ _)
  · rw [SSet.const_comp, hb, ← Category.assoc]
    exact (congrArg (· ≫ moduleNerveMap S)
      (CoherentNerve.BottomAction.ι₁_edges (toLiftedHom X Y))).trans (SSet.const_comp _ _)
  · rw [Category.assoc, moduleNerveMap_proj_point ha, SSet.comp_const, SSet.const_comp,
      SSet.comp_const]

/-- **The maps between the values at a point, as vertical arrows at it.** -/
def mapsArrows : liftedMaps X Y ⟶ sectionArrows (moduleFamilyProj k) a b :=
  (exists_mapsArrows ha hb).choose

/-- The arrows are taken at the point. -/
theorem mapsArrows_proj : mapsArrows ha hb ≫ sectionArrows.proj _ _ _ = SSet.const z :=
  (exists_mapsArrows ha hb).choose_spec.1

/-- The cylinder of the arrows is the family of edges of the maps. -/
theorem cylinder_mapsArrows : sectionArrows.cylinder (mapsArrows ha hb) = mapsCylinder X Y :=
  (exists_mapsArrows ha hb).choose_spec.2

/-- The arrows are determined by their point and cylinder. -/
theorem eq_mapsArrows {ν : liftedMaps X Y ⟶ sectionArrows (moduleFamilyProj k) a b}
    (hν : ν ≫ sectionArrows.proj _ _ _ = SSet.const z)
    (hν' : sectionArrows.cylinder ν = mapsCylinder X Y) : ν = mapsArrows ha hb :=
  sectionArrows.hom_ext_cylinder (hν.trans (mapsArrows_proj ha hb).symm)
    (hν'.trans (cylinder_mapsArrows ha hb).symm)

/-- The cylinder of a family of maps. -/
theorem cylinder_comp_mapsArrows {K : SSet.{u + 1}} (y : K ⟶ liftedMaps X Y) :
    sectionArrows.cylinder (y ≫ mapsArrows ha hb) =
      edges (y ≫ toLiftedHom X Y) ≫ moduleNerveMap S := by
  rw [sectionArrows.cylinder_comp, cylinder_mapsArrows, ← Category.assoc]
  refine congrArg (· ≫ _) ((CoherentNerve.BottomAction.comp_nerveMap _ _ _).trans ?_)
  exact CoherentNerve.BottomAction.nerveMap_congr _ _ _
    (whiskerRight_fst_assoc _ _ _) (SSet.comp_const _ _) (whiskerRight_snd _ _)

/-- A family of maps gives arrows at the point. -/
theorem comp_mapsArrows_proj {K : SSet.{u + 1}} (y : K ⟶ liftedMaps X Y) :
    (y ≫ mapsArrows ha hb) ≫ sectionArrows.proj _ _ _ = SSet.const z := by
  rw [Category.assoc, mapsArrows_proj, SSet.comp_const]

variable (hc : c.app _ z = (moduleNerveMap S).app _ (vertexOf (C := (semifreeModules S).Obj) W))

/-- **Composites of maps give composites of arrows.** -/
theorem isComposite_mapsArrows {K : SSet.{u + 1}} (y₁ : K ⟶ liftedMaps X Y)
    (y₂ : K ⟶ liftedMaps Y W) (y₃ : K ⟶ liftedMaps X W)
    (hy : ∀ (d : SimplexCategoryᵒᵖ) (t : K.obj d),
      ((y₃.app d t).down : LevelHom X W d) =
        (show LevelHom X Y d from (y₁.app d t).down) ≫
          (show LevelHom Y W d from (y₂.app d t).down)) :
    sectionArrows.IsComposite (y₁ ≫ mapsArrows ha hb) (y₂ ≫ mapsArrows hb hc)
      (y₃ ≫ mapsArrows ha hc) := by
  refine ⟨(comp_mapsArrows_proj hb hc y₂).trans (comp_mapsArrows_proj ha hb y₁).symm,
    (comp_mapsArrows_proj ha hc y₃).trans (comp_mapsArrows_proj ha hb y₁).symm, ?_⟩
  obtain ⟨P, hP₂, hP₀, hP₁⟩ := CoherentNerve.BottomAction.exists_prism
    (C := (semifreeModules S).Obj) (y₁ ≫ toLiftedHom X Y) (y₂ ≫ toLiftedHom Y W)
    (y₃ ≫ toLiftedHom X W) (fun d t => by
      refine toMapSimplex_injective ((congr($((mapSpaceIso (R := S)
        X W).inv_hom_id_app d) ((y₃.app d t).down))).trans ?_)
      refine (hy d t).trans (Eq.trans ?_ (toMapSimplex_sComp _ _).symm)
      exact congrArg₂ (· ≫ ·)
        (congr($((mapSpaceIso (R := S) X Y).inv_hom_id_app d) ((y₁.app d t).down))).symm
        (congr($((mapSpaceIso (R := S) Y W).inv_hom_id_app d) ((y₂.app d t).down))).symm)
  refine ⟨P ≫ moduleNerveMap S, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, moduleNerveMap_proj_point ha, SSet.comp_const,
      ← Category.assoc (y₁ ≫ mapsArrows ha hb), comp_mapsArrows_proj ha hb y₁]
    simp only [SSet.comp_const, SSet.const_comp]
  · rw [← Category.assoc, hP₂, cylinder_comp_mapsArrows]
  · rw [← Category.assoc, hP₀, cylinder_comp_mapsArrows]
  · rw [← Category.assoc, hP₁, cylinder_comp_mapsArrows]

/-- The vertex of a strict map. -/
abbrev mapVertex (g : X.toDGModule ⟶ Y.toDGModule) : (liftedMaps X Y) _⦋0⦌ :=
  ULift.up (levelHom g (op ⦋0⦌))

/-- **The arrow of a strict map is the edge of its map of tuples.** -/
theorem cylinder_const_mapsArrows (g : X.toDGModule ⟶ Y.toDGModule) {K : SSet.{u + 1}} :
    sectionArrows.cylinder (SSet.const (X := K) (mapVertex g) ≫ mapsArrows ha hb) =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm
        (SemifreeTuples.edge (SemifreeTuples.oneHom (R := S) g)) := by
  have h : SSet.const (X := K) (mapVertex g) ≫ toLiftedHom X Y =
      SSet.const (ULift.up (homEquiv' (C := (semifreeModules S).Obj) X Y (moduleHom g))) := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const (congrArg ULift.up ?_))
    refine toMapSimplex_injective ((congr($((mapSpaceIso (R := S) X Y).inv_hom_id_app
      (op ⦋0⦌)) (levelHom g (op ⦋0⦌)))).trans (Eq.symm ?_))
    exact (congrArg toMapSimplex (Equiv.apply_symm_apply
      (homEquiv' (C := (semifreeModules S).Obj) X Y) _)).trans
        (exists_vertex (M := X) (N := Y) g).choose_spec
  rw [cylinder_comp_mapsArrows, h]
  refine (congrArg (· ≫ moduleNerveMap S) (CoherentNerve.BottomAction.edges_const
    (C := (semifreeModules S).Obj) (moduleHom (M := X) (N := Y) g))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (_ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
    (congrArg SSet.yonedaEquiv.symm ?_))
  refine (congr($(congr($(CoherentNerve.ofNerve_comp_mapOfEnriched
    (semifreeModulesIncl S)).app (op ⦋1⦌))) (ComposableArrows.mk₁ (moduleHom g)))).trans ?_
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  exact (underlying_semifreeModulesIncl_moduleHom (M := X) (N := Y) g).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Maps out of a module with zero differential on the generators that differ on them by
boundaries are joined by an edge of maps. -/
theorem exists_edge_of_gen_sub_eq_d (hX : ∀ i, X.differential i = 0)
    {g g' : X.toDGModule ⟶ Y.toDGModule} (v : X.basis → Y.toDGModule.carrier)
    (hv : ∀ i, v i ∈ Y.toDGModule.deg (X.degree i + 1))
    (hg : ∀ i, g.toLinearMap (X.gen i).val - g'.toLinearMap (X.gen i).val =
      Y.toDGModule.d (v i)) :
    ∃ e : (liftedMaps X Y) _⦋1⦌, (liftedMaps X Y).δ 1 e = mapVertex g ∧
      (liftedMaps X Y).δ 0 e = mapVertex g' := by
  suffices h : DGModule.homClass (DGModule.homCycleOfHom g) =
      DGModule.homClass (DGModule.homCycleOfHom g') by
    obtain ⟨e, he, he'⟩ := DGModule.exists_edge_of_homClass_eq h
    exact ⟨ULift.up e, congrArg ULift.up he, congrArg ULift.up he'⟩
  refine sub_eq_zero.1 ((QuotientAddGroup.mk_sub _ _ _).symm.trans ?_)
  have hH := SemifreeModule.gradedExtend_mem (M := X) (N := Y.toDGModule) (n := 1) hv
  refine (DGModule.homClass_eq_zero_iff _).2 ⟨_, hH, AddMonoidHom.ext fun x =>
    SemifreeModule.apply_eq_of_support (DGModule.homD_one_mem_homCycles hH).1
      (DGModule.homCycleOfHom g - DGModule.homCycleOfHom g').2.1 x fun i _ => ?_⟩
  rw [DGModule.homD_apply, SemifreeModule.gradedExtend_gen, X.d_gen, hX]
  refine (sub_eq_self.2 ?_).trans (hg i).symm
  exact (congrArg (((1 : ℤ).negOnePow : ℤ) • ·)
    (map_zero (X.gradedExtend Y.toDGModule 1 v))).trans (smul_zero _)

/-- **Maps that differ by boundaries on the generators give homotopic arrows.** -/
theorem exists_homotopy_mapsArrows (hX : ∀ i, X.differential i = 0)
    {g g' : X.toDGModule ⟶ Y.toDGModule} (v : X.basis → Y.toDGModule.carrier)
    (hv : ∀ i, v i ∈ Y.toDGModule.deg (X.degree i + 1))
    (hg : ∀ i, g.toLinearMap (X.gen i).val - g'.toLinearMap (X.gen i).val =
      Y.toDGModule.d (v i)) (K : SSet.{u + 1}) :
    ∃ H : Δ[1] ⊗ K ⟶ sectionArrows (moduleFamilyProj k) a b,
      H ≫ sectionArrows.proj _ _ _ = SSet.const z ∧
        endIncl 0 K ≫ H = SSet.const (mapVertex g) ≫ mapsArrows ha hb ∧
        endIncl 1 K ≫ H = SSet.const (mapVertex g') ≫ mapsArrows ha hb := by
  obtain ⟨e, he, he'⟩ := exists_edge_of_gen_sub_eq_d hX v hv hg
  have h : ∀ (ε : Fin 2) (t : (liftedMaps X Y) _⦋0⦌),
      (liftedMaps X Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ ε).op e = t →
      endIncl ε K ≫ fst _ _ ≫ SSet.yonedaEquiv.symm e ≫ mapsArrows ha hb =
        SSet.const t ≫ mapsArrows ha hb := fun ε t ht => by
    rw [lift_fst_assoc, ← Category.assoc, SSet.const_comp]
    refine congrArg (fun t => SSet.const (X := K) t ≫ mapsArrows ha hb) (Eq.trans ?_ ht)
    exact congrArg (fun w => (liftedMaps X Y).map w e)
      (congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))
  refine ⟨fst _ _ ≫ SSet.yonedaEquiv.symm e ≫ mapsArrows ha hb, ?_, h 0 _ ?_, h 1 _ ?_⟩
  · rw [Category.assoc, comp_mapsArrows_proj, SSet.comp_const]
  · rw [← he]
    exact congrArg (fun w => (liftedMaps X Y).map w e) (congrArg Quiver.Hom.op (by decide))
  · rw [← he']
    exact congrArg (fun w => (liftedMaps X Y).map w e) (congrArg Quiver.Hom.op (by decide))

section StrictModels

variable {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  {φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _} {M N : SemifreeModule R.obj}

/-- **Between strict base changes the maps as arrows are the comparison at an object.** -/
theorem valueIncl_comp_eq_mapsArrows
    {m : Export.relativeNerve (StrictModels.valueDiagram φ M N) ⟶
      sectionArrows (moduleFamilyProj k) (StrictModels.strictSection φ M)
        (StrictModels.strictSection φ N)}
    (hm : m ≫ sectionArrows.proj _ _ _ = Export.relativeNerve.proj _)
    (hm' : sectionArrows.arrow m = (StrictModels.valueArrows φ M N).cylinder) (i : J) :
    valueIncl (StrictModels.valueDiagram φ M N) i ≫ m =
      mapsArrows (StrictModels.strictSection_app_objVertex φ M i)
        (StrictModels.strictSection_app_objVertex φ N i) := by
  refine eq_mapsArrows _ _ ?_ (StrictModels.cylinder_valueIncl_comp hm' i)
  exact (Category.assoc _ _ _).trans
    ((congrArg (valueIncl (StrictModels.valueDiagram φ M N) i ≫ ·) hm).trans
      (InfinityCat.Monadicity.valueIncl_proj i))

end StrictModels

end SatakeTheory.RankOne.DerivedGeometry.ModuleArrows
