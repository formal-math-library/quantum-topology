import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftFormsEquivalence
import Canon.Lemmas.LanglandsSpectral.LS.ModelLifts
import Canon.Lemmas.LanglandsSpectral.RK1.ShiftFormsNatural
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Bridge.SimplicialTuples
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.ShiftEvaluation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.DeformationStarts
import Canon.Lemmas.SatakeTheory.RankOne.NerveFunctors

/-!
# `K ⊕ ΣV` is `K ⊕ V[1]`, naturally in `V`

The animated algebra at the start of the augmentation of a suspended module is isomorphic to that
of the model of `K ⊕ V[1]`, by isomorphisms natural in linear maps of `V`.

## Main definitions

* `LanglandsSpectral.diagramClass`, `LanglandsSpectral.shiftStartClass`.

## Main results

* `LanglandsSpectral.isIso_shiftStartClass`
* `LanglandsSpectral.shiftStartClass_natural`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry CommDGAlgCat
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (hoObj edgeClass)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The animated algebra of a diagram. -/
abbrev diagramVertex (G : ProductDiagram k) : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (ProductDiagram.toAnimated k).app (op ⦋0⦌) (ComposableArrows.mk₀ G)

/-- The class of a map of diagrams between two vertices that are their animated algebras. -/
def diagramClass {u v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} {G G' : ProductDiagram k}
    (hu : u = diagramVertex G) (hv : v = diagramVertex G') (η : G ⟶ G') : hoObj u ⟶ hoObj v :=
  eqToHom (congrArg hoObj hu) ≫ edgeClass ((nerve.edgeMk η).map (ProductDiagram.toAnimated k)) ≫
    eqToHom (congrArg hoObj hv.symm)

/-- Between the animated algebras themselves it is the class of the edge. -/
theorem diagramClass_self {G G' : ProductDiagram k} (η : G ⟶ G') :
    diagramClass rfl rfl η = edgeClass ((nerve.edgeMk η).map (ProductDiagram.toAnimated k)) :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- Classes of maps of diagrams compose. -/
theorem diagramClass_comp {u v w : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {G G' G'' : ProductDiagram k} (hu : u = diagramVertex G) (hv : v = diagramVertex G')
    (hw : w = diagramVertex G'') (η : G ⟶ G') (η' : G' ⟶ G'') :
    diagramClass hu hv η ≫ diagramClass hv hw η' = diagramClass hu hw (η ≫ η') := by
  subst hu hv hw
  rw [diagramClass_self, diagramClass_self, diagramClass_self]
  exact ((diagramClasses k).map_comp η η').symm

/-- A map invertible on classes has an invertible class. -/
theorem isIso_diagramClass {u v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {G G' : ProductDiagram k} (hu : u = diagramVertex G) (hv : v = diagramVertex G') {η : G ⟶ G'}
    (h : IsIso ((diagramClasses k).map η)) : IsIso (diagramClass hu hv η) := by
  subst hu hv
  rw [diagramClass_self]
  exact h

/-- An edge with the value of a map of diagrams has its class. -/
theorem edgeClass_eq_diagramClass {u v : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {G G' : ProductDiagram k} (hu : u = diagramVertex G) (hv : v = diagramVertex G') (η : G ⟶ G')
    (e : Edge u v)
    (h : e.edge = ((nerve.edgeMk η).map (ProductDiagram.toAnimated k)).edge) :
    edgeClass e = diagramClass hu hv η := by
  subst hu hv
  obtain rfl : e = (nerve.edgeMk η).map (ProductDiagram.toAnimated k) := Edge.ext h
  exact (diagramClass_self η).symm

variable (K : CommAlgCat.{u} k)

/-- The diagrams of the square-zero extensions of simplicial modules. -/
abbrev startDiagram : SimplicialObject (ModuleCat.{u} K) ⥤ ProductDiagram k :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K) ⋙
    ProductDiagram.ofSimplicialAlgebra k

/-- The starts of the augmentations are the square-zero extensions. -/
theorem augmentationStart_eq :
    augmentationStart K = nerveMap (startDiagram K) ≫ ProductDiagram.toAnimated k := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (β_ (Δ[1] : SSet.{u + 1}) (nerve (SimplicialObject (ModuleCat.{u} K)))).hom = ι₀ := by
    ext n x <;> rfl
  rw [augmentationStart, SSet.evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (augmentations K), ← comp_const (𝟙 _) (stdSimplex.obj₀Equiv.symm _),
    ← lift_whiskerLeft, Category.assoc]
  erw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  rw [comp_const, reassoc_of% h, ι₀_nerveHomotopy_assoc,
    ← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
  exact (nerveMap_comp_assoc _ _ _).symm

/-- The algebra at the start of a simplicial module, as that of a diagram. -/
theorem augmentationStart_app_eq (M : SimplicialObject (ModuleCat.{u} K)) :
    (augmentationStart K).app _ (moduleVertex M) =
      diagramVertex ((startDiagram K).obj M) :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) (moduleVertex M)) (augmentationStart_eq K)).trans
    (congrArg ((ProductDiagram.toAnimated k).app _) (ComposableArrows.ext₀
      (F := (nerveMap (startDiagram K)).app (op ⦋0⦌) (moduleVertex M))
      (G := ComposableArrows.mk₀ ((startDiagram K).obj M)) rfl))

variable {K}

/-- The class of a map between starts is that of its map of diagrams. -/
theorem startClass_eq {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M') :
    startClass f = diagramClass (augmentationStart_app_eq K M) (augmentationStart_app_eq K M')
      ((startDiagram K).map f) := by
  refine edgeClass_eq_diagramClass _ _ _ _ ?_
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk f).edge)
    (augmentationStart_eq K)).trans ?_
  exact congrArg ((ProductDiagram.toAnimated k).app _) (nerveMap_app_mk₁ (startDiagram K) f)

variable [Algebra ℚ k]

/-- The class of a map of resolved algebras is that of its map of diagrams. -/
theorem resolvedClass_eq_diagramClass {A B : CommDGAlgCat.{u} k} (g : A ⟶ B) :
    resolvedClass g = diagramClass (toAnimated_algebraVertex_eq (resolvedAlgebra A))
      (toAnimated_algebraVertex_eq (resolvedAlgebra B)) (cycleDiagramMap (resolutionMap g)) :=
  edgeClass_eq_diagramClass _ _ _
    ((algebraEdge (R := resolvedAlgebra A) (S := resolvedAlgebra B) (resolutionMap g)).map
      (toAnimated k))
    (toAnimated_algebraEdge_eq (X := resolvedAlgebra A) (Z := resolvedAlgebra B) (resolutionMap g))

/-- The class of the projection of a model. -/
def projectionModelClass (A : CommDGAlgCat.{u} k) :
    hoObj (resolvedPoint A) ⟶
      hoObj (diagramVertex (cycleDiagram A)) :=
  diagramClass (toAnimated_algebraVertex_eq (resolvedAlgebra A)) rfl
    (cycleDiagramMap (DerivedGeometry.resolutionProj A))

/-- Of a connective algebra it is invertible. -/
theorem isIso_projectionModelClass {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) :
    IsIso (projectionModelClass A) :=
  isIso_diagramClass _ _ (isIso_diagramClasses_map_cycleDiagramMap
    (resolvedAlgebra A).2.deg_eq_bot hA (isHomologyBijective_resolutionProj hA))

variable (V : Type u) [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V] [IsScalarTower k K V]

omit [Algebra ℚ k] in
/-- `K ⊕ V[1]` is connective. -/
theorem shift_deg_eq_bot (i : ℤ) (hi : i < 0) : (squareZeroShift k K V 1).obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun a ha => eq_zero_of_neg_shift i hi a ha

/-- The class of `K ⊕ ΣV` to the model of `K ⊕ V[1]`. -/
def shiftStartClass :
    hoObj ((augmentationStart K).app _
        (moduleVertex ((suspendedModules K).obj (ModuleCat.of K V)))) ⟶
      hoObj (resolvedPoint (squareZeroShift k K V 1)) :=
  haveI := isIso_projectionModelClass (shift_deg_eq_bot (K := K) V)
  diagramClass (augmentationStart_app_eq K _) rfl (tuplePoints (shiftSimplicialMap K V)) ≫
    inv (projectionModelClass (squareZeroShift k K V 1))

/-- **It is invertible.** -/
theorem isIso_shiftStartClass : IsIso (shiftStartClass (K := K) V) := by
  have := isIso_projectionModelClass (shift_deg_eq_bot (K := K) V)
  have := isIso_diagramClass (augmentationStart_app_eq K
    ((suspendedModules K).obj (ModuleCat.of K V))) rfl
      (isIso_diagramClasses_map _
        (weakEquivalences_tuplePoints _ (isMooreEquivalence_shiftSimplicialMap K V)))
  unfold shiftStartClass
  infer_instance

/-- **It is natural in linear maps.** -/
theorem shiftStartClass_natural {W : Type u} [AddCommGroup W] [Module k W] [Module K W]
    [Module Kᵐᵒᵖ W] [IsCentralScalar K W] [IsScalarTower k K W] (v : V →ₗ[K] W) :
    startClass ((suspendedModules K).map (ModuleCat.ofHom v)) ≫ shiftStartClass W =
      shiftStartClass V ≫ resolvedClass (coefficientShift v) := by
  have := isIso_projectionModelClass (shift_deg_eq_bot (K := K) V)
  have := isIso_projectionModelClass (shift_deg_eq_bot (K := K) W)
  unfold shiftStartClass
  rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, Category.assoc]
  have hp : resolvedClass (coefficientShift v) ≫ projectionModelClass (squareZeroShift k K W 1) =
      projectionModelClass (squareZeroShift k K V 1) ≫
        diagramClass rfl rfl (cycleDiagramMap (coefficientShift v)) := by
    rw [resolvedClass_eq_diagramClass, projectionModelClass, projectionModelClass]
    refine (diagramClass_comp _ _ _ _ _).trans
      (Eq.trans ?_ (diagramClass_comp _ _ _ _ _).symm)
    exact congrArg (diagramClass _ _) ((cycleDiagramMap_comp _ _).symm.trans
      ((congrArg cycleDiagramMap (resolutionMap_proj (coefficientShift v))).trans
        (cycleDiagramMap_comp _ _)))
  rw [hp, IsIso.inv_hom_id_assoc, startClass_eq]
  refine (diagramClass_comp _ _ _ _ _).trans
    (Eq.trans ?_ (diagramClass_comp _ _ _ _ _).symm)
  exact congrArg (diagramClass _ _) ((map_comp_tuplePoints _ _).trans
    ((congrArg tuplePoints (shiftSimplicialMap_natural v)).trans
      (tuplePoints_comp_cycleDiagramMap _ _).symm))

end SatakeTheory.RankOne.LanglandsSpectral
