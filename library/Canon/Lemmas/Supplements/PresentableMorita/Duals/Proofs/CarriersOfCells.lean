import Canon.Bridge.Proofs.FactorizationHomology.GridValues.CellSection
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.GammaSpan
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit
import Canon.Lemmas.Supplements.PresentableMorita.Duals.CellDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.GeneratedTransfer
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidLines

/-!
# The diagrams of the cells of a Morita category

A cell of the Morita category of the rectification of a symmetric monoidal infinity-category comes
from slice sections.  These have values in the infinity-category, a diagram on pairs of simplices.
The cell is rigid exactly if this diagram has rigid carriers.

## Main results

* `Supplements.isRigidCell_iff_hasRigidCarriers`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityCat.Rectification
open Canon (NerveSection relativeNerve SegalGamma MultiSimplex bindingShape bindingPair)
open Canon.Planar (levelIndex)
open HigherCat.Bridge (downFunctor overChainIso)
open Published3.Links.UnderlyingTensors renaming gammaBase → nerveBase
open SSet hiding core coreMap

noncomputable section

namespace Supplements

attribute [local instance] uliftCategory

variable {X V W : SSet.{u}} {q : X ⟶ NFin.{u}} {f : X ⟶ V} {w : W ⟶ V}

section Reindexing

variable {I I' : Type} [SmallCategory I] [SmallCategory I'] {Y : SSet.{0}} {p : Y ⟶ nerve I}

/-- The relative nerve of a restricted diagram maps to that of the diagram. -/
def restrictedNerve (L : I ⥤ I') (F : I' ⥤ SSet.{u}) : relativeNerve (L ⋙ F) ⟶ relativeNerve F where
  app _ := ↾fun s => { base := s.base ⋙ L, fibre := s.fibre, compat := s.compat }
  naturality _ _ _ := rfl

/-- A section of a restricted diagram, as a section of the diagram. -/
theorem sectionEquiv_ofComp (L : I ⥤ I') (F : I' ⥤ SSet.{u}) (s : NerveSection p (L ⋙ F)) :
    (Canon.RelativeNerve.sectionEquiv (NerveSection.ofComp (q := p) (G₀ := L) (F := F) s)).1 =
      (Canon.RelativeNerve.sectionEquiv s).1 ≫ restrictedNerve L F := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg F.map (eqToHom_map L
    (NerveSection.right_chain_map p (Canon.RelativeNerve.initialSegment j).op z.down)).symm) _)
      (s.app (Y.map (Canon.RelativeNerve.initialSegment j).op z.down))

end Reindexing

section Cells

variable (n : ℕ)

/-- One copy of the cells of the shapes, in the numbering of the tuples of edges. -/
def levelCells : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u} :=
  (downFunctor.{u} n).op ⋙ levelIndex (SegalGamma.mk 1) n ⋙ FinPtd.ofSegal.{u}

/-- The two numberings. -/
def levelCellsIso : (gammaIndex.{u} n).obj (1 : ℕ) ≅ levelCells.{u} n :=
  NatIso.ofComponents (F := (gammaIndex.{u} n).obj (1 : ℕ)) (G := levelCells.{u} n)
    (fun a => ((gridIndexIso.{u} n).app ((1 : ℕ), op a.unop.shape)).symm)
    fun {a b} g => by
      let g' : op a.unop.shape ⟶ op b.unop.shape := (downFunctor.{u} n).op.map g
      have h₁ := (gridIndexIso.{u} n).inv.naturality
        (Prod.mkHom (@CategoryStruct.id HigherCat.SegalGamma _ (1 : ℕ)) g')
      refine Eq.trans h₁ (congrArg (_ ≫ ·) ?_)
      exact congrArg (fun t => FinPtd.ofSegal.{u}.map (SegalGamma.smash.map
        (Prod.mkHom t ((SegalGamma.ofSimplices n).map g'))))
          (HigherCat.Bridge.toCanonGamma.map_id _)

variable (hq : InfinityCat.IsSymmetricMonoidal q)

/-- The comparison of the relative nerve of the grids with that of the rectified diagram. -/
def gridNerveMap : relativeNerve (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)) ⟶
    relativeNerve (straighten q) :=
  (HigherCat.Bridge.reindexIso (levelCells.{u} n ⋙ straighten q)).hom ≫
    nerveAlong (levelCells.{u} n) (straighten q)

/-- The comparison of the relative nerves is that of the transported slice sections. -/
theorem gammaToRelative_gridNerveMap :
    (gammaToRelative q n).app (1 : ℕ) ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)) ≫ gridNerveMap n hq =
      alongMap q (levelCellsIso.{u} n).hom ≫ alongElements q (levelCells.{u} n) ≫
        elementsToRelativeNerve q := by
  have key : (HigherCat.Bridge.reindexIso ((gammaIndex.{u} n).obj (1 : ℕ) ⋙ straighten q)).inv ≫
      Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)) ≫ gridNerveMap n hq =
        Canon.RelativeNerve.mapNat
          (Functor.whiskerRight (levelCellsIso.{u} n).hom (straighten q)) ≫
            nerveAlong (levelCells.{u} n) (straighten q) := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun j => rfl))
  refine ((Category.assoc _ _ _).trans
    (congrArg (alongToRelativeNerve q ((gammaIndex.{u} n).obj (1 : ℕ)) ≫ ·) key)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (· ≫ nerveAlong (levelCells.{u} n) (straighten q))
    (alongMap_alongToRelativeNerve (p := q) (levelCellsIso.{u} n).hom)).symm.trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (alongMap q _ ≫ ·) (alongToRelativeNerve_nerveAlong (p := q) (levelCells.{u} n))

variable {n} {K : Fin n → SimplexCategory}

/-- The pairs of simplices over `K` in the two universes. -/
def overLift (K : Fin n → SimplexCategory) :
    (Over (DeltaN.of.{u} K))ᵒᵖ ⥤ ULift.{u} (Over (K : MultiSimplex n))ᵒᵖ :=
  (HigherCat.Bridge.overDown K).op ⋙ ULift.upFunctor

/-- Their chains. -/
theorem overLift_comp : nerveMap (overLift.{u} K) ≫ liftNerve _ = (overChainIso.{u} K).hom :=
  rfl

/-- A section of the grids, as a diagram in the relative nerve of the rectified diagram. -/
theorem sectionDiagram_gammaSection
    (s : NerveSection (nerveMap (Over.forget (K : MultiSimplex n)).op)
      (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1))) :
    sectionDiagram (gammaSection s) = liftNerve _ ≫ (Canon.RelativeNerve.sectionEquiv s).1 ≫
      gridNerveMap n hq ≫ (segalReindexIso (straighten q)).inv :=
  congrArg (liftNerve _ ≫ ·) (sectionEquiv_ofComp (levelIndex (SegalGamma.mk 1) n)
    (symmetricMonoidal hq).diagram s)

/-- Two ways around a diagram of maps. -/
theorem comp_eq_of_squares {C : Type*} [Category* C] {A B G T U R S Y Z : C} {N : A ⟶ B}
    {l : B ⟶ G} {σ : G ⟶ U} {m : U ⟶ R} {i : R ⟶ S} {g : S ⟶ Y} {d : B ⟶ S} (hd : d = l ≫ σ ≫ m ≫ i)
    {L : A ⟶ T} {t : T ⟶ U} (hL : L ≫ t = (N ≫ l) ≫ σ) {a : T ⟶ Z} {e : Z ⟶ R}
    (ht : t ≫ m = a ≫ e) : N ≫ d ≫ g = (L ≫ a) ≫ e ≫ i ≫ g := by
  subst hd
  have h₁ := hL =≫ (m ≫ i ≫ g)
  have h₂ := L ≫= (ht =≫ (i ≫ g))
  simp only [Category.assoc] at h₁ h₂ ⊢
  exact h₁.symm.trans h₂

/-- **Slice sections over a section of the grids have equivalent values.** -/
theorem areNaturallyEquivalent_sectionDiagram [Quasicategory X]
    {g : relativeNerve (symmetricMonoidal hq).diagram ⟶ X}
    (hg : AreNaturallyEquivalent
      (elementsToRelativeNerve q ≫ (segalReindexIso (straighten q)).inv ≫ g) (elementsToTotal q))
    (s : NerveSection (nerveMap (Over.forget (K : MultiSimplex n)).op)
      (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)))
    (L : NDelta.over.{u} K ⟶ (gammaSections q n).obj (1 : ℕ))
    (hL : L ≫ (gammaToRelative q n).app (1 : ℕ) ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)) =
      (overChainIso K).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1) :
    AreNaturallyEquivalent (nerveMap (overLift.{u} K) ≫ sectionDiagram (gammaSection s) ≫ g)
      (L ≫ alongToTotal q ((gammaIndex n).obj (1 : ℕ))) := by
  have e : nerveMap (overLift.{u} K) ≫ sectionDiagram (gammaSection s) ≫ g =
      (L ≫ alongMap q (levelCellsIso.{u} n).hom ≫ alongElements q (levelCells.{u} n)) ≫
        elementsToRelativeNerve q ≫ (segalReindexIso (straighten q)).inv ≫ g :=
    comp_eq_of_squares (sectionDiagram_gammaSection hq s) hL ((Category.assoc _ _ _).trans
      ((gammaToRelative_gridNerveMap n hq).trans (Category.assoc _ _ _).symm))
  rw [e]
  refine (hg.comp_left _).trans ?_
  obtain ⟨H, h₀, h₁, hH, -⟩ := exists_transformation_alongMap (q := q) (levelCellsIso.{u} n) L
  refine ⟨H, h₀.trans ?_, h₁, hH⟩
  rfl

end Cells

section Points

open HigherCat

variable {n : ℕ} {K : Fin (n + 1) → SimplexCategory}

/-- The first member of a chain of diagrams. -/
def firstCellDiagram {C : SSet.{u}} (l : (((algAmbient n).obj C).obj (op K)) _⦋0⦌) :
    NDelta.over.{u} ((initFunctor n).obj K) ⟶ C :=
  (homVertexEquiv _ _).symm ((SSet.evalAt _ (SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const _ _ 0))).app _ l)

/-- It is natural. -/
theorem firstCellDiagram_map {C D : SSet.{u}} (φ : C ⟶ D)
    (l : (((algAmbient n).obj C).obj (op K)) _⦋0⦌) :
    firstCellDiagram ((((algAmbient n).map φ).app (op K)).app _ l) = firstCellDiagram l ≫ φ := by
  rfl

/-- The diagram of a cell. -/
theorem cellDiagram_eq (y : (((gammaAmbient X n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    cellDiagram y = firstCellDiagram (C := (ihom _).obj X ⊗ NDelta n) y ≫
      fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))) := by
  rfl

/-- The value of a family of maps at a vertex. -/
theorem curry_comp_evalAt {A T C : SSet.{u}} (h : A ⊗ T ⟶ C) (k : A _⦋0⦌) :
    MonoidalClosed.curry h ≫ SSet.evalAt _ k = lift (SSet.const k) (𝟙 _) ≫ h := by
  rw [comp_evalAt, MonoidalClosed.uncurry_curry]

/-- The values of slice sections in the powers. -/
theorem gammaToPower_comp_evalAt (q : X ⟶ NFin.{u}) (n : ℕ) (m : HigherCat.SegalGamma) :
    ((gammaToPower q n).app m ≫ (deltaPower q n m).ι) ≫
      fst _ _ ≫ SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))) =
        alongToTotal q ((gammaIndex n).obj m) := by
  have hG : (gammaIndex.{u} n).obj m = Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj
      (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))) (𝟭 _) ⋙
        (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      show FinPtd.smash.map (Prod.mkHom (FinPtd.ofGamma.{u}.map (𝟙 m))
          ((DeltaN.cut.{u} n).map g)) =
        FinPtd.smash.map (Prod.mkHom (𝟙 (FinPtd.ofGamma.{u}.obj m)) ((DeltaN.cut.{u} n).map g))
      exact congrArg FinPtd.smash.map (Prod.ext (FinPtd.ofGamma.{u}.map_id m) rfl)
  refine Eq.trans ?_ (lift_const_alongEval (Under.mk (𝟙 _)) (gammaArrow n m) hG
    fun a => FinPtd.smash.map_id _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    ((congrArg (· ≫ fst _ _) (alongToSections_ι (p := q) (gammaArrow n m))).trans
      (lift_fst _ _)))).trans ?_)
  exact curry_comp_evalAt _ _

/-- The first member of a chain of diagrams that is given as a map. -/
theorem firstCellDiagram_yonedaEquiv {C : SSet.{u}}
    (m : NDelta.over.{u} ((initFunctor n).obj K) ⊗
      (SSet.stdSimplex.{u}.obj (K (Fin.last n)) ⊗ Δ[0]) ⟶ C) :
    firstCellDiagram (SSet.yonedaEquiv (MonoidalClosed.curry (MonoidalClosed.curry m))) =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
        SSet.stdSimplex.objEquiv.symm (𝟙 _))) ≫ m := by
  have h : (SSet.evalAt ((ihom (NDelta.over.{u} ((initFunctor n).obj K))).obj C)
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).app _
        (SSet.yonedaEquiv (MonoidalClosed.curry (MonoidalClosed.curry m))) =
      (lift (SSet.const (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) (𝟙 _) ≫
        MonoidalClosed.curry m).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _)) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (curry_comp_evalAt (MonoidalClosed.curry m) _) _) _
  refine (congrArg (homVertexEquiv _ _).symm h).trans ?_
  rw [← MonoidalClosed.curry_natural_left, homVertexEquiv_symm_app_curry, ← Category.assoc]
  rfl

/-- The diagram of a section in the space of cells. -/
theorem firstCellDiagram_moritaSpaceIncl {S : Canon.SymmetricMonoidalQuasicategory.{u}} {a : ℕ}
    (x : moritaLevel S 1 a 0 _⦋0⦌) :
    firstCellDiagram (n := 2) (K := bindingShape a 0) ((((HigherCat.Bridge.moritaSpaceIncl
      (S.gridDiagram 2)).app (SegalGamma.mk 1)).app (op (bindingShape a 0))).app _ x) =
        (overChainIso (bindingPair a 0)).hom ≫
          (Canon.RelativeNerve.sectionEquiv (x.1.atVertex 0 0)).1 := by
  refine (firstCellDiagram_yonedaEquiv _).trans ?_
  refine Eq.trans (congrArg (fun t => _ ≫ (HigherCat.Bridge.paramChainIso _ _ _).hom ≫ t)
    (Canon.RelativeNerve.uliftMap_sectionEquiv x.1 _).symm) (Eq.trans ?_
      (congrArg ((overChainIso (bindingPair a 0)).hom ≫ ·)
        (Canon.RelativeNerve.uliftMap_sectionEquiv x.1 _)))
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine congrArg (fun t => (Canon.RelativeNerve.sectionEquiv x.1).1.app m ⟨t⟩) ?_
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The line at a letter and the row over it. -/
def letterLineIso {a : ℕ} (ξ : ⦋1⦌ ⟶ ⦋a⦌) :
    letterLine.{u} (K := (initFunctor 2).obj (bindingShape a 0)) ξ ⋙ overLift.{u} _ ≅
      pairRow ξ ⋙ ULift.upFunctor :=
  NatIso.ofComponents (fun _ => ULift.upFunctor.mapIso (Iso.op (Over.isoMk
    (pairIso (Iso.refl _) (Iso.refl _))
    (pair_hom_ext (Category.id_comp ξ) (SimplexCategory.isTerminalZero.hom_ext _ _)))))
    fun f => Quiver.Hom.unop_inj (Over.OverMorphism.ext (pair_hom_ext rfl
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)))

/-- The diagram of a cell that comes from slice sections. -/
theorem cellDiagram_eq_of_gammaToPower (q : X ⟶ NFin.{u})
    {l : (((algAmbient n).obj ((gammaSections q n).obj (1 : ℕ))).obj (op K)) _⦋0⦌}
    {y : (((gammaAmbient X n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    (hy : (((algAmbient n).map ((gammaToPower q n).app (1 : ℕ) ≫
      (deltaPower q n (1 : ℕ)).ι)).app (op K)).app _ l = y) :
    cellDiagram y = firstCellDiagram l ≫ alongToTotal q ((gammaIndex n).obj (1 : ℕ)) := by
  subst hy
  refine (cellDiagram_eq _).trans ((congrArg (· ≫ _) (firstCellDiagram_map _ l)).trans ?_)
  exact (Category.assoc _ _ _).trans
    (congrArg (firstCellDiagram l ≫ ·) (gammaToPower_comp_evalAt q n (1 : ℕ)))

/-- The section of a cell that comes from slice sections. -/
theorem firstCellDiagram_comp_gammaToRelative (hq : InfinityCat.IsSymmetricMonoidal q) {a : ℕ}
    {l : (((algAmbient 2).obj ((gammaSections q 2).obj (1 : ℕ))).obj
      (op (bindingShape a 0))) _⦋0⦌}
    {x : moritaLevel (symmetricMonoidal hq) 1 a 0 _⦋0⦌}
    (hx : (((algAmbient 2).map ((gammaToRelative q 2).app (1 : ℕ) ≫
      Canon.RelativeNerve.mapNat ((HigherBord.gridDiagramIso hq 2).hom.app
        (SegalGamma.mk 1)))).app (op (bindingShape a 0))).app _ l =
      (((HigherCat.Bridge.moritaSpaceIncl ((symmetricMonoidal hq).gridDiagram 2)).app
        (SegalGamma.mk 1)).app (op (bindingShape a 0))).app _ x) :
    firstCellDiagram l ≫ (gammaToRelative q 2).app (1 : ℕ) ≫
      Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq 2).inv.app (1 : ℕ)) =
        (overChainIso (bindingPair a 0)).hom ≫
          (Canon.RelativeNerve.sectionEquiv (x.1.atVertex 0 0)).1 := by
  refine Eq.trans ?_ ((congrArg firstCellDiagram hx).trans (firstCellDiagram_moritaSpaceIncl x))
  refine Eq.trans ?_ (firstCellDiagram_map _ l).symm
  have e : (HigherBord.gridDiagramIso hq 2).hom.app (SegalGamma.mk 1) =
      (gammaDiagramsIso hq 2).inv.app (1 : ℕ) := Category.comp_id _
  rw [e]
  rfl

/-- Rigid cells have rigid rows in their diagrams. -/
theorem isRigidCell_iff_hasRigidCarriers {S : Canon.SymmetricMonoidalQuasicategory.{u}}
    {h : relativeNerve S.diagram ⟶ V} (hw : IsCoCartesianFibration w) {a : ℕ}
    (x : moritaLevel S 1 a 0 _⦋0⦌) : IsRigidCell h w x ↔
      HasRigidCarriers (K := (initFunctor 2).obj (bindingShape a 0)) w
        (nerveMap (overLift.{u} _) ≫ sectionDiagram (cellSection x) ≫ h) := by
  refine forall_congr' fun ξ => Iff.trans ?_ (isRigid_liftDiagram_restrict hw _ _ _).symm
  exact (isRigid_iff (Functor.whiskerRight (letterLineIso ξ).hom
    (liftDiagram w (sectionDiagram (cellSection x) ≫ h)))
    (fun _ => quasicategory_liftDiagram hw _ _) (fun _ => quasicategory_liftDiagram hw _ _)
    fun k =>
      have := quasicategory_liftDiagram hw (sectionDiagram (cellSection x) ≫ h)
        ((letterLine.{u} (K := (initFunctor 2).obj (bindingShape a 0)) ξ ⋙ overLift.{u} _).obj k)
      isEquivalence_of_isIso ((liftDiagram w (sectionDiagram (cellSection x) ≫ h)).mapIso
        ((letterLineIso ξ).app k)).hom).symm

/-- **A cell is rigid exactly if its diagram has rigid carriers**, for corresponding cells of the
composite algebras and of the Morita category of the rectification. -/
theorem mk_mem_rigidArrows_iff_hasRigidCarriers [Quasicategory V]
    (hq : InfinityCat.IsSymmetricMonoidal q)
    {g : relativeNerve (symmetricMonoidal hq).diagram ⟶ X}
    (hg : AreNaturallyEquivalent
      (elementsToRelativeNerve q ≫ (segalReindexIso (straighten q)).inv ≫ g) (elementsToTotal q))
    (H : HasGeneratedLifts (nerveBase (symmetricMonoidal hq).diagram) (g ≫ f) w)
    {l : (((algAmbient 2).obj ((gammaSections q 2).obj (1 : ℕ))).obj
      (op (bindingShape 1 0))) _⦋0⦌}
    {y : (((gammaAmbient X 2).obj (1 : ℕ)).obj (op (bindingShape 1 0))) _⦋0⦌}
    {x : moritaLevel (symmetricMonoidal hq) 1 1 0 _⦋0⦌}
    (hy : (((algAmbient 2).map ((gammaToPower q 2).app (1 : ℕ) ≫
      (deltaPower q 2 (1 : ℕ)).ι)).app (op (bindingShape 1 0))).app _ l = y)
    (hx : (((algAmbient 2).map ((gammaToRelative q 2).app (1 : ℕ) ≫
      Canon.RelativeNerve.mapNat ((HigherBord.gridDiagramIso hq 2).hom.app
        (SegalGamma.mk 1)))).app (op (bindingShape 1 0))).app _ l =
      (((HigherCat.Bridge.moritaSpaceIncl ((symmetricMonoidal hq).gridDiagram 2)).app
        (SegalGamma.mk 1)).app (op (bindingShape 1 0))).app _ x) :
    SSet.π₀.mk x ∈ rigidArrows (g ≫ f) w ↔ HasRigidCarriers w (cellDiagram y ≫ f) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory X := quasicategory_of_innerFibration q
  have hw := H.isCoCartesianFibration
  have key := (areNaturallyEquivalent_sectionDiagram hq hg (x.1.atVertex 0 0) _
    (firstCellDiagram_comp_gammaToRelative hq hx)).comp_right f
  refine (mk_mem_rigidArrows_iff H).trans ((isRigidCell_iff_hasRigidCarriers hw x).trans ?_)
  rw [cellDiagram_eq_of_gammaToPower q hy]
  exact hasRigidCarriers_congr hw key

end Points

end Supplements

end
