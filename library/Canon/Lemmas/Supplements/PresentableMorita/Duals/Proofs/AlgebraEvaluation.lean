import Canon.Lemmas.InfinityCat.BarExistence.ElementsMap
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ModulePoints
import Canon.Lemmas.Supplements.LeftActions.Equivalence
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FacesOfChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.MonoidDiagrams
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.ValueOfCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# The objects of a small algebra as representable presheaves

The objects of a small monoidal infinity-category are read in the presheaves on it, which form a
monoidal infinity-category.

## Main results

* `Supplements.exists_simplexEvaluation`
* `Supplements.isDeltaMonoidal_algebraPointsProj`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Rectification

noncomputable section

namespace Supplements

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL)

/-- **Representable presheaves.** The objects of small infinity-categories map to those of their
infinity-categories of presheaves. -/
theorem exists_representables : ∃ θ : smallPoints ⟶ S.total,
    θ ≫ S.totalProj = smallPointsProj ≫ F.functor ∧
      ∀ e, IsCoCartesianEdge smallPointsProj e → IsCoCartesianEdge S.totalProj (θ.app _ e) := by
  have : Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{0}))
  have h₀ : ι₀ ≫ F.yoneda ≫ CatInftyTimes.product =
      CatInftyTimes.raise ≫ CatInftyTimes.product := by
    rw [reassoc_of% F.ι₀_yoneda]
  have h₁ : ι₁ ≫ F.yoneda ≫ CatInftyTimes.product =
      SSet.uliftFunctor.{2, 1}.map F.functor ≫ S.categories := by
    rw [reassoc_of% F.ι₁_yoneda]
    rfl
  obtain ⟨θ, hθ, hc, -⟩ := exists_map_of_transformation _ h₀ h₁
  have sq := isPullback_elementsPull CatObj.forget F.functor S.categories
  exact ⟨θ ≫ elementsPull CatObj.forget F.functor S.categories, (Category.assoc _ _ _).trans
    ((congrArg (θ ≫ ·) sq.w).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.functor) hθ))), fun e he =>
        (isCoCartesianEdge_elementsPull F.functor S.categories _).2 (hc e he)⟩

variable {F} (N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0})
  {θ : smallPoints ⟶ S.total} (hθ : θ ≫ S.totalProj = smallPointsProj ≫ F.functor)

/-- The objects of a small algebra, as objects of its presheaves. -/
def representables : pullback smallPointsProj (nerveMap algebraWords ≫ N₀) ⟶ algebraPoints F N₀ :=
  pullback.lift (pullback.fst _ _ ≫ θ) (pullback.snd _ _) (by
    rw [Category.assoc, hθ, pullback.condition_assoc, Category.assoc]
    rfl)

/-- They keep coCartesian edges. -/
theorem isCoCartesianEdge_representables
    (hc : ∀ e, IsCoCartesianEdge smallPointsProj e → IsCoCartesianEdge S.totalProj (θ.app _ e))
    {e : (pullback smallPointsProj (nerveMap algebraWords ≫ N₀)) _⦋1⦌}
    (he : IsCoCartesianEdge (pullback.snd _ _) e) :
    IsCoCartesianEdge (algebraPointsProj F N₀) ((representables N₀ hθ).app _ e) := by
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_catElementsProj _) (IsPullback.of_hasPullback _ _) _).1 ?_
  refine (congrArg (IsCoCartesianEdge S.totalProj) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst _ _ _ : representables N₀ hθ ≫ pullback.fst _ _ = _) _) e)).mpr (hc _ ?_)
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback
    (isCoCartesianFibration_catElementsProj _) (IsPullback.of_hasPullback _ _) _).2 he

/-- The objects of small infinity-categories form a coCartesian fibration. -/
theorem isCoCartesianFibration_smallPointsProj : IsCoCartesianFibration smallPointsProj :=
  isCoCartesianFibration_catElementsProj _

/-- The simplices of a small algebra, restricted to its words. -/
def wordLifts (k : SimplexCategoryᵒᵖ) :
    (lastEndWords ⋙ liftDiagram smallPointsProj N₀).obj k ⟶
      straightenObj (pullback.snd smallPointsProj (nerveMap algebraWords ≫ N₀))
        (simplexPoints.{1}.obj k) :=
  (restrictLiftDiagram isCoCartesianFibration_smallPointsProj N₀ algebraWords).app _

/-- **The reading of a small algebra** in its algebra of presheaves. -/
def algebraEvaluation
    (hc : ∀ e, IsCoCartesianEdge smallPointsProj e → IsCoCartesianEdge S.totalProj (θ.app _ e)) :
    SimplexEvaluation (lastEndWords ⋙ liftDiagram smallPointsProj N₀) (algebraPointsProj F N₀) where
  map k := uncurryValue (wordLifts N₀ k) ≫ representables N₀ hθ
  map_proj k := (Category.assoc _ _ _).trans ((congrArg (uncurryValue (wordLifts N₀ k) ≫ ·)
    (pullback.lift_snd _ _ _)).trans (isUnderSection_uncurryValue _).1)
  map_naturality {k l} f := by
    have h := (restrictLiftDiagram isCoCartesianFibration_smallPointsProj N₀
      algebraWords).naturality (simplexPoints.map f)
    refine (Category.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (· ≫ representables N₀ hθ) ?_) (Category.assoc _ _ _))
    exact congrArg uncurryValue h
  isCoCartesianEdge k x e :=
    isCoCartesianEdge_representables N₀ hθ hc ((isUnderSection_uncurryValue _).2 x e)

/-- Each object of a small algebra is read as its representable presheaf. -/
theorem exists_point_algebraEvaluation
    (hc : ∀ e, IsCoCartesianEdge smallPointsProj e → IsCoCartesianEdge S.totalProj (θ.app _ e))
    (z : smallPoints _⦋0⦌)
    (hz : smallPointsProj.app _ z = (nerveMap algebraWords ≫ N₀).app _ (NDelta.corolla 1)) :
    ∃ x, (pullback.fst _ _ : algebraPoints F N₀ ⟶ S.total).app _
      ((algebraEvaluation N₀ hθ hc).point x).1 = θ.app _ z := by
  have hw := isCoCartesianFibration_smallPointsProj
  let j := simplexPoints.{1}.obj (op ⦋1⦌)
  obtain ⟨y, hyz, hy⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback smallPointsProj N₀) z
    (nervePoint (algebraWords.obj j)) (hz.trans (congrArg (N₀.app _) (nerveMap_nervePoint _ j)))
  obtain ⟨x, hx⟩ := exists_app_eq_of_rlp (rlp_evalFibre (isCoCartesianFibration_snd hw N₀)
    (algebraWords.obj j)) ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  refine ⟨x, ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (restrictLiftSections_evalPoint
    (isCoCartesianFibration_snd hw N₀) (isPullback_restrictDiagram smallPointsProj N₀ algebraWords)
    j) (op ⦋0⦌)) x
  let v := ((evalPoint (pullback.snd smallPointsProj (nerveMap algebraWords ≫ N₀)) j).app _
    ((wordLifts N₀ (op ⦋1⦌)).app (op ⦋0⦌) x)).1
  have ht := pullback.lift_fst (f := smallPointsProj) (g := N₀)
    (pullback.fst smallPointsProj (nerveMap algebraWords ≫ N₀))
    (pullback.snd _ _ ≫ nerveMap algebraWords) (by rw [pullback.condition, Category.assoc])
  have hv : (pullback.fst smallPointsProj (nerveMap algebraWords ≫ N₀)).app _ v = z :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht _) v).symm.trans
      ((congrArg ((pullback.fst smallPointsProj N₀).app _)
        ((congrArg Subtype.val h).trans (congrArg Subtype.val hx))).trans hyz)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst _ _ _ : representables N₀ hθ ≫ pullback.fst _ _ = _) _) v).trans
      (congrArg (θ.app _) hv)

/-- **The objects of a small algebra are read** in those of its algebra of presheaves. -/
theorem exists_simplexEvaluation (F : PresheafFunctor S.proj S.toPrL)
    (N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}) :
    ∃ (θ : smallPoints ⟶ S.total) (_ : θ ≫ S.totalProj = smallPointsProj ≫ F.functor)
      (E : SimplexEvaluation (lastEndWords ⋙ liftDiagram smallPointsProj N₀)
        (algebraPointsProj F N₀)),
      (∀ e, IsCoCartesianEdge smallPointsProj e → IsCoCartesianEdge S.totalProj (θ.app _ e)) ∧
      ∀ z : smallPoints _⦋0⦌, smallPointsProj.app _ z =
          (nerveMap algebraWords ≫ N₀).app _ (NDelta.corolla 1) →
        ∃ x, (pullback.fst _ _ : algebraPoints F N₀ ⟶ S.total).app _ (E.point x).1 = θ.app _ z :=
  have ⟨θ, hθ, hc⟩ := exists_representables F
  ⟨θ, hθ, algebraEvaluation N₀ hθ hc, hc, exists_point_algebraEvaluation N₀ hθ hc⟩

/-- The infinity-categories of an algebra in presentable infinity-categories form a monoid. -/
theorem isMonoidDiagram_comp_categories {A : NDelta.{1} 1 ⟶ S.V} (hA : A ≫ S.proj = NDelta.cut 1)
    (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge S.proj (A.app _ e)) :
    IsMonoidDiagram ((NDelta.uliftIso 1).inv ≫ SSet.uliftFunctor.{2, 1}.map A ≫ S.categories) := by
  have : Quasicategory CatInfty.{1} := Straightening.quasicategory_catInfty
  let C : SymmetricMonoidalInfinityCategory.{1} := ⟨S.V, S.proj, S.isSymmetricMonoidal⟩
  let x : (HigherCat.algebraSections C 1 : SSet.{1}) _⦋0⦌ := ⟨homVertexEquiv _ _ A,
    (vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv _ _).symm.injective (by
      rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hA)), (vertex_mem_fullSubcomplex_iff _).2 fun e he => by
        rw [Equiv.symm_apply_apply]
        exact hA' e he⟩
  have h := S.isMonoidDiagram_categories (isEquivalence_of_isIso (𝟙 CatInfty.{1})) x
  have hx : (homVertexEquiv _ _).symm x.1 = A := Equiv.symm_apply_apply _ _
  rwa [hx, Category.comp_id] at h

/-- **The objects of an algebra of presheaves** form a monoidal infinity-category. -/
theorem isDeltaMonoidal_algebraPointsProj (F : PresheafFunctor S.proj S.toPrL)
    {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
    (hN₀ : IsWordAlgebra CatInftyTimes.proj N₀) : IsDeltaMonoidal 1 (algebraPointsProj F N₀) := by
  have : Quasicategory (NDelta.{1} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hA : algebraValues F N₀ ≫ S.proj = NDelta.cut 1 :=
    (congrArg ((nerveMap algebraWords ≫ N₀) ≫ ·) F.functor_proj).trans
      (congrArg (nerveMap algebraWords ≫ ·) hN₀.comp_eq)
  have h := (isMonoidDiagram_comp_categories hA fun e he =>
    F.isCoCartesianEdge _ (hN₀.isCoCartesianEdge _ he)).isDeltaMonoidal
  have sq := isPullback_elementsPull CatObj.forget (algebraValues F N₀) S.categories
  have hp := (isCoCartesianFibration_catElementsProj S.categories).of_isPullback
    (IsPullback.of_hasPullback S.totalProj (algebraValues F N₀))
  have := h.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration
    (catElements.proj (SSet.uliftFunctor.{2, 1}.map (algebraValues F N₀) ≫ S.categories))
  have := hp.1
  have := quasicategory_of_innerFibration (algebraPointsProj F N₀)
  let i : catElements (SSet.uliftFunctor.{2, 1}.map (algebraValues F N₀) ≫ S.categories) ≅
    algebraPoints F N₀ := sq.isoPullback
  exact LeftActions.isDeltaMonoidal_of_isEquivalenceOver
    ((isEquivalence_of_isIso i.hom).isEquivalenceOver h.isCoCartesianFibration hp
      sq.isoPullback_hom_snd) h

end Supplements

end
