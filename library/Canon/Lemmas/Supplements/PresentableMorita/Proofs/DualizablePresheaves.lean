import Canon.Lemmas.InfinityCat.RelativeSections
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AtomicPoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.IdentityCarriers
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.OppositeCarriers
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointedFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RightAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallAlgebrasMap
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallCellAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallObjects
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FullyDualizable
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SourceMonoidal
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitAlgebras
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitPresheaves

/-!
# The algebras of presheaves on rigid braided categories are fully dualizable

A rigid algebra with two compatible multiplications among small infinity-categories gives one among
presentable infinity-categories, its presheaves.  With its unit as a point this algebra is fully
dualizable.  So are in particular the presheaves on rigid braided categories.

## Main results

* `Supplements.mem_range_dualPartIncl_of_hasRigidCarriers`
* `Supplements.exists_presheafObjects_dualizable`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat HigherFusion CobordismLurie.DualizablePart
open Canon (bindingShape)

noncomputable section

namespace Supplements

attribute [local irreducible] underlyingSegal

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)

include hT

variable (P : PresentableMorita S T) (F : PresheafFunctor S.proj S.toPrL)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {ι : A ⟶ gammaAmbient pointedFamilies 2}
  (hι : IsAlgGammaEmbedding (pointedFamiliesProj ≫ CatInftyTimes.proj) ι)

omit P F hι in
/-- An algebra with rigid carriers is in the set, as an object. -/
theorem mk_mem_smallRigidClasses {x : (A.obj (1 : ℕ)).Obj} {a : NDelta.{1} 2 ⟶ CatInftyTimes.{0}}
    (h : AreNaturallyEquivalent ((homVertexEquiv _ _).symm ((algValue (𝟙 pointedFamilies) 2 _).app _
      (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app _ x)) ≫ pointedFamiliesProj) a)
    (h₁ : HasRigidCarriers (smallObjectsProj T)
      (NDelta.overProj ((initFunctor 2).obj (bindingShape 1 0)) ≫ a))
    (h₂ : HasRigidCarriers smallPointsProj
      (NDelta.overProj ((initFunctor 2).obj (bindingShape 1 0)) ≫ a)) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero (bindingShape 1 0)).op).app (op ⦋0⦌) x) ∈
      smallRigidClasses T ι := by
  have : SSet.Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{0}))
  have hab := areNaturallyEquivalent_cellDiagram_toZero (n := 2) ι (bindingShape 1 0) x h
  exact ⟨⟨_, rfl, (hasRigidCarriers_congr
      (hasGeneratedLifts_smallObjects hT).isCoCartesianFibration hab).2 h₁⟩,
    ⟨_, rfl, (hasRigidCarriers_congr
      hasGeneratedLifts_pointedFamilies.isCoCartesianFibration hab).2 h₂⟩⟩

omit hT P F hι in
/-- An algebra of small infinity-categories has points. -/
theorem exists_pointedAlgebraSections
    (s : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) _⦋0⦌) :
    ∃ b : (algebraSections ⟨_, _, isSymmetricMonoidal_pointedFamilies⟩ 2 : SSet.{1}) _⦋0⦌,
      (homVertexEquiv _ _).symm b.1 ≫ pointedFamiliesProj = (homVertexEquiv _ _).symm s.1 := by
  have hs := sectionsWith_vertex (P := fun A => ∀ e, NDelta.IsInertEdge e →
    IsCoCartesianEdge CatInftyTimes.proj (A.app _ e)) (m := NDelta.cut 2) s
  obtain ⟨b, hb⟩ := exists_pointedAlgebra two_pos
    (inferInstance : InfinityCat.IsSymmetricMonoidal CatInftyTimes.proj.{0})
    isPointedObjects_pointedFamilies hs.1
  refine ⟨sectionsWithVertex (Q := fun A => ∀ e, NDelta.IsInertEdge e →
    IsCoCartesianEdge (pointedFamiliesProj ≫ CatInftyTimes.proj) (A.app _ e)) b
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CatInftyTimes.proj) hb).trans hs.1))
    fun e he =>
      (isCoCartesianEdge_pointedFamilies_iff _).2
        ((congrArg (fun t => IsCoCartesianEdge CatInftyTimes.proj (t.app (op ⦋1⦌) e)) hb).mpr
          (hs.2 e he)), ?_⟩
  exact (congrArg (· ≫ pointedFamiliesProj) ((homVertexEquiv _ _).symm_apply_apply b)).trans hb

variable {Ψ : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) ⟶
    (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1})}
  (hΨ : Ψ ≫ (algebraSections _ 2).ι = (algebraSections _ 2).ι ≫ (ihom _).map F.functor)

omit hT P hι in
include hΨ in
/-- The presheaves of an algebra, with and without points. -/
theorem app_eq_of_pointedAlgebra {H : pointedFamilies ⟶ S.V}
    (hH : H = pointedFamiliesProj ≫ F.functor)
    {Ψ' : (algebraSections ⟨_, _, isSymmetricMonoidal_pointedFamilies⟩ 2 : SSet.{1}) ⟶
      (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1})}
    (hΨ' : Ψ' ≫ (algebraSections _ 2).ι = (algebraSections _ 2).ι ≫ (ihom _).map H)
    {s : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) _⦋0⦌}
    {b : (algebraSections ⟨_, _, isSymmetricMonoidal_pointedFamilies⟩ 2 : SSet.{1}) _⦋0⦌}
    (hb : (homVertexEquiv _ _).symm b.1 ≫ pointedFamiliesProj = (homVertexEquiv _ _).symm s.1) :
    Ψ.app _ s = Ψ'.app _ b := by
  subst hH
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
  have e₁ : (Ψ.app _ s).1 = ((ihom _).map F.functor).app _ s.1 :=
    app_app_eq_of_comp_eq hΨ s
  have e₂ : (Ψ'.app _ b).1 = ((ihom _).map (pointedFamiliesProj ≫ F.functor)).app _ b.1 :=
    app_app_eq_of_comp_eq hΨ' b
  rw [e₁, e₂, homVertexEquiv_symm_ihom_map, homVertexEquiv_symm_ihom_map, ← hb, Category.assoc]

variable {g : P.pointedFold.core ⟶ (InfinityCat.core
    (algebraSections ⟨S.V, S.proj, S.isSymmetricMonoidal⟩ 2 : SSet.{1}) : SSet.{1})}
  (hgE : InfinityCat.IsEquivalence g) (hgP : g ▷ _ ≫ algebraFamily _ 2 = P.values)

omit hι in
include hΨ hgE hgP in
/-- The presheaves on an algebra of small infinity-categories come, as an algebra with points, from
a composite algebra of pointed small infinity-categories. -/
theorem exists_smallObject
    (s : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) _⦋0⦌)
    (y : P.pointedFold.core _⦋0⦌)
    (hy : SSet.π₀.mk (g.app _ y) = SSet.π₀.mk ((coreMap Ψ).app _ ⟨s, vertex_mem_core _ s⟩)) :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{1} (2 + 1)) (ι : A ⟶ gammaAmbient pointedFamilies 2)
      (J : pointedFamilies ⟶ S.points T) (Φ : A ⟶ P.pointed)
      (x : ((underlyingSegal (2 + 1)).obj (A.obj (1 : ℕ))).Obj),
      IsAlgGammaEmbedding (pointedFamiliesProj ≫ CatInftyTimes.proj) ι ∧
      J ≫ S.pointsProj T = pointedFamiliesProj ≫ F.functor ∧
      (∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
        ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
          IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
            (SSet.opObjEquiv.symm m)) ∧
      Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J 2 ∧
      AreNaturallyEquivalent ((homVertexEquiv _ _).symm ((algValue (𝟙 pointedFamilies) 2 _).app _
        (((ι.app (1 : ℕ)).app (op (zeroIndex (2 + 1)))).app _
          ((((underlyingSegalCounit (2 + 1)).app (A.obj (1 : ℕ))).app
            (op (zeroIndex (2 + 1)))).app _ x))) ≫ pointedFamiliesProj)
              ((homVertexEquiv _ _).symm s.1) ∧
      SSet.π₀.mk ((((underlyingSegal (2 + 1)).map (Φ.app (1 : ℕ))).app
        (op (zeroIndex (2 + 1)))).app _ x) = SSet.π₀.mk y := by
  have h := S.isPointing hT
  have hr := isSymmetricMonoidal_pointedFamilies
  have hg (D : SSet.{1}) (s : D ⟶ NDelta.{1} 1)
      (hs : IsDeltaOfSymmetric (pointedFamiliesProj ≫ CatInftyTimes.proj) s) :=
    hasGoodRelativeTensorProducts_pointedFamilies hs
  have : SSet.Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{0}))
  obtain ⟨A, ι, hι⟩ := exists_isAlgGammaEmbedding hr hg one_le_two
  obtain ⟨-, -, -, -, kA, -⟩ := exists_moritaGamma_span_diagrams hr hg one_le_two hι
  obtain ⟨J, hJ, hJc, hJa⟩ := exists_representablePoints F hT
  obtain ⟨Φ, hΦ⟩ := exists_smallAlgebrasMap F one_le_two P hJ hJc hι
  obtain ⟨Ψ', hΨ'⟩ := exists_algebraSections_comp ⟨_, _, hr⟩ ⟨S.V, S.proj, S.isSymmetricMonoidal⟩
    (H := J ≫ S.pointsProj T) (hJ ▸ pointedFamilies_functor_proj F)
    (hJ ▸ isCoCartesianEdge_pointedFamilies_functor F) 2
  obtain ⟨b, hb⟩ := exists_pointedAlgebraSections s
  have e := app_eq_of_pointedAlgebra F hΨ hJ hΨ' hb
  obtain ⟨x, hx, hxy⟩ := P.exists_object h hr hΦ hgP hΨ' hg (kA (1 : ℕ)) hι hgE
    ⟨b, vertex_mem_core _ b⟩ y (hy.trans (congrArg SSet.π₀.mk (Subtype.ext e)))
  exact ⟨A, ι, J, Φ, x, hι, hJ, hJa, hΦ, hb ▸ hx.comp_right _, hxy⟩

include hι in
/-- The algebras with points that come from rigid algebras are fully dualizable. -/
theorem mem_range_dualPartIncl_of_smallObject {J : pointedFamilies ⟶ S.points T}
    (hJ : J ≫ S.pointsProj T = pointedFamiliesProj ≫ F.functor)
    (hJa : ∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
      ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
        IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
          (SSet.opObjEquiv.symm m)) {Φ : A ⟶ P.pointed}
    (hΦ : Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J 2)
    (hP : IsSymmetricMonoidalComplete P.source)
    (x : ((underlyingSegal 3).obj (A.obj (1 : ℕ))).Obj)
    (hx : SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero (bindingShape 1 0)).op).app (op ⦋0⦌)
      ((((underlyingSegalCounit 3).app (A.obj (1 : ℕ))).app (op (zeroIndex 3))).app _ x)) ∈
        smallRigidClasses T ι) :
    (((Functor.whiskerRight Φ (underlyingSegal 3) ≫
      P.sourceCompletion).app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x ∈
        Set.range
          ((((dualPartIncl P.source).app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)) := by
  have hr := isSymmetricMonoidal_pointedFamilies
  have hg (D : SSet.{1}) (s : D ⟶ NDelta.{1} 1)
      (hs : IsDeltaOfSymmetric (pointedFamiliesProj ≫ CatInftyTimes.proj) s) :=
    hasGoodRelativeTensorProducts_pointedFamilies hs
  have : SSet.Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{0}))
  refine mem_range_dualPartIncl_of_isFullyDualizable (by omega) hP ?_
  exact isFullyDualizable_of_hasRightAdjointCells (C := P.source) hP
    (Functor.whiskerRight Φ (underlyingSegal 3)) P.sourceCompletion (fun k h₀ h₃ =>
      isAdjointIn_rigidClasses hr hg hι (hasGeneratedLifts_smallObjects hT)
        hasGeneratedLifts_pointedFamilies h₀ h₃) (hasRightAdjointCells_small hT P F hι hJ hJa hΦ) x
      (mk_deloopingArrow_mem_cellsWithin (unit_mem_rigidClasses hr hg hι
        (hasGeneratedLifts_smallObjects hT) hasGeneratedLifts_pointedFamilies) x hx)

omit hι in
include hΨ hgE hgP in
/-- **Presheaves on rigid algebras are fully dualizable**, with their units as points. -/
theorem mem_range_dualPartIncl_of_hasRigidCarriers
    (s : (algebraSections CatInftyTimes.symmetricMonoidal.{0} 2 : SSet.{1}) _⦋0⦌)
    (h₁ : HasRigidCarriers (smallObjectsProj T)
      (NDelta.overProj ((initFunctor 2).obj (bindingShape 1 0)) ≫ (homVertexEquiv _ _).symm s.1))
    (h₂ : HasRigidCarriers smallPointsProj
      (NDelta.overProj ((initFunctor 2).obj (bindingShape 1 0)) ≫ (homVertexEquiv _ _).symm s.1))
    (y : P.pointedFold.core _⦋0⦌)
    (hy : SSet.π₀.mk (g.app _ y) = SSet.π₀.mk ((coreMap Ψ).app _ ⟨s, vertex_mem_core _ s⟩)) :
    (P.completion.app _).app _ y ∈
      Set.range ((((dualPartIncl P.source).app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)) := by
  have hP := P.isSymmetricMonoidalComplete_source (S.isPointing hT) one_le_two
  obtain ⟨A, ι, J, Φ, x, hι, hJ, hJa, hΦ, hx, hxy⟩ := exists_smallObject hT P F hΨ hgE hgP s y hy
  exact ((isComponentInclusion_dualPartIncl P.source (1 : ℕ)
    (op (zeroIndex 3))).mem_range_of_π₀_eq (congrArg (SSet.mapπ₀ (P.completion.app _)) hxy)).1
      (mem_range_dualPartIncl_of_smallObject hT P F hι hJ hJa hΦ hP x
        (mk_mem_smallRigidClasses hT hx h₁ h₂))

omit F hι in
/-- **Presheaves on rigid braided categories form algebras, naturally, that are fully dualizable**
with their units as points.  The categories in which all idempotents split are determined by these
algebras, with their equivalences. -/
theorem exists_presheafObjects_dualizable :
    ∃ X : PresheafObjects P, IsComponentEquivalence (nerveMap splitIdempotents.ι ≫ X.r) ∧
      ∀ C : RigidBraided, (P.completion.app _).app _ (X.r.app _ C.vertex) ∈
        Set.range
          ((((dualPartIncl P.source).app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)) := by
  obtain ⟨F, f₀, Ψ, g, X, hf₀, hΨ, hgE, hgP, hX⟩ := exists_presheafObjects_algebras P hT
  have := hgE.1
  have := hgE.2.1
  refine ⟨X, (IsComponentEquivalence.comp_iff (g := g) ?_).1 ?_, fun C => ?_⟩
  · exact isComponentEquivalence_iff_toMetComponents.2 hgE.isWeakEquivalence.toMetComponents
  · rw [Category.assoc]
    exact (isComponentEquivalence_presheafAlgebras F hf₀ hΨ).of_areNaturallyEquivalent
      (hX.symm.comp_left _)
  · have h := hf₀.comp_left (lift (SSet.const C.vertex) (𝟙 _))
    have e := (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ CatInftyTimes.product) ((Category.assoc _ _ _).trans
        (const_comp_algebraFamily f₀ C.vertex))))
    rw [e] at h
    obtain ⟨H, k₀, k₁, -⟩ := hX
    exact mem_range_dualPartIncl_of_hasRigidCarriers hT P F hΨ hgE hgP (f₀.app _ C.vertex).1
      (hasRigidCarriers_identity C h hT _) (hasRigidCarriers_identity_smallPoints C h _) _
      (SSet.π₀.sound (MapEdge.component H k₀ k₁ C.vertex))

end Supplements

end
