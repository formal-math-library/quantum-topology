import Canon.Lemmas.Supplements.MoritaObjects.FirstAlgebra
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AtomicPoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ForgetfulAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MoritaSpan
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RightAdjointCells
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidGenerators
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallAlgebrasMap
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallArrows
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallObjects

/-!
# Right adjoints of presheaves on small 2-morphisms

Presheaves send 2-morphisms between pointed algebras of small infinity-categories with rigid
carriers to 2-morphisms with right adjoints.

## Main results

* `Supplements.hasRightAdjointArrow_of_faces`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat
open Canon (bindingShape)

noncomputable section

attribute [local irreducible] underlyingSegal

namespace Supplements

section General

variable {X V W : SSet.{1}} {q : X ⟶ NFin.{1}} {f : X ⟶ V} {w : W ⟶ V}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {ι : A ⟶ gammaAmbient X 2}

/-- The diagrams of cells are algebras. -/
theorem isCoCartesianEdge_cellDiagram (hq : IsCoCartesianFibration q)
    (hι : IsAlgGammaEmbedding q ι) {K : Fin 3 → SimplexCategory}
    (y : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) (e : (NDelta.over.{1} ((initFunctor 2).obj K)) _⦋1⦌)
    (he : NDelta.IsInertEdge ((NDelta.overProj _).app _ e)) :
    IsCoCartesianEdge q ((cellDiagram (((ι.app (1 : ℕ)).app (op K)).app _ y)).app _ e) := by
  obtain ⟨X, hX, hX'⟩ := IsAlgGammaEmbedding.exists_isComposite_deltaPower hι K y
  have hX'' : X ≫ powerValue q 2 = cellDiagram (((ι.app (1 : ℕ)).app (op K)).app _ y) := hX'
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective (show ComposableArrows _ 1 from e)
  rw [← hX'']
  exact (isCoCartesianEdge_powerValue_iff hq _).2
    (hX.2.2.1.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ f) he)

/-- Maps of multisimplicial spaces are natural. -/
theorem app_multiMap_eq {n : ℕ} {B C : NUpleSimplicialSpace.{1} n} (g : B ⟶ C)
    {K K' : Fin n → SimplexCategory} (t : K' ⟶ K) (y : (B.obj (op K)) _⦋0⦌) :
    (g.app (op K')).app (op ⦋0⦌) ((B.map t.op).app (op ⦋0⦌) y) =
      (C.map t.op).app (op ⦋0⦌) ((g.app (op K)).app (op ⦋0⦌) y) :=
  congrArg (fun f => f.app (op ⦋0⦌) y) (g.naturality t.op)

/-- The diagram of a face. -/
theorem cellDiagram_app_face {K K' : Fin 3 → SimplexCategory} (t : K' ⟶ K)
    (ht : SimplexCategory.const ⦋0⦌ _ 0 ≫ t (Fin.last 2) = SimplexCategory.const ⦋0⦌ _ 0)
    (y : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    cellDiagram (((ι.app (1 : ℕ)).app (op K')).app (op ⦋0⦌)
      (((A.obj (1 : ℕ)).map t.op).app (op ⦋0⦌) y)) =
        NDelta.overMap ((initFunctor 2).map t) ≫
          cellDiagram (((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) y) :=
  (congrArg cellDiagram (app_multiMap_eq (ι.app (1 : ℕ)) t y)).trans (cellDiagram_face t ht _)

/-- The carriers of a face in the set are rigid. -/
theorem hasRigidCarriers_face [SSet.Quasicategory X] [SSet.Quasicategory V]
    (hw : IsCoCartesianFibration w)
    (kA : SSet.KanComplex ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0))))
    {K : Fin 3 → SimplexCategory}
    {y : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌} (t : bindingShape 1 0 ⟶ K)
    (ht : SimplexCategory.const ⦋0⦌ _ 0 ≫ t (Fin.last 2) = SimplexCategory.const ⦋0⦌ _ 0)
    (h : SSet.π₀.mk (((A.obj (1 : ℕ)).map t.op).app _ y) ∈ rigidClasses f w ι) :
    HasRigidCarriers w (NDelta.overMap ((initFunctor 2).map t) ≫
      cellDiagram (((ι.app (1 : ℕ)).app (op K)).app _ y) ≫ f) := by
  have e := cellDiagram_app_face (ι := ι) t ht y
  have h' := (mk_mem_rigidClasses_iff hw kA).1 h
  exact (congrArg (HasRigidCarriers w) ((congrArg (· ≫ f) e).trans (Category.assoc _ _ _))).mp h'

end General

/-- The 1-morphisms with rigid carriers among the algebras of pointed small infinity-categories. -/
abbrev smallRigidClasses (T : CatInfty.{1} ⟶ CatInfty.{1})
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} (ι : A ⟶ gammaAmbient pointedFamilies 2) :
    Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op (bindingShape 1 0)))) :=
  rigidClasses pointedFamiliesProj (smallObjectsProj T) ι ∩
    rigidClasses pointedFamiliesProj smallPointsProj ι

/-- The values of a commutative square of maps. -/
theorem app_eq_of_comp_eq {n : ℕ} {A B C D : SegalGamma ⥤ NUpleSimplicialSpace.{1} n} {f : A ⟶ B}
    {p : B ⟶ C} {i : A ⟶ D} {g : D ⟶ C} (e : f ≫ p = i ≫ g) {K : Fin n → SimplexCategory}
    (y : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ((p.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) (((f.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) y) =
      ((g.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) (((i.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) y) :=
  congrArg (fun f => ((f.app (1 : ℕ)).app (op K)).app (op ⦋0⦌) y) e

/-- The two names of the shape of 1-morphisms. -/
theorem cellIndex_eq_bindingShape : (cellIndexFunctor 2 3).obj (⦋0⦌, ⦋0⦌) = bindingShape 1 0 :=
  funext fun i => by fin_cases i <;> rfl

/-- Rigid carriers for another name of the shape. -/
theorem HasRigidCarriers.of_eqToHom {V W : SSet.{1}} {w : W ⟶ V} {K K' : Fin 3 → SimplexCategory}
    (e : K = K') {D : NDelta.over.{1} ((initFunctor 2).obj K) ⟶ V}
    (h : HasRigidCarriers w (NDelta.overMap ((initFunctor 2).map (eqToHom e.symm)) ≫ D)) :
    HasRigidCarriers w D := by
  subst e
  rwa [eqToHom_refl, CategoryTheory.Functor.map_id, NDelta.overMap_id, Category.id_comp] at h

variable {S : PrLModel} {T : CatInfty.{1} ⟶ CatInfty.{1}} (hT : IsOpposite T)
  (P : PresentableMorita S T) (F : PresheafFunctor S.proj S.toPrL)

/-- The object at the end of a 2-morphism. -/
def endObject : (cellIndexFunctor 2 (2 + 1)).obj (⦋0⦌, ⦋0⦌) ⟶
    (cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌) :=
  (cellIndexFunctor 2 (2 + 1)).map (Prod.mkHom (SimplexCategory.δ 0) (𝟙 ⦋0⦌))

include hT

/-- **Pointed arrows with small values have right adjoints**, if the carriers at their ends are
rigid. -/
theorem hasRightAdjointArrow_of_smallValues {J : pointedFamilies ⟶ S.points T}
    (hJa : ∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
      ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
        IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
          (SSet.opObjEquiv.symm m))
    {z : lastFamily (P.pointed.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌}
    {N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌} (hz : (P.forgetLast.app (op ⦋1⦌)).app _ z = N)
    {D : NDelta.over.{1} ((initFunctor 2).obj ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌))) ⟶
      pointedFamilies}
    (hzD : cellDiagram (((P.pointedι.app (1 : ℕ)).app
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app _ z) = D ≫ J)
    (hND : cellDiagram (((P.plainι.app (1 : ℕ)).app
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app _ N) =
        (D ≫ pointedFamiliesProj) ≫ F.functor)
    (hsR : HasRigidCarriers (smallObjectsProj T)
      (NDelta.overMap ((initFunctor 2).map endObject) ≫ D ≫ pointedFamiliesProj))
    (hN : HasRightAdjointArrow N) : HasRightAdjointArrow z := by
  let s : lastFamily (P.plain.obj (1 : ℕ)) _⦋0⦌ _⦋0⦌ :=
    ((lastFamily (P.plain.obj (1 : ℕ))).δ 0).app _ N
  have hsD : cellDiagram (((P.plainι.app (1 : ℕ)).app
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋0⦌, ⦋0⦌)))).app _ s) =
        (NDelta.overMap ((initFunctor 2).map endObject) ≫ D ≫ pointedFamiliesProj) ≫ F.functor :=
    (cellDiagram_app_face (ι := P.plainι) endObject
      (SimplexCategory.isTerminalZero.hom_ext _ _) N).trans
        ((congrArg (NDelta.overMap ((initFunctor 2).map endObject) ≫ ·) hND).trans
          (Category.assoc _ _ _).symm)
  have hm : z ∈ (fibre (P.forgetLast.app (op ⦋1⦌)) N).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 hz
  have h₁ := P.isAtomic_point hT one_le_two hJa ⟨z, hm⟩ hzD
  have h₂ := P.mem_smallColimitClosure_of_hasRigidCarriers F hT (s := s) hsD hsR
  have h₃ := P.hasRightAdjointArrow_of_forget hT one_le_two hN (x := ⟨z, hm⟩) h₁
  exact h₃ h₂

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {ι : A ⟶ gammaAmbient pointedFamilies 2}
  (hι : IsAlgGammaEmbedding (pointedFamiliesProj ≫ CatInftyTimes.proj) ι)
include hι

/-- **Presheaves on a small 2-morphism have a right adjoint**, if the carriers at its end are
rigid. -/
theorem hasRightAdjointArrow_smallCell {J : pointedFamilies ⟶ S.points T}
    (hJ : J ≫ S.pointsProj T = pointedFamiliesProj ≫ F.functor)
    (hJa : ∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
      ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
        IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
          (SSet.opObjEquiv.symm m)) {Φ : A ⟶ P.pointed}
    (hΦ : Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J 2)
    {x : (((underlyingSegal (2 + 1)).obj (A.obj (1 : ℕ))).obj
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    {y : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    (hy : y = (((underlyingSegalCounit (2 + 1)).app (A.obj (1 : ℕ))).app
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x)
    (h₁ : HasRigidCarriers smallPointsProj (NDelta.overMap ((initFunctor 2).map endFace) ≫
      cellDiagram (((ι.app (1 : ℕ)).app _).app _ y) ≫ pointedFamiliesProj))
    (h₂ : HasRigidCarriers (smallObjectsProj T) (NDelta.overMap ((initFunctor 2).map endObject) ≫
      cellDiagram (((ι.app (1 : ℕ)).app _).app _ y) ≫ pointedFamiliesProj)) :
    HasRightAdjointArrow (Φ := lastFamily (P.pointed.obj (1 : ℕ)))
      (((Φ.app (1 : ℕ)).app (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app
        (op ⦋0⦌) y) := by
  have hzD := (congrArg cellDiagram (app_eq_of_comp_eq hΦ y)).trans (cellDiagram_map J _)
  have hND := (congrArg cellDiagram (app_eq_of_comp_eq P.forget_ι
    (((Φ.app (1 : ℕ)).app (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app
      (op ⦋0⦌) y))).trans
      ((cellDiagram_map (S.pointsProj T) _).trans ((congrArg (· ≫ S.pointsProj T) hzD).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hJ).trans (Category.assoc _ _ _).symm))))
  have hN := congrArg (fun f => (f.app (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app
    (op ⦋0⦌) x) ((underlyingSegalCounit (2 + 1)).naturality (Φ.app (1 : ℕ) ≫ P.forget.app (1 : ℕ)))
  have hr := P.hasRightAdjointArrow_of_small (S.isPointing hT) F (fun e he =>
    (isCoCartesianEdge_pointedFamilies_iff _).1 (isCoCartesianEdge_cellDiagram
      isSymmetricMonoidal_pointedFamilies.isCoCartesianFibration hι y e he)) h₁ _
        (by subst hy; exact hN.symm) hND
  exact hasRightAdjointArrow_of_smallValues hT P F hJa rfl hzD hND h₂ hr

/-- **Presheaves on a 2-morphism between rigid 1-morphisms have a right adjoint.** -/
theorem hasRightAdjointArrow_of_faces {J : pointedFamilies ⟶ S.points T}
    (hJ : J ≫ S.pointsProj T = pointedFamiliesProj ≫ F.functor)
    (hJa : ∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
      ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
        IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
          (SSet.opObjEquiv.symm m)) {Φ : A ⟶ P.pointed}
    (hΦ : Φ ≫ P.pointedι = ι ≫ gammaAmbientMap J 2)
    {x : (((underlyingSegal (2 + 1)).obj (A.obj (1 : ℕ))).obj
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    {y : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    (hy : y = (((underlyingSegalCounit (2 + 1)).app (A.obj (1 : ℕ))).app
      (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌) x)
    (h : ∀ t : bindingShape 1 0 ⟶ (cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌),
      SSet.π₀.mk (((A.obj (1 : ℕ)).map t.op).app (op ⦋0⦌) y) ∈ smallRigidClasses T ι) :
    HasRightAdjointArrow (Φ := lastFamily (P.pointed.obj (1 : ℕ)))
      (((Φ.app (1 : ℕ)).app (op ((cellIndexFunctor 2 (2 + 1)).obj (⦋1⦌, ⦋0⦌)))).app
        (op ⦋0⦌) y) := by
  have hr := isSymmetricMonoidal_pointedFamilies
  have hg (D : SSet.{1}) (s : D ⟶ NDelta.{1} 1)
      (hs : IsDeltaOfSymmetric (pointedFamiliesProj ≫ CatInftyTimes.proj) s) :=
    hasGoodRelativeTensorProducts_pointedFamilies hs
  obtain ⟨-, -, -, -, kA, -⟩ := exists_moritaGamma_span_diagrams hr hg one_le_two hι
  have : SSet.Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{0}))
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve _))
  have := hr.isCoCartesianFibration.1
  have : SSet.Quasicategory pointedFamilies :=
    SSet.quasicategory_of_innerFibration (pointedFamiliesProj ≫ CatInftyTimes.proj)
  have hw : IsCoCartesianFibration (smallObjectsProj T) := isCoCartesianFibration_catElementsProj _
  have hw' : IsCoCartesianFibration smallPointsProj := isCoCartesianFibration_catElementsProj _
  have h₁ := hasRigidCarriers_face hw' (kA _ _) endFace (SimplexCategory.isTerminalZero.hom_ext _ _)
    (h endFace).2
  have h₂ := hasRigidCarriers_face hw (kA _ _) (eqToHom cellIndex_eq_bindingShape.symm ≫ endObject)
    (SimplexCategory.isTerminalZero.hom_ext _ _) (h _).1
  rw [CategoryTheory.Functor.map_comp, NDelta.overMap_comp, Category.assoc] at h₂
  exact hasRightAdjointArrow_smallCell hT P F hι hJ hJa hΦ hy h₁
    (HasRigidCarriers.of_eqToHom cellIndex_eq_bindingShape h₂)

end Supplements

end
