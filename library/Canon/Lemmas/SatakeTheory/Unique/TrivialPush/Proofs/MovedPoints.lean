import Canon.Lemmas.LanglandsTheory.Sections.PositionValues
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush

/-!
# Sheaves at moved points

Points over an operation, moved to the operations under it, give maps of the prestacks of points.
The sheaves over a tuple, read at the moved dg points, are the pullbacks of their values at a
position along these maps.

## Main definitions

* `SatakeTheory.movedMap`: the map that moves the points over an operation.
* `SatakeTheory.dgFamily`: the moved dg points.

## Main results

* `SatakeTheory.dgFamily_pointsAt`: the dg points at an operation are those of the prestack under the
  map.
* `SatakeTheory.readingFunctor_dgFamily`: sheaves over a tuple read at moved points.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair DerivedGeometry LanglandsSpectral
open LanglandsTheory.Sections
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A family whose restriction along an isomorphism is known. -/
theorem whiskerLeft_of_comp {X S T T' C K L : SSet.{u}} {q : X ⟶ S} {g : K ⊗ T ⟶ S} {t : T _⦋0⦌}
    {g' : C ⊗ T' ⟶ S} {t' : T' _⦋0⦌} (e : K ≅ C) {F : L ⟶ (sectionsAt q g t : SSet.{u})}
    {G : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u})}
    (hG : C ◁ G ≫ sectionFamily q g' t' = e.inv ▷ _ ≫ sectionFamily q g t) {m : C ⊗ L ⟶ X}
    (h : C ◁ (F ≫ G) ≫ sectionFamily q g' t' = m) :
    K ◁ F ≫ sectionFamily q g t = e.hom ▷ _ ≫ m := by
  rw [← h, MonoidalCategory.whiskerLeft_comp, Category.assoc, hG, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- The points under dg points of prestacks under a map. -/
theorem dgPointsMap_fst {k : Type u} [CommRing k] {X Y : Prestack k} (f : X ⟶ Y) :
    Prestack.dgPointsMap f ≫ (Prestack.dgPoints Y).ι ≫ fst _ _ =
      ((Prestack.dgPoints X).ι ≫ fst _ _) ≫ Prestack.Hom.points f := by
  rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc,
    whiskerRight_fst]

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a)) {ρ ρ' : Operation π}
  (U : UnderPoints ω a ρ) (u : ρ ⟶ ρ')

/-- The map that moves the points over an operation along a map of operations. -/
def movedMap : operationPrestack ω a hW ρ ⟶ operationPrestack ω a hW ρ' :=
  ObjectProperty.homMk (Over.homMk (U.moveTo u) (U.moveTo_base u))

/-- It is a map over the map of operations. -/
theorem isOperationMap_movedMap : IsOperationMap hW u (movedMap hW U u) := by
  let e : Under.mk (𝟙 ρ) ⟶ Under.mk u := Under.homMk u
  have h : ∀ i : Fin 2, lift (𝟙 (operationPoints ω ρ)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      operationPoints ω ρ ◁ SSet.yonedaEquiv.symm (nerve.edgeMk e).edge =
        lift (𝟙 _) (SSet.const ((SSet.yonedaEquiv.symm (nerve.edgeMk e).edge).app _
          (stdSimplex.obj₀Equiv.symm i))) := fun i => by
    rw [lift_whiskerLeft, SSet.const_comp]
  refine ⟨_ ◁ SSet.yonedaEquiv.symm (nerve.edgeMk e).edge ≫ U.path, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, U.path_toOperation, whiskerLeft_snd_assoc]
    refine congrArg (snd _ _ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm ?_))
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id u).symm.trans (Category.id_comp (u ≫ 𝟙 ρ')).symm)
  · rw [Category.assoc, U.path_base, whiskerLeft_fst_assoc]
  · refine Eq.trans ?_ U.start
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.path) ?_)
    refine (h 0).trans (congrArg (fun v => lift (𝟙 _) (SSet.const v)) ?_)
    rw [yonedaEquiv_symm_app_zero, (nerve.edgeMk e).src_eq]
  · refine Eq.trans ?_ (U.moveTo_snd u).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.path) ?_)
    refine (h 1).trans (congrArg (fun v => lift (𝟙 _) (SSet.const v)) ?_)
    rw [yonedaEquiv_symm_app_one, (nerve.edgeMk e).tgt_eq]

variable (ρ) in
/-- The point under a dg point over an operation. -/
@[reducible] def dgPointsForget :
    (Prestack.dgPoints (operationPrestack ω a hW ρ) : SSet.{u + 1}) ⟶ operationPoints ω ρ :=
  (Prestack.dgPoints (operationPrestack ω a hW ρ)).ι ≫ fst _ _

/-- The moved dg points. -/
def dgFamily : UnderFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (Prestack.dgPoints.algebra (operationPrestack ω a hW ρ)) ρ where
  path := pullback.lift (dgPointsForget hW ρ ▷ _ ≫ U.path)
    (fst _ _ ≫ Prestack.dgPoints.algebra _) (by
      rw [Category.assoc, U.path_base, whiskerRight_fst_assoc, Category.assoc]
      exact congrArg (fst _ _ ≫ ·)
        (Prestack.isPullback_dgPoints (operationPrestack ω a hW ρ)).w)
  path_toOperation := by
    rw [pullback.lift_fst_assoc, Category.assoc, U.path_toOperation, whiskerRight_snd_assoc]
  path_base := pullback.lift_snd _ _ _

/-- The dg points at an operation are those of the prestack under the map. -/
theorem dgFamily_pointsAt : (dgFamily hW U).pointsAt u =
    Prestack.dgPointsMap (movedMap hW U u) ≫ (operationDGPointsIso hW ρ').hom ≫
      pullback.snd _ _ := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc]
    rw [← operationDGPointsForget_snd, operationDGPointsIso_hom_forget_assoc]
    have h : Prestack.dgPointsMap (movedMap hW U u) ≫ dgPointsForget hW ρ' =
        dgPointsForget hW ρ ≫ U.moveTo u := dgPointsMap_fst (movedMap hW U u)
    refine (congrArg (lift _ _ ≫ ·) (pullback.lift_fst _ _ _)).trans (Eq.trans ?_
      ((congrArg (· ≫ pullback.snd _ _) h).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (U.moveTo_snd u)))).symm)
    rw [UnderPoints.moveEnd, ← Category.assoc, ← Category.assoc, lift_whiskerRight, comp_lift,
      Category.id_comp, Category.comp_id]
    exact congrArg (fun c => lift (dgPointsForget hW ρ) c ≫ U.path) (SSet.comp_const _ _).symm
  · refine ((dgFamily hW U).pointsAt_base u).trans ?_
    simp only [Category.assoc]
    refine Eq.trans (Prestack.dgPointsMap_algebra (movedMap hW U u)).symm ?_
    exact congrArg (_ ≫ ·) (operationDGPointsIso_hom_base hW ρ').symm

/-- All dg points over the operation occur. -/
theorem exists_dgFamily_pointsAt_eq
    (v : (operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ) _⦋0⦌) :
    ∃ x, ((dgFamily hW U).pointsAt (𝟙 ρ)).app _ x =
      (pullback.snd _ (pullback.fst a (toAnimated k) ≫ ω)).app _ v := by
  have h : movedMap hW U (𝟙 ρ) = 𝟙 _ := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    exact (U.moveTo_snd _).trans (U.moveEnd_id.trans (Category.id_comp _).symm)
  refine ⟨(operationDGPointsIso hW ρ).inv.app _ v, ?_⟩
  rw [dgFamily_pointsAt, h, Prestack.dgPointsMap_id, Category.id_comp]
  exact congrArg ((pullback.snd _ (pullback.fst a (toAnimated k) ≫ ω)).app _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (operationDGPointsIso hW ρ).inv_hom_id _) v)

variable [CharZero k] {σ₀ : ComposableArrows O 0} {r : Fin (π.obj (σ₀.obj 0)).card}

/-- The sheaf at a position, as a family of modules. -/
theorem positionSheaf_qcohFamily :
    (Prestack.dgPoints (positionPrestack hW σ₀ r) : SSet.{u + 1}) ◁ positionSheaf hW σ₀ r ≫
        Prestack.qcohFamily _ =
      ((operationDGPointsIso hW (positionOperation σ₀ r)).hom ≫ toParts _ σ₀ r) ▷ _ ≫
        vertexFamily _ _ (moduleFamilyProj k) σ₀ := by
  rw [comp_whiskerRight, Category.assoc]
  exact whiskerLeft_of_comp (operationDGPointsIso hW (positionOperation σ₀ r))
    (positionSections_family (moduleFamilyProj k) (toPositionPrestack hW r)
      (toPositionPrestack_base hW r))
    ((congrArg (fun F => _ ◁ F ≫ sectionFamily (moduleFamilyProj k) _ _)
      (positionSheaf_ofPositionSheaf hW r)).trans (valueAt_family r))

/-- **The reading of a sheaf at moved points** is the pullback of its value at a position. -/
theorem positionReading_dgFamily (v : ρ ⟶ positionOperation σ₀ r) :
    positionReading (p := moduleFamilyProj k) ((dgFamily hW U).pointsAt v)
        ((dgFamily hW U).pointsAt_toOperation v) ((dgFamily hW U).pointsAt_base v) =
      positionSheaf hW σ₀ r ≫ Prestack.underlyingPullback (movedMap hW U v) := by
  refine sectionsAt_hom_ext ((positionReading_family _ _ _).trans (Eq.trans ?_
    (whiskerLeft_comp_sectionFamily (positionSheaf_qcohFamily hW)
      (Prestack.whiskerLeft_underlyingPullback (movedMap hW U v))).symm))
  refine congrArg (fun j => j ▷ _ ≫ vertexFamily _ _ (moduleFamilyProj k) σ₀) ?_
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans ?_
    simp only [Category.assoc]
    rw [toParts, pullback.lift_fst]
    exact ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans
      (SSet.comp_const _ _))).trans (SSet.comp_const _ _)).symm
  · refine (pullback.lift_snd _ _ _).trans ((dgFamily_pointsAt hW U v).trans ?_)
    simp only [Category.assoc]
    rw [toParts, pullback.lift_snd]

variable (σ₀ r) in
/-- The sheaf at a position, on homotopy categories. -/
@[reducible] def positionHo :
    ((truncation 2).obj (sheavesOver ω a σ₀)).HomotopyCategory ⥤
      sheafColours (positionPrestack hW σ₀ r) :=
  mapHomotopyCategory ((truncation 2).map (positionSheaf hW σ₀ r)) ⋙ toSheafColours _

/-- The objects over `{*, 1}` under those of the underlying category, with a functor. -/
theorem underlyingToColours_comp {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) :
    underlyingToColours C ⋙ colourMap hf ⋙ Functor.Fiber.fiberInclusion =
      mapHomotopyCategory ((truncation 2).map (underlying C.proj).ι) ⋙
        mapHomotopyCategory ((truncation 2).map f) :=
  rfl

/-- **Sheaves over a tuple read at moved points** are the pullbacks of their values at a
position. -/
theorem readingFunctor_dgFamily (v : ρ ⟶ positionOperation σ₀ r) :
    readingFunctor (p := moduleFamilyProj k) ((dgFamily hW U).pointsAt v)
        ((dgFamily hW U).pointsAt_toOperation v) ((dgFamily hW U).pointsAt_base v) =
      positionHo hW σ₀ r ⋙ colourPullback (movedMap hW U v) ⋙ Functor.Fiber.fiberInclusion := by
  have e : positionReading (p := moduleFamilyProj k) ((dgFamily hW U).pointsAt v)
        ((dgFamily hW U).pointsAt_toOperation v) ((dgFamily hW U).pointsAt_base v) ≫
          (fibre _ _).ι = (positionSheaf hW σ₀ r ≫ (Prestack.QCoh _).ι) ≫
            Prestack.pullback (movedMap hW U v) :=
    (congrArg (· ≫ (Prestack.QCoh _).ι) (positionReading_dgFamily hW U v)).trans
      ((Category.assoc _ _ _).trans ((congrArg (positionSheaf hW σ₀ r ≫ ·)
        (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _).symm))
  refine (congrArg (fun F => mapHomotopyCategory ((truncation 2).map F)) e).trans ?_
  refine (mapHomotopyCategory_comp _ _).trans
    ((congrArg (· ⋙ mapHomotopyCategory _) (mapHomotopyCategory_comp _ _)).trans ?_)
  exact (congrArg (mapHomotopyCategory ((truncation 2).map (positionSheaf hW σ₀ r)) ⋙ ·)
    (underlyingToColours_comp (isSymmetricMonoidalFunctor_pullback (movedMap hW U v))).symm).trans
      (Functor.assoc _ (toSheafColours _) _).symm

end SatakeTheory

end
