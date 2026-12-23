/-
Conjugation by an equivalence of bimodule categories and the central endofunctors.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ConjEnd
import Canon.TensorCat.BimoduleEndCentre

/-!
# Conjugation and the central endofunctors

An equivalence `e : M ≌ N` of bimodule categories induces a braided functor between the centres of
the categories of bimodule endofunctors; it carries `z ⊙ₗ -` on `M` to `z ⊙ₗ -` on `N` and
`- ⊙ᵣ w` to `- ⊙ᵣ w`, naturally and monoidally in `z` and in `w`.

* `TensorCat.FinBimodCat.centreConj e`: the functor between the centres.
* `TensorCat.FinBimodCat.comm_conjEnd`: when the comparison of a central endofunctor of `M` with
  one of `N` commutes with the half-braidings.
* `TensorCat.FinBimodCat.leftCentreConjIso`, `TensorCat.FinBimodCat.rightCentreConjIso`: the two
  monoidal isomorphisms.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory Bicategory
open MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}
  (e : M ≌ N)

section LeftLinear

variable {E : Type*} [Category* E] [MonoidalCategory E] {P Q : Type*} [Category* P] [Category* Q]
  [MonoidalCategory.MonoidalLeftAction E P] [MonoidalCategory.MonoidalLeftAction E Q]
  (F : P ⥤ Q) [F.OplaxLeftLinear E]

/-- An oplax linear functor at a product, after a morphism exchanging the two factors. -/
theorem map_exchange_lineator (A B : E)
    (β : MonoidalCategoryStruct.tensorObj B A ⟶ MonoidalCategoryStruct.tensorObj A B) {x y : P}
    (u : y ⟶ A ⊙ₗ x) {n : Q} (c : F.obj x ⟶ n) :
    (F.map (B ⊴ₗ u) ≫ F.map ((αₗ B A x).inv ≫ β ⊵ₗ x)) ≫
        δₗ F (MonoidalCategoryStruct.tensorObj A B) x ≫
          (MonoidalCategoryStruct.tensorObj A B) ⊴ₗ c =
      δₗ F B y ≫ B ⊴ₗ (F.map u ≫ δₗ F A x ≫ A ⊴ₗ c) ≫ (αₗ B A n).inv ≫ β ⊵ₗ n := by
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [δₗ_naturality_left_assoc, ← δₗ_associativity_inv_assoc,
    ← MonoidalCategory.MonoidalLeftAction.action_exchange, δₗ_naturality_right_assoc]
  simp [MonoidalCategory.MonoidalLeftAction.tensor_actionHomRight]

/-- An oplax linear functor at a morphism under the action. -/
theorem map_action_lineator (B : E) {y z : P} (v : y ⟶ z) {n : Q} (d : F.obj z ⟶ n) :
    F.map (B ⊴ₗ v) ≫ δₗ F B z ≫ B ⊴ₗ d = δₗ F B y ≫ B ⊴ₗ (F.map v ≫ d) := by
  rw [δₗ_naturality_right_assoc, MonoidalCategory.MonoidalLeftAction.actionHomRight_comp]

end LeftLinear

section RightLinear

variable {E : Type*} [Category* E] [MonoidalCategory E] {P Q : Type*} [Category* P] [Category* Q]
  [MonoidalCategory.MonoidalRightAction E P] [MonoidalCategory.MonoidalRightAction E Q]
  (F : P ⥤ Q) [F.OplaxRightLinear E]

/-- An oplax right linear functor at a product. -/
theorem map_assoc_right_lineator (A B : E) {x y : P} (u : y ⟶ x ⊙ᵣ A) {n : Q}
    (c : F.obj x ⟶ n) :
    (F.map (u ⊵ᵣ B) ≫ F.map (αᵣ x A B).inv) ≫
        δᵣ F x (MonoidalCategoryStruct.tensorObj A B) ≫
          c ⊵ᵣ (MonoidalCategoryStruct.tensorObj A B) =
      δᵣ F y B ≫ (F.map u ≫ δᵣ F x A ≫ c ⊵ᵣ A) ⊵ᵣ B ≫ (αᵣ n A B).inv := by
  rw [Category.assoc, ← δᵣ_associativity_inv_assoc, δᵣ_naturality_left_assoc]
  simp [MonoidalCategory.MonoidalRightAction.actionHomLeft_tensor]

/-- An oplax right linear functor at a morphism under the action. -/
theorem map_action_right_lineator (B : E) {y z : P} (v : y ⟶ z) {n : Q} (d : F.obj z ⟶ n) :
    F.map (v ⊵ᵣ B) ≫ δᵣ F z B ≫ d ⊵ᵣ B = δᵣ F y B ≫ (F.map v ≫ d) ⊵ᵣ B := by
  rw [δᵣ_naturality_left_assoc, MonoidalCategory.MonoidalRightAction.comp_actionHomLeft]

end RightLinear

/-- Conjugation as an equivalence of categories. -/
abbrev conjEquiv : EndMonoidal M ≌ EndMonoidal N :=
  (conjEnd e).asEquivalence

/-- Conjugation by an equivalence is a monoidal functor. -/
instance conjEquivMonoidal : (conjEquiv e).functor.Monoidal :=
  conjEndMonoidal e

/-- The functor between the centres induced by conjugation. -/
def centreConj : DrinfeldCenter M.oppositeEndCat ⥤ DrinfeldCenter N.oppositeEndCat :=
  @CenterTransport.centerFunctor (EndMonoidal M) _ _ (EndMonoidal N) _ _ (conjEquiv e)
    (conjEquivMonoidal e)

/-- The functor between the centres is braided. -/
instance centreConjBraided : (centreConj e).Braided :=
  @CenterTransport.centerFunctorBraided (EndMonoidal M) _ _ (EndMonoidal N) _ _ (conjEquiv e)
    (conjEquivMonoidal e)

/-- The image of a unit component under the inverse is the inverse counit. -/
theorem inv_map_counit (n : N.carrier) :
    e.inv.toFunctor.map (e.counit.hom.1.app n) = e.unit.inv.1.app (e.inv.toFunctor.obj n) := by
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
    (iso₂_inv_hom_app e.unit (e.inv.toFunctor.obj n)).symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (e.unit.inv.1.app (e.inv.toFunctor.obj n) ≫ ·) (unit_inv_map_counit e n)).trans
        (Category.comp_id _))))

/-- At an image the counit is the image of the inverse unit. -/
theorem counit_app_hom (m : M.carrier) :
    e.counit.hom.1.app (e.hom.toFunctor.obj m) = e.hom.toFunctor.map (e.unit.inv.1.app m) := by
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
    ((e.hom.toFunctor.map_comp _ _).symm.trans ((congrArg e.hom.toFunctor.map
      (iso₂_inv_hom_app e.unit m)).trans (e.hom.toFunctor.map_id _))).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (e.hom.toFunctor.map (e.unit.inv.1.app m) ≫ ·)
          (hom_map_unit_counit e m)).trans (Category.comp_id _))))

/-- Let a central endofunctor `P` of `M` and one, `Q`, of `N` commute with the equivalence `t`
and with its inverse `t'`, compatibly with the unit, and let the half-braiding of `Q` at a
conjugate of `G` be made of `t'`, the half-braiding of `P` at `G` and `t`. Then the comparison
of the conjugate of `P` with `Q` made of `t` commutes with the half-braidings. -/
theorem comm_conjEnd (P : Center (EndMonoidal M)) (Q : Center (EndMonoidal N))
    (t : P.1 ≫ e.hom ⟶ e.hom ≫ Q.1) (t' : Q.1 ≫ e.inv ⟶ e.inv ≫ P.1)
    (g : e.inv ≫ P.1 ≫ e.hom ⟶ Q.1)
    (hg : ∀ n, g.1.app n = t.1.app (e.inv.toFunctor.obj n) ≫
      Q.1.toFunctor.map (e.counit.hom.1.app n))
    (ht : ∀ m, e.inv.toFunctor.map (t.1.app m) ≫ t'.1.app (e.hom.toFunctor.obj m) ≫
      P.1.toFunctor.map (e.unit.inv.1.app m) = e.unit.inv.1.app (P.1.toFunctor.obj m))
    (hβ : ∀ (G : M ⟶ M) n, (Q.2.β (e.inv ≫ G ≫ e.hom)).hom.1.app n =
      (G ≫ e.hom).toFunctor.map (t'.1.app n) ≫
        e.hom.toFunctor.map ((P.2.β G).hom.1.app (e.inv.toFunctor.obj n)) ≫
          t.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)))
    (U : EndMonoidal N) :
    MonoidalCategoryStruct.whiskerRight g U ≫ (Q.2.β U).hom =
      (CenterTransport.pushIso (conjEquiv e) P.2 U).hom ≫
        MonoidalCategoryStruct.whiskerLeft U g := by
  refine CenterTransport.comm_of_functor_obj (conjEquiv e)
    (CenterTransport.pushHalfBraiding (conjEquiv e) P.2) Q.2 g (fun G => ?_) U
  rw [CenterTransport.pushHalfBraiding_β, CenterTransport.pushIso_functor_obj]
  refine BimoduleFunctor.hom_ext ?_
  ext n
  change (G ≫ e.hom).toFunctor.map (e.inv.toFunctor.map (g.1.app n)) ≫
      (Q.2.β (e.inv ≫ G ≫ e.hom)).hom.1.app n =
    ((conjEndTensorIso e P.1 G).hom.1.app n ≫
      e.hom.toFunctor.map ((P.2.β G).hom.1.app (e.inv.toFunctor.obj n)) ≫
        (conjEndTensorIso e G P.1).inv.1.app n) ≫
      g.1.app (e.hom.toFunctor.obj (G.toFunctor.obj (e.inv.toFunctor.obj n)))
  have hinv : (conjEndTensorIso e G P.1).inv.1.app n = e.hom.toFunctor.map
      (P.1.toFunctor.map (e.unit.hom.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)))) := by
    simp [conjEndTensorIso, comp₁_obj, id₁_obj]
  rw [hβ, hg, hg, hinv, conjEndTensorIso_hom_app]
  -- the bracket on the left is the inverse unit
  have h1 : e.inv.toFunctor.map (t.1.app (e.inv.toFunctor.obj n) ≫
      Q.1.toFunctor.map (e.counit.hom.1.app n)) ≫ t'.1.app n =
        e.unit.inv.1.app (P.1.toFunctor.obj (e.inv.toFunctor.obj n)) := by
    rw [← ht (e.inv.toFunctor.obj n), ← inv_map_counit]
    erw [CategoryTheory.Functor.map_comp, Category.assoc]
    exact congrArg (e.inv.toFunctor.map _ ≫ ·) (t'.1.naturality (e.counit.hom.1.app n))
  -- the tail on the right is the comparison at the middle
  have h2 : e.hom.toFunctor.map
      (P.1.toFunctor.map (e.unit.hom.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)))) ≫
      t.1.app (e.inv.toFunctor.obj (e.hom.toFunctor.obj
        (G.toFunctor.obj (e.inv.toFunctor.obj n)))) ≫
        Q.1.toFunctor.map (e.counit.hom.1.app
          (e.hom.toFunctor.obj (G.toFunctor.obj (e.inv.toFunctor.obj n)))) =
      t.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n)) := by
    refine ((t.1.naturality_assoc
      (e.unit.hom.1.app (G.toFunctor.obj (e.inv.toFunctor.obj n))) _).trans ?_)
    refine (congrArg (t.1.app _ ≫ ·) ((Q.1.toFunctor.map_comp _ _).symm.trans
      (congrArg Q.1.toFunctor.map (hom_map_unit_counit e _)))).trans ?_
    erw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine Eq.trans ?_ (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Category.assoc _ _ _)).trans (congrArg (fun f => _ ≫ _ ≫ f) h2))).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((G ≫ e.hom).toFunctor.map_comp _ _).symm.trans (congrArg (G ≫ e.hom).toFunctor.map h1)

/-- The conjugate of `z ⊙ₗ -` is `z ⊙ₗ -`. -/
def conjActIso (z : Center C.carrier) :
    e.inv ≫ M.actCenterObj z ≫ e.hom ≅ N.actCenterObj z :=
  whiskerLeftIso e.inv (M.actCenterBraidIso z e.hom) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e.counit (N.actCenterObj z) ≪≫ λ_ _

/-- The components of `conjActIso`. -/
theorem conjActIso_hom_app (z : Center C.carrier) (n : N.carrier) :
    (conjActIso e z).hom.1.app n =
      δₗ e.hom.toFunctor z.1 (e.inv.toFunctor.obj n) ≫ z.1 ⊴ₗ e.counit.hom.1.app n := by
  simp [conjActIso, comp₁_obj, id₁_obj]
  rfl

/-- The comparison of `z ⊙ₗ -` commutes with the half-braidings. -/
theorem conjActIso_comm (z : Center C.carrier) (U : EndMonoidal N) :
    MonoidalCategoryStruct.whiskerRight (conjActIso e z).hom U ≫
        ((N.actCenterCentralObj z).2.β U).hom =
      (CenterTransport.pushIso (conjEquiv e) (M.actCenterCentralObj z).2 U).hom ≫
        MonoidalCategoryStruct.whiskerLeft U (conjActIso e z).hom :=
  comm_conjEnd e (M.actCenterCentralObj z) (N.actCenterCentralObj z)
    (M.actCenterBraidIso z e.hom).hom (N.actCenterBraidIso z e.inv).hom (conjActIso e z).hom
    (fun n => conjActIso_hom_app e z n)
    (fun m => by
      have h := e.unit.inv.2.1 z.1 m
      change (e.inv.toFunctor.map (δₗ e.hom.toFunctor z.1 m) ≫
        δₗ e.inv.toFunctor z.1 (e.hom.toFunctor.obj m)) ≫ z.1 ⊴ₗ e.unit.inv.1.app m = _ at h
      exact ((Category.assoc _ _ _).symm.trans h).trans (Category.comp_id _))
    (fun G n => by
      change ((G ≫ e.hom).toFunctor.map (δₗ e.inv.toFunctor z.1 n)) ≫
        (e.hom.toFunctor.map (δₗ G.toFunctor z.1 (e.inv.toFunctor.obj n)) ≫
          δₗ e.hom.toFunctor z.1 (G.toFunctor.obj (e.inv.toFunctor.obj n))) = _
      rfl) U

/-- The conjugate of `z ⊙ₗ -` is `z ⊙ₗ -` in the centre. -/
def centreConjLeftIso (z : Center C.carrier) :
    (centreConj e).obj (M.leftCentre.obj z) ≅ N.leftCentre.obj z :=
  letI f : (centreConj e).obj (M.leftCentre.obj z) ⟶ N.leftCentre.obj z :=
    ⟨(conjActIso e z).hom, conjActIso_comm e z⟩
  haveI : IsIso f.f := inferInstanceAs (IsIso (conjActIso e z).hom)
  Center.isoMk f

/-- The conjugate of `- ⊙ᵣ w` is `- ⊙ᵣ w`. -/
def conjActRightIso (w : Center D.carrier) :
    e.inv ≫ M.actCenterRightObj w ≫ e.hom ≅ N.actCenterRightObj w :=
  whiskerLeftIso e.inv (M.actCenterRightBraidIso w e.hom) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso e.counit (N.actCenterRightObj w) ≪≫ λ_ _

/-- The components of `conjActRightIso`. -/
theorem conjActRightIso_hom_app (w : Center D.carrier) (n : N.carrier) :
    (conjActRightIso e w).hom.1.app n =
      δᵣ e.hom.toFunctor (e.inv.toFunctor.obj n) w.1 ≫ e.counit.hom.1.app n ⊵ᵣ w.1 := by
  simp [conjActRightIso, comp₁_obj, id₁_obj]
  rfl

/-- The comparison of `- ⊙ᵣ w` commutes with the half-braidings. -/
theorem conjActRightIso_comm (w : Center D.carrier) (U : EndMonoidal N) :
    MonoidalCategoryStruct.whiskerRight (conjActRightIso e w).hom U ≫
        ((N.actCenterRightCentralObj w).2.β U).hom =
      (CenterTransport.pushIso (conjEquiv e) (M.actCenterRightCentralObj w).2 U).hom ≫
        MonoidalCategoryStruct.whiskerLeft U (conjActRightIso e w).hom :=
  comm_conjEnd e (M.actCenterRightCentralObj w) (N.actCenterRightCentralObj w)
    (M.actCenterRightBraidIso w e.hom).hom (N.actCenterRightBraidIso w e.inv).hom
    (conjActRightIso e w).hom (fun n => conjActRightIso_hom_app e w n)
    (fun m => by
      have h := e.unit.inv.2.2 m w.1
      change (e.inv.toFunctor.map (δᵣ e.hom.toFunctor m w.1) ≫
        δᵣ e.inv.toFunctor (e.hom.toFunctor.obj m) w.1) ≫ e.unit.inv.1.app m ⊵ᵣ w.1 = _ at h
      exact ((Category.assoc _ _ _).symm.trans h).trans (Category.comp_id _))
    (fun G n => by
      change ((G ≫ e.hom).toFunctor.map (δᵣ e.inv.toFunctor n w.1)) ≫
        (e.hom.toFunctor.map (δᵣ G.toFunctor (e.inv.toFunctor.obj n) w.1) ≫
          δᵣ e.hom.toFunctor (G.toFunctor.obj (e.inv.toFunctor.obj n)) w.1) = _
      rfl) U

/-- The conjugate of `- ⊙ᵣ w` is `- ⊙ᵣ w` in the centre. -/
def centreConjRightIso (w : Center D.carrier) :
    (centreConj e).obj (M.rightCentre.obj w) ≅ N.rightCentre.obj w :=
  letI f : (centreConj e).obj (M.rightCentre.obj w) ⟶ N.rightCentre.obj w :=
    ⟨(conjActRightIso e w).hom, conjActRightIso_comm e w⟩
  haveI : IsIso f.f := inferInstanceAs (IsIso (conjActRightIso e w).hom)
  Center.isoMk f

/-- Conjugation carries the functor `z ↦ z ⊙ₗ -` to the centre to that of `N`. -/
def leftCentreConjIso : M.leftCentreFunctor ⋙ centreConj e ≅ N.leftCentreFunctor :=
  NatIso.ofComponents (centreConjLeftIso e) fun {z z' : Center C.carrier} f => Center.ext _ _
    (BimoduleFunctor.hom_ext (by
      ext n
      change e.hom.toFunctor.map (f.f ⊵ₗ e.inv.toFunctor.obj n) ≫
          (conjActIso e z').hom.1.app n =
        (conjActIso e z).hom.1.app n ≫ f.f ⊵ₗ n
      rw [conjActIso_hom_app, conjActIso_hom_app]
      erw [δₗ_naturality_left_assoc, Category.assoc,
        MonoidalCategory.MonoidalLeftAction.action_exchange]
      rfl))

/-- The isomorphism `leftCentreConjIso` is monoidal. -/
theorem isMonoidal_leftCentreConjIso : NatTrans.IsMonoidal (leftCentreConjIso e).hom where
  unit := Center.ext _ _ (BimoduleFunctor.hom_ext (by
    ext n
    change ((conjEndUnitIso e).hom.1.app n ≫
        e.hom.toFunctor.map (λₗ (e.inv.toFunctor.obj n)).inv) ≫
        (conjActIso e (MonoidalCategoryStruct.tensorUnit (Center C.carrier))).hom.1.app n =
      (λₗ n).inv
    rw [conjEndUnitIso_hom_app, conjActIso_hom_app]
    erw [Category.assoc, ← reassoc_of% δₗ_unitality_inv (C := C.carrier) e.hom.toFunctor]
    refine (congrArg (e.counit.inv.1.app n ≫ ·)
      (MonoidalCategory.MonoidalLeftAction.actionUnitIso_inv_naturality
        (e.counit.hom.1.app n))).trans ?_
    exact iso₂_inv_hom_app_assoc e.counit n _))
  tensor (a b : Center C.carrier) := Center.ext _ _ (BimoduleFunctor.hom_ext (by
    ext n
    change ((conjEndTensorIso e (M.actCenterObj a) (M.actCenterObj b)).hom.1.app n ≫
        e.hom.toFunctor.map ((αₗ b.1 a.1 (e.inv.toFunctor.obj n)).inv ≫
          (b.2.β a.1).hom ⊵ₗ e.inv.toFunctor.obj n)) ≫
        (conjActIso e (MonoidalCategoryStruct.tensorObj a b)).hom.1.app n =
      ((e.inv ≫ M.actCenterObj b ≫ e.hom).toFunctor.map ((conjActIso e a).hom.1.app n) ≫
        (conjActIso e b).hom.1.app ((N.actCenterObj a).toFunctor.obj n)) ≫
        (αₗ b.1 a.1 n).inv ≫ (b.2.β a.1).hom ⊵ₗ n
    rw [conjEndTensorIso_hom_app, conjActIso_hom_app, conjActIso_hom_app, conjActIso_hom_app]
    refine (map_exchange_lineator e.hom.toFunctor a.1 b.1 (b.2.β a.1).hom
      (e.unit.inv.1.app (a.1 ⊙ₗ e.inv.toFunctor.obj n)) (e.counit.hom.1.app n)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ (αₗ b.1 a.1 n).inv ≫ (b.2.β a.1).hom ⊵ₗ n)
      (map_action_lineator e.hom.toFunctor b.1 _ _).symm)
    refine (congrArg (fun g => _ ≫ b.1 ⊴ₗ g ≫ _) ?_).trans (Category.assoc _ _ _).symm
    exact (congrArg (· ≫ _) (counit_app_hom e _).symm).trans (e.counit.hom.1.naturality _).symm))

/-- Conjugation carries the functor `w ↦ - ⊙ᵣ w` to the centre to that of `N`. -/
def rightCentreConjIso : M.rightCentreFunctor ⋙ centreConj e ≅ N.rightCentreFunctor :=
  NatIso.ofComponents (centreConjRightIso e) fun {w w' : Center D.carrier} f => Center.ext _ _
    (BimoduleFunctor.hom_ext (by
      ext n
      change e.hom.toFunctor.map (e.inv.toFunctor.obj n ⊴ᵣ f.f) ≫
          (conjActRightIso e w').hom.1.app n =
        (conjActRightIso e w).hom.1.app n ≫ n ⊴ᵣ f.f
      rw [conjActRightIso_hom_app, conjActRightIso_hom_app]
      erw [δᵣ_naturality_right_assoc, Category.assoc,
        ← MonoidalCategory.MonoidalRightAction.action_exchange]
      rfl))

/-- The isomorphism `rightCentreConjIso` is monoidal. -/
theorem isMonoidal_rightCentreConjIso : NatTrans.IsMonoidal (rightCentreConjIso e).hom where
  unit := Center.ext _ _ (BimoduleFunctor.hom_ext (by
    ext n
    change ((conjEndUnitIso e).hom.1.app n ≫
        e.hom.toFunctor.map (ρᵣ (e.inv.toFunctor.obj n)).inv) ≫
        (conjActRightIso e (MonoidalCategoryStruct.tensorUnit (Center D.carrier))).hom.1.app n =
      (ρᵣ n).inv
    rw [conjEndUnitIso_hom_app, conjActRightIso_hom_app]
    erw [Category.assoc, ← reassoc_of% δᵣ_unitality_inv (C := D.carrier) e.hom.toFunctor]
    refine (congrArg (e.counit.inv.1.app n ≫ ·)
      (MonoidalCategory.MonoidalRightAction.actionUnitIso_inv_naturality
        (e.counit.hom.1.app n))).trans ?_
    exact iso₂_inv_hom_app_assoc e.counit n _))
  tensor (a b : Center D.carrier) := Center.ext _ _ (BimoduleFunctor.hom_ext (by
    ext n
    change ((conjEndTensorIso e (M.actCenterRightObj a) (M.actCenterRightObj b)).hom.1.app n ≫
        e.hom.toFunctor.map (αᵣ (e.inv.toFunctor.obj n) a.1 b.1).inv) ≫
        (conjActRightIso e (MonoidalCategoryStruct.tensorObj a b)).hom.1.app n =
      ((e.inv ≫ M.actCenterRightObj b ≫ e.hom).toFunctor.map
          ((conjActRightIso e a).hom.1.app n) ≫
        (conjActRightIso e b).hom.1.app ((N.actCenterRightObj a).toFunctor.obj n)) ≫
        (αᵣ n a.1 b.1).inv
    rw [conjEndTensorIso_hom_app, conjActRightIso_hom_app, conjActRightIso_hom_app,
      conjActRightIso_hom_app]
    refine (map_assoc_right_lineator e.hom.toFunctor a.1 b.1
      (e.unit.inv.1.app (e.inv.toFunctor.obj n ⊙ᵣ a.1)) (e.counit.hom.1.app n)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ (αᵣ n a.1 b.1).inv)
      (map_action_right_lineator e.hom.toFunctor b.1 _ _).symm)
    refine (congrArg (fun g => _ ≫ g ⊵ᵣ b.1 ≫ _) ?_).trans (Category.assoc _ _ _).symm
    exact (congrArg (· ≫ _) (counit_app_hom e _).symm).trans (e.counit.hom.1.naturality _).symm))

end TensorCat.FinBimodCat
