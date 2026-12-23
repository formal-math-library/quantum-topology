/-
The associahedron between joining cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinCancel
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinCores
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.TensorTriples
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Cells
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Transformations
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor

/-!
# The associahedron between joining cells

The joining cell is the cell of a free module 2-functor preceded by an inverse associativity, so
the equation of that functor is an associahedron between joining cells: the equation of the
monoidality of alpha induction at a component.

* `FarTopology.Fusion.freeJoin`: the cell of the free functor between inverse associativities.
* `FarTopology.Fusion.joinCell_hom_eq`: the joining cell from the cell of the free functor.
* `FarTopology.Fusion.actJoin`: a joining cell under the action of an object.
* `FarTopology.Fusion.joinShift`, `FarTopology.Fusion.joinSlide`, `FarTopology.Fusion.joinPass`,
  `FarTopology.Fusion.joinPentagon`: the squares of inverse associativities and the image of the
  pentagonator that occur in the equation.
* `FarTopology.Fusion.joinCell_associahedron`: the equation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The joining cell from a conjugate, abstractly. -/
theorem core_joinFree {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o O R U : Q} {p₀ : o ⟶ O}
    {p₄ : O ⟶ U} {A₀ : O ⟶ o} {r : o ⟶ R} {e : R ⟶ U} {e' : U ⟶ R}
    (adj : Bicategory.Adjunction e' e) {ηe : 𝟙 U ≅ e' ≫ e} {εe : e ≫ e' ≅ 𝟙 R}
    (hu : adj.unit = ηe.hom) (hc : adj.counit = εe.hom) {ε₀ : p₀ ≫ A₀ ≅ 𝟙 o}
    {wR : p₄ ≫ e' ≅ A₀ ≫ r} (K : r ≫ e ≅ p₀ ≫ p₄)
    (h : 𝟙 (p₀ ≫ p₄) ⊗≫ (p₀ ≫ p₄) ◁ ηe.hom ⊗≫ p₀ ◁ wR.hom ▷ e ⊗≫ ε₀.hom ▷ (r ≫ e) ⊗≫
        𝟙 (r ≫ e) = K.inv) :
    (α_ _ _ _).inv ≫ K.inv ▷ e' ≫ (α_ _ _ _).hom ≫ r ◁ εe.hom ≫ (ρ_ r).hom =
      𝟙 (p₀ ≫ p₄ ≫ e') ⊗≫ p₀ ◁ wR.hom ⊗≫ ε₀.hom ▷ r ⊗≫ 𝟙 r := by
  have z := congrArg (fun t => 𝟙 _ ⊗≫ t ⊗≫ 𝟙 _ : _ → (e' ⟶ e')) adj.left_triangle
  simp only [hu, hc, leftZigzag] at z
  rw [← h]
  calc
    _ = 𝟙 (p₀ ≫ p₄ ≫ e') ⊗≫ (p₀ ≫ p₄) ◁ ηe.hom ▷ e' ⊗≫ p₀ ◁ wR.hom ▷ (e ≫ e') ⊗≫
          (ε₀.hom ▷ (r ≫ e ≫ e') ≫ 𝟙 o ◁ (r ◁ εe.hom)) ⊗≫ 𝟙 r := by bicategory
    _ = 𝟙 (p₀ ≫ p₄ ≫ e') ⊗≫ (p₀ ≫ p₄) ◁ ηe.hom ▷ e' ⊗≫
          p₀ ◁ (wR.hom ▷ (e ≫ e') ≫ (A₀ ≫ r) ◁ εe.hom) ⊗≫ ε₀.hom ▷ r ⊗≫ 𝟙 r := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 (p₀ ≫ p₄ ≫ e') ⊗≫
          (p₀ ≫ p₄) ◁ (𝟙 e' ⊗≫ (ηe.hom ▷ e' ⊗≫ e' ◁ εe.hom) ⊗≫ 𝟙 e') ⊗≫
          p₀ ◁ wR.hom ⊗≫ ε₀.hom ▷ r ⊗≫ 𝟙 r := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [z]; bicategory

/-- The cell of the free module 2-functor at `y`, between inverse associativities. -/
def freeJoin (a b d : C) (y : M) :
    actInvApp A (MC.tensorObj a b) d y ≫ A.actHom (MC.assocApp a b d) (𝟙 y) ≅
      A.assocApp a b (A.actObj d y) ≫ A.actHom (𝟙 a) (actInvApp A b d y) ≫
        actInvApp A a (MC.tensorObj b d) y :=
  A.freeω y a b d

/-- **The joining cell** is the cell of a free module 2-functor after an inverse associativity
and cancelled. -/
theorem joinCell_hom_eq (a b d : C) (y : M) :
    (joinCell A a b d y).hom =
      𝟙 (actInvApp A a b (A.actObj d y) ≫ actInvApp A (MC.tensorObj a b) d y ≫
          A.actHom (MC.assocApp a b d) (𝟙 y)) ⊗≫
        actInvApp A a b (A.actObj d y) ◁ (freeJoin A a b d y).hom ⊗≫
        (actCounit A a b (A.actObj d y)).hom ▷
          (A.actHom (𝟙 a) (actInvApp A b d y) ≫ actInvApp A a (MC.tensorObj b d) y) ⊗≫
        𝟙 (A.actHom (𝟙 a) (actInvApp A b d y) ≫ actInvApp A a (MC.tensorObj b d) y) := by
  have hc := free_mapAdjunction_counit A (MC.assocAdjunction a b d) (MC.assocCounitIso a b d) rfl y
  have h := core_conjugate (A.isEquivalence_assocApp (MC.tensorObj a b) d y)
    (A.isEquivalence_assocApp a b (A.actObj d y))
    (adje := A.act.mapAdjunction ((MC.assocAdjunction a b d).prod (Adjunction.id y)))
    (adj₄ := actAdjunction A (MC.tensorObj a b) d y)
    (adj₀ := actAdjunction A a b (A.actObj d y))
    (adjR₁ := actAdjunction A a (MC.tensorObj b d) y)
    (η₀ := A.assocUnit a b (A.actObj d y))
    (adjR₀ := A.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction A b d y)))
    (ηe := A.act.mapUnitIso (Iso.prod (MC.assocUnitIso a b d) (ρ_ (𝟙 y)).symm :
      𝟙 ((MC.tensorObj (MC.tensorObj a b) d, y) : C × M) ≅
        (MC.assocApp a b d ×ₘ 𝟙 y : (MC.tensorObj (MC.tensorObj a b) d, y) ⟶
          (MC.tensorObj a (MC.tensorObj b d), y)) ≫ (MC.assocInvApp a b d ×ₘ 𝟙 y)))
    (ε₀ := actCounit A a b (A.actObj d y))
    rfl rfl rfl rfl rfl (congrArg Iso.hom (actBy_mapUnitIso_eq A a (A.assocUnit b d y))).symm
    (A.pentagonator a b d y) (A.freeωSquare y a b d) (A.freeωSquare_spec y a b d)
  refine Eq.trans ?_ ((core_joinFree
    (A.act.mapAdjunction ((MC.assocAdjunction a b d).prod (Adjunction.id y)))
    (ηe := A.act.mapUnitIso (Iso.prod (MC.assocUnitIso a b d) (ρ_ (𝟙 y)).symm :
      𝟙 ((MC.tensorObj (MC.tensorObj a b) d, y) : C × M) ≅
        (MC.assocApp a b d ×ₘ 𝟙 y : (MC.tensorObj (MC.tensorObj a b) d, y) ⟶
          (MC.tensorObj a (MC.tensorObj b d), y)) ≫ (MC.assocInvApp a b d ×ₘ 𝟙 y)))
    (εe := (A.freePseudofunctor y).mapCounitIso (MC.assocCounitIso a b d))
    (ε₀ := actCounit A a b (A.actObj d y)) (wR := freeJoin A a b d y)
    rfl hc (actConj A a b d y) ?_).trans ?_)
  rotate_left
  · refine Eq.trans ?_ h
    dsimp only [freeJoin, ModuleTwoCategory.freeω, Iso.symm_hom]
    bicategory
  · bicategory
  have hI : ((A.freePseudofunctor y).mapUnitIso (MC.assocCounitIso a b d).symm).symm =
      (A.freePseudofunctor y).mapCounitIso (MC.assocCounitIso a b d) := by
    ext
    simp only [Pseudofunctor.mapUnitIso, Pseudofunctor.mapCounitIso,
      Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Category.assoc]
    rfl
  simp only [joinCell, hI, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rfl

/-- A joining cell under the action of an object. -/
def actJoin (a b c d : C) (y : M) :
    A.actHom (𝟙 a) (actInvApp A b c (A.actObj d y)) ≫
        A.actHom (𝟙 a) (actInvApp A (MC.tensorObj b c) d y) ≫
        A.actHom (𝟙 a) (A.actHom (MC.assocApp b c d) (𝟙 y)) ≅
      A.actHom (𝟙 a) (A.actHom (𝟙 b) (actInvApp A c d y)) ≫
        A.actHom (𝟙 a) (actInvApp A b (MC.tensorObj c d) y) :=
  ((A.actBy a).mapComp₃ _ _ _).symm ≪≫ (A.actBy a).map₂Iso (joinCell A b c d y) ≪≫
    (A.actBy a).mapComp _ _

/-- The inverse associativity moved past an associator of the first three objects. -/
def joinShift (a b c d : C) (y : M) :
    actInvApp A (MC.tensorObj (MC.tensorObj a b) c) d y ≫
        A.actHom (MC.tensorHom (MC.assocApp a b c) (𝟙 d)) (𝟙 y) ≅
      A.actHom (MC.assocApp a b c) (𝟙 (A.actObj d y)) ≫
        actInvApp A (MC.tensorObj a (MC.tensorObj b c)) d y :=
  (A.assoc.inv.naturality ((MC.assocApp a b c ×ₘ 𝟙 d) ×ₘ 𝟙 y)).symm ≪≫
    whiskerRightIso (A.actHomIso (Iso.refl (MC.assocApp a b c)) (A.actIdIso d y)) _

/-- The inverse associativity moved past an associator of the last three objects. -/
def joinSlide (a b c d : C) (y : M) :
    actInvApp A a (MC.tensorObj (MC.tensorObj b c) d) y ≫
        A.actHom (MC.tensorHom (𝟙 a) (MC.assocApp b c d)) (𝟙 y) ≅
      A.actHom (𝟙 a) (A.actHom (MC.assocApp b c d) (𝟙 y)) ≫
        actInvApp A a (MC.tensorObj b (MC.tensorObj c d)) y :=
  (A.assoc.inv.naturality ((𝟙 a ×ₘ MC.assocApp b c d) ×ₘ 𝟙 y)).symm

/-- The inverse associativity moved past a 1-morphism under two objects. -/
def joinPass (a b : C) {m m' : M} (g : m ⟶ m') :
    actInvApp A a b m ≫ A.actHom (𝟙 (MC.tensorObj a b)) g ≅
      A.actHom (𝟙 a) (A.actHom (𝟙 b) g) ≫ actInvApp A a b m' :=
  (assocInvIdNat A a b g).symm

/-- The image of the pentagonator of the acting 2-category. -/
def joinPentagon (a b c d : C) (y : M) :
    A.actHom (MC.tensorHom (MC.assocApp a b c) (𝟙 d)) (𝟙 y) ≫
        A.actHom (MC.assocApp a (MC.tensorObj b c) d) (𝟙 y) ≫
        A.actHom (MC.tensorHom (𝟙 a) (MC.assocApp b c d)) (𝟙 y) ≅
      A.actHom (MC.assocApp (MC.tensorObj a b) c d) (𝟙 y) ≫
        A.actHom (MC.assocApp a b (MC.tensorObj c d)) (𝟙 y) :=
  ((A.freePseudofunctor y).mapComp₃ _ _ _).symm ≪≫
    (A.freePseudofunctor y).map₂Iso (MC.pentagonator.app a b c d) ≪≫
    (A.freePseudofunctor y).mapComp _ _

/-- A cell acted on by an object as its image. -/
theorem actBy_cell_eq (a : C) {m₀ m₁ m₂ n₁ n₂ : M} {q : m₀ ⟶ m₁} {g : m₁ ⟶ m₂} {a' : m₀ ⟶ n₁}
    {s : n₁ ⟶ n₂} {t : n₂ ⟶ m₂} (ω : q ≫ g ≅ a' ≫ s ≫ t) :
    (A.actComp (𝟙 a) (𝟙 a) q g ≪≫ A.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) ω ≪≫
        (A.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) a' (s ≫ t)).symm ≪≫
        whiskerLeftIso _ (A.actComp (𝟙 a) (𝟙 a) s t).symm).hom =
      ((A.actBy a).mapComp q g).inv ≫ (A.actBy a).map₂ ω.hom ≫
        ((A.actBy a).mapComp a' (s ≫ t)).hom ≫
        (A.actBy a).map a' ◁ ((A.actBy a).mapComp s t).hom := by
  let F := A.actBy a
  have hinv : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r), (F.mapComp f g).inv =
      (A.act.mapComp (𝟙 a ×ₘ f) (𝟙 a ×ₘ g)).inv ≫
        A.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ (f ≫ g)) (g := 𝟙 a ×ₘ (f ≫ g))
          ((ρ_ (𝟙 a)).hom ×ₘ 𝟙 (f ≫ g)) := fun f g => rfl
  have hhom : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r), (F.mapComp f g).hom =
      A.act.map₂ (f := 𝟙 a ×ₘ (f ≫ g)) (g := (𝟙 a ≫ 𝟙 a) ×ₘ (f ≫ g))
          ((ρ_ (𝟙 a)).inv ×ₘ 𝟙 (f ≫ g)) ≫
        (A.act.mapComp (𝟙 a ×ₘ f) (𝟙 a ×ₘ g)).hom := fun f g => rfl
  change _ = (F.mapComp q g).inv ≫ F.map₂ ω.hom ≫ (F.mapComp a' (s ≫ t)).hom ≫
    F.map a' ◁ (F.mapComp s t).hom
  simp only [hinv, hhom]
  change _ = (_ ≫ _) ≫ A.act.map₂ (𝟙 (𝟙 a) ×ₘ ω.hom) ≫
    (A.act.map₂ _ ≫ (A.act.mapComp _ _).hom) ≫ A.act.map (𝟙 a ×ₘ a') ◁
      (A.act.map₂ (f := 𝟙 a ×ₘ (s ≫ t)) (g := (𝟙 a ≫ 𝟙 a) ×ₘ (s ≫ t))
        ((ρ_ (𝟙 a)).inv ×ₘ 𝟙 (s ≫ t)) ≫ (A.act.mapComp (𝟙 a ×ₘ s) (𝟙 a ×ₘ t)).hom)
  simp [ActionData.actComp, ActionData.actHomIso, whiskerLeft_map₂,
    ← PrelaxFunctor.map₂_comp_assoc, -Pseudofunctor.map₂_whisker_left]

/-- The acted joining cell from the cell of the free functor. -/
theorem actJoin_hom_eq (a b c d : C) (y : M) :
    (actJoin A a b c d y).hom =
      𝟙 _ ⊗≫ A.actHom (𝟙 a) (actInvApp A b c (A.actObj d y)) ◁
        (A.actComp (𝟙 a) (𝟙 a) (actInvApp A (MC.tensorObj b c) d y)
              (A.actHom (MC.assocApp b c d) (𝟙 y)) ≪≫
            A.actHomIso (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)).symm) (freeJoin A b c d y) ≪≫
            (A.actComp (𝟙 a) (𝟙 a ≫ 𝟙 a) (A.assocApp b c (A.actObj d y))
              (A.actHom (𝟙 b) (actInvApp A c d y) ≫
                actInvApp A b (MC.tensorObj c d) y)).symm ≪≫
            whiskerLeftIso _ (A.actComp (𝟙 a) (𝟙 a) (A.actHom (𝟙 b) (actInvApp A c d y))
              (actInvApp A b (MC.tensorObj c d) y)).symm).hom ⊗≫
        (actActCounit A a b c (A.actObj d y)).hom ▷
          (A.actHom (𝟙 a) (A.actHom (𝟙 b) (actInvApp A c d y)) ≫
            A.actHom (𝟙 a) (actInvApp A b (MC.tensorObj c d) y)) ⊗≫
        𝟙 (A.actHom (𝟙 a) (A.actHom (𝟙 b) (actInvApp A c d y)) ≫
            A.actHom (𝟙 a) (actInvApp A b (MC.tensorObj c d) y)) := by
  rw [actBy_cell_eq]
  refine Eq.trans ?_ (core_joinMap (A.actBy a) (freeJoin A b c d y).hom
    (actCounit A b c (A.actObj d y)))
  rw [← joinCell_hom_eq]
  rfl

/-- The square of an inverse associativity against that of the associativity. -/
theorem assocInvIdNat_counit (a b : C) {m m' : M} (g : m ⟶ m') :
    𝟙 (actInvApp A a b m ≫ A.actHom (𝟙 (MC.tensorObj a b)) g ≫ A.assocApp a b m') ⊗≫
        actInvApp A a b m ◁ (A.assocIdNat a b g).hom ⊗≫
        (actCounit A a b m).hom ▷ A.actHom (𝟙 a) (A.actHom (𝟙 b) g) ⊗≫
        𝟙 (A.actHom (𝟙 a) (A.actHom (𝟙 b) g)) =
      𝟙 (actInvApp A a b m ≫ A.actHom (𝟙 (MC.tensorObj a b)) g ≫ A.assocApp a b m') ⊗≫
        (joinPass A a b g).hom ▷ A.assocApp a b m' ⊗≫
        A.actHom (𝟙 a) (A.actHom (𝟙 b) g) ◁ (actCounit A a b m').hom ⊗≫
        𝟙 (A.actHom (𝟙 a) (A.actHom (𝟙 b) g)) := by
  have h : A.actHom (𝟙 a) (A.actHom (𝟙 b) g) ◁ (actCounit A a b m').hom ≫
        (ρ_ (A.actHom (𝟙 a) (A.actHom (𝟙 b) g))).hom ≫
        (λ_ (A.actHom (𝟙 a) (A.actHom (𝟙 b) g))).inv =
      ((α_ _ _ _).inv ≫ (joinPass A a b g).inv ▷ A.assocApp a b m' ≫ (α_ _ _ _).hom ≫
          actInvApp A a b m ◁ (A.assocIdNat a b g).hom ≫ (α_ _ _ _).inv) ≫
        (actCounit A a b m).hom ▷ A.actHom (𝟙 a) (A.actHom (𝟙 b) g) :=
    assocCounitId_squareComm (B := A) a b g
  calc
    _ = 𝟙 _ ⊗≫ ((joinPass A a b g).hom ≫ (joinPass A a b g).inv) ▷
          A.assocApp a b m' ⊗≫ actInvApp A a b m ◁ (A.assocIdNat a b g).hom ⊗≫
          (actCounit A a b m).hom ▷ A.actHom (𝟙 a) (A.actHom (𝟙 b) g) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (joinPass A a b g).hom ▷ A.assocApp a b m' ⊗≫
          (A.actHom (𝟙 a) (A.actHom (𝟙 b) g) ◁ (actCounit A a b m').hom ≫ (ρ_ _).hom ≫
            (λ_ _).inv) ⊗≫ 𝟙 _ := by
      rw [h]
      bicategory
    _ = _ := by bicategory

/-- **The associahedron between joining cells**: the equation of the monoidality of alpha
induction at a component. -/
theorem joinCell_associahedron (a b c d : C) (y : M) :
    𝟙 (actInvApp A a b (A.actObj c (A.actObj d y)) ≫
          actInvApp A (MC.tensorObj a b) c (A.actObj d y) ≫
          actInvApp A (MC.tensorObj (MC.tensorObj a b) c) d y ≫
          A.actHom (MC.tensorHom (MC.assocApp a b c) (𝟙 d)) (𝟙 y) ≫
          A.actHom (MC.assocApp a (MC.tensorObj b c) d) (𝟙 y) ≫
          A.actHom (MC.tensorHom (𝟙 a) (MC.assocApp b c d)) (𝟙 y)) ⊗≫
      (actInvApp A a b (A.actObj c (A.actObj d y)) ≫
          actInvApp A (MC.tensorObj a b) c (A.actObj d y)) ◁ (joinShift A a b c d y).hom ▷
        (A.actHom (MC.assocApp a (MC.tensorObj b c) d) (𝟙 y) ≫
          A.actHom (MC.tensorHom (𝟙 a) (MC.assocApp b c d)) (𝟙 y)) ⊗≫
      (joinCell A a b c (A.actObj d y)).hom ▷
        (actInvApp A (MC.tensorObj a (MC.tensorObj b c)) d y ≫
          A.actHom (MC.assocApp a (MC.tensorObj b c) d) (𝟙 y) ≫
          A.actHom (MC.tensorHom (𝟙 a) (MC.assocApp b c d)) (𝟙 y)) ⊗≫
      A.actHom (𝟙 a) (actInvApp A b c (A.actObj d y)) ◁
        (joinCell A a (MC.tensorObj b c) d y).hom ▷
        A.actHom (MC.tensorHom (𝟙 a) (MC.assocApp b c d)) (𝟙 y) ⊗≫
      (A.actHom (𝟙 a) (actInvApp A b c (A.actObj d y)) ≫
          A.actHom (𝟙 a) (actInvApp A (MC.tensorObj b c) d y)) ◁
        (joinSlide A a b c d y).hom ⊗≫
      (actJoin A a b c d y).hom ▷ actInvApp A a (MC.tensorObj b (MC.tensorObj c d)) y ⊗≫
      𝟙 (A.actHom (𝟙 a) (A.actHom (𝟙 b) (actInvApp A c d y)) ≫
          A.actHom (𝟙 a) (actInvApp A b (MC.tensorObj c d) y) ≫
          actInvApp A a (MC.tensorObj b (MC.tensorObj c d)) y) =
    𝟙 (actInvApp A a b (A.actObj c (A.actObj d y)) ≫
          actInvApp A (MC.tensorObj a b) c (A.actObj d y) ≫
          actInvApp A (MC.tensorObj (MC.tensorObj a b) c) d y ≫
          A.actHom (MC.tensorHom (MC.assocApp a b c) (𝟙 d)) (𝟙 y) ≫
          A.actHom (MC.assocApp a (MC.tensorObj b c) d) (𝟙 y) ≫
          A.actHom (MC.tensorHom (𝟙 a) (MC.assocApp b c d)) (𝟙 y)) ⊗≫
      (actInvApp A a b (A.actObj c (A.actObj d y)) ≫
          actInvApp A (MC.tensorObj a b) c (A.actObj d y) ≫
          actInvApp A (MC.tensorObj (MC.tensorObj a b) c) d y) ◁
        (joinPentagon A a b c d y).hom ⊗≫
      actInvApp A a b (A.actObj c (A.actObj d y)) ◁
        (joinCell A (MC.tensorObj a b) c d y).hom ▷
        A.actHom (MC.assocApp a b (MC.tensorObj c d)) (𝟙 y) ⊗≫
      (joinPass A a b (actInvApp A c d y)).hom ▷
        (actInvApp A (MC.tensorObj a b) (MC.tensorObj c d) y ≫
          A.actHom (MC.assocApp a b (MC.tensorObj c d)) (𝟙 y)) ⊗≫
      A.actHom (𝟙 a) (A.actHom (𝟙 b) (actInvApp A c d y)) ◁
        (joinCell A a b (MC.tensorObj c d) y).hom ⊗≫
      𝟙 (A.actHom (𝟙 a) (A.actHom (𝟙 b) (actInvApp A c d y)) ≫
          A.actHom (𝟙 a) (actInvApp A b (MC.tensorObj c d) y) ≫
          actInvApp A a (MC.tensorObj b (MC.tensorObj c d)) y) := by
  have hι : (A.actHomIso (Iso.refl (MC.assocApp a b c)) ((A.freePseudofunctor y).mapId d)) =
      A.actHomIso (Iso.refl (MC.assocApp a b c)) (A.actIdIso d y) :=
    congrArg (fun t => A.actHomIso (Iso.refl (MC.assocApp a b c)) t)
      (Iso.ext (A.freePseudofunctor_mapId y d))
  have hπ : 𝟙 (actInvApp A a b (A.actObj c (A.actObj d y)) ≫
        actInvApp A (MC.tensorObj a b) c (A.actObj d y) ≫
        A.actHom (MC.assocApp a b c) (𝟙 (A.actObj d y)) ≫
        A.assocApp a (MC.tensorObj b c) (A.actObj d y) ≫
        A.actHom (𝟙 a) (A.assocApp b c (A.actObj d y))) ⊗≫
      (actInvApp A a b (A.actObj c (A.actObj d y)) ≫
          actInvApp A (MC.tensorObj a b) c (A.actObj d y)) ◁
        (A.pentagonator a b c (A.actObj d y)).hom ⊗≫
      actInvApp A a b (A.actObj c (A.actObj d y)) ◁
        (actCounit A (MC.tensorObj a b) c (A.actObj d y)).hom ▷
        A.assocApp a b (A.actObj c (A.actObj d y)) ⊗≫
      (actCounit A a b (A.actObj c (A.actObj d y))).hom =
    𝟙 _ ⊗≫ (joinCell A a b c (A.actObj d y)).hom ▷
        (A.assocApp a (MC.tensorObj b c) (A.actObj d y) ≫
          A.actHom (𝟙 a) (A.assocApp b c (A.actObj d y))) ⊗≫
      A.actHom (𝟙 a) (actInvApp A b c (A.actObj d y)) ◁
        (actCounit A a (MC.tensorObj b c) (A.actObj d y)).hom ▷
          A.actHom (𝟙 a) (A.assocApp b c (A.actObj d y)) ⊗≫
      (actActCounit A a b c (A.actObj d y)).hom := by
    have h := actConj_inv_counit A a b c (A.actObj d y)
    have hJ' : (joinCell A a b c (A.actObj d y)).hom = (α_ _ _ _).inv ≫
        (actConj A a b c (A.actObj d y)).inv ▷
          A.actHom (MC.assocApp a b c) (𝟙 (A.actObj d y)) ≫ (α_ _ _ _).hom ≫
        (A.actHom (𝟙 a) (actInvApp A b c (A.actObj d y)) ≫
            actInvApp A a (MC.tensorObj b c) (A.actObj d y)) ◁
          (assocImageCounit A a b c (A.actObj d y)).hom ≫ (ρ_ _).hom := by
      have hI : ((A.freePseudofunctor (A.actObj d y)).mapUnitIso
          (MC.assocCounitIso a b c).symm).symm = assocImageCounit A a b c (A.actObj d y) := by
        ext
        simp only [Pseudofunctor.mapUnitIso, Pseudofunctor.mapCounitIso,
          Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Category.assoc]
        rfl
      simp only [joinCell, hI, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
      rfl
    have hJ : (joinCell A a b c (A.actObj d y)).hom = 𝟙 _ ⊗≫
        (actConj A a b c (A.actObj d y)).inv ▷
          A.actHom (MC.assocApp a b c) (𝟙 (A.actObj d y)) ⊗≫
        (A.actHom (𝟙 a) (actInvApp A b c (A.actObj d y)) ≫
            actInvApp A a (MC.tensorObj b c) (A.actObj d y)) ◁
          (assocImageCounit A a b c (A.actObj d y)).hom ⊗≫ 𝟙 _ := by
      rw [hJ']
      bicategory
    rw [hJ]
    calc
      _ = 𝟙 _ ⊗≫ ((actInvApp A a b (A.actObj c (A.actObj d y)) ≫
              actInvApp A (MC.tensorObj a b) c (A.actObj d y)) ◁
            (A.pentagonator a b c (A.actObj d y)).hom ⊗≫
          actInvApp A a b (A.actObj c (A.actObj d y)) ◁
            (actCounit A (MC.tensorObj a b) c (A.actObj d y)).hom ▷
            A.assocApp a b (A.actObj c (A.actObj d y)) ⊗≫
          (actCounit A a b (A.actObj c (A.actObj d y))).hom) := by bicategory
      _ = _ := by rw [← h]; bicategory
  rw [joinCell_hom_eq A a (MC.tensorObj b c) d y, actJoin_hom_eq,
    joinCell_hom_eq A (MC.tensorObj a b) c d y, joinCell_hom_eq A a b (MC.tensorObj c d) y]
  refine (core_joinModulePentagon _ _ _ _ _ _ _ _ _ _ hπ).symm.trans (Eq.trans ?_
    (core_joinImage _ _ _ _ _ _ _ _ (assocInvIdNat_counit A a b (actInvApp A c d y))))
  have h := A.freeAssocAxiom y a b c d
  simp only [joinShift, ← hι]
  erw [h]
  rfl

end FarTopology.Fusion

end
