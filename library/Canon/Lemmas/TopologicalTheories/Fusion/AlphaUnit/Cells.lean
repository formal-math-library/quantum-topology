/-
The triangles of an action between inverse associativities and the unit section.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.Core
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost

/-!
# The triangles between inverse associativities

For a module 2-category the section `y ⟶ I ▷ y` of the unit, an inverse associativity and a
unitor compose to identities by the triangles `lambda` and `mu`. These cancellations satisfy the
unit equation with the join of inverse associativities.

* `FarTopology.Fusion.unitLeftCell`, `FarTopology.Fusion.unitRightCell`: the two cancellations.
* `FarTopology.Fusion.joinCell_unitPrism`: the equation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A pair of squares closing a cube with two counits is a square against inverses. -/
theorem isCounitSquare_of_squareComm {a b a' b' : Q} {z : a ⟶ a'} {j : a' ⟶ a} {z' : b ⟶ b'}
    {j' : b' ⟶ b} {x : a ⟶ b} {y : a' ⟶ b'} {ε : j ≫ z ≅ 𝟙 a'} {ε' : j' ≫ z' ≅ 𝟙 b'}
    {n : x ≫ z' ≅ z ≫ y} {m : y ≫ j' ≅ j ≫ x}
    (h : SquareComm (pasteNat m n) (idNat y) ε.hom ε'.hom) : IsCounitSquare ε ε' n m := by
  unfold SquareComm at h
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  unfold IsCounitSquare
  calc
    _ = m.inv ▷ z' ⊗≫ (y ◁ ε'.hom ≫ (ρ_ y).hom ≫ (λ_ y).inv) ⊗≫ 𝟙 y := by bicategory
    _ = 𝟙 ((j ≫ x) ≫ z') ⊗≫ (m.inv ≫ m.hom) ▷ z' ⊗≫ j ◁ n.hom ⊗≫ ε.hom ▷ y ⊗≫ 𝟙 y := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A square against inverses along a changed side. -/
theorem IsCounitSquare.changeSide {a b a' b' : Q} {z : a ⟶ a'} {j : a' ⟶ a} {z' : b ⟶ b'}
    {j' : b' ⟶ b} {x : a ⟶ b} {y y' : a' ⟶ b'} {ε : j ≫ z ≅ 𝟙 a'} {ε' : j' ≫ z' ≅ 𝟙 b'}
    {n : x ≫ z' ≅ z ≫ y} {m : y ≫ j' ≅ j ≫ x} (h : IsCounitSquare ε ε' n m) (e : y ≅ y') :
    IsCounitSquare ε ε' (n ≪≫ whiskerLeftIso z e) (whiskerRightIso e.symm j' ≪≫ m) := by
  unfold IsCounitSquare at h ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerRightIso_inv, Iso.symm_inv]
  calc
    _ = m.inv ▷ z' ⊗≫ (e.hom ▷ (j' ≫ z') ≫ y' ◁ ε'.hom) ⊗≫ 𝟙 y' := by bicategory
    _ = (m.inv ▷ z' ⊗≫ y ◁ ε'.hom ⊗≫ 𝟙 y) ⊗≫ e.hom ⊗≫ 𝟙 y' := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ j ◁ n.hom ⊗≫ (ε.hom ▷ y ≫ 𝟙 a' ◁ e.hom) ⊗≫ 𝟙 y' := by rw [h]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The image of a triangle followed by a counit. -/
theorem map₂_cancelTriangle {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {p q r : P}
    {x : p ⟶ q} {j : q ⟶ r} {l : r ⟶ p} {z : r ⟶ q} {v : q ⟶ p} (lam : l ≅ z ≫ v)
    (εj : j ≫ z ≅ 𝟙 q) (εv : x ≫ v ≅ 𝟙 p) :
    (F.mapComp₃ x j l).inv ≫
        F.map₂ (x ◁ (j ◁ lam.hom ≫ (α_ _ _ _).inv ≫ εj.hom ▷ v ≫ (λ_ v).hom) ≫ εv.hom) ≫
        (F.mapId p).hom =
      F.map x ◁ (F.map j ◁ (F.map₂ lam.hom ≫ (F.mapComp z v).hom) ≫ (α_ _ _ _).inv ≫
          (F.mapCounitIso εj).hom ▷ F.map v ≫ (λ_ _).hom) ≫
        (F.mapCounitIso εv).hom := by
  have hα : F.map₂ (α_ j z v).inv = (F.mapComp j (z ≫ v)).hom ≫
      F.map j ◁ (F.mapComp z v).hom ≫ (α_ _ _ _).inv ≫ (F.mapComp j z).inv ▷ F.map v ≫
        (F.mapComp (j ≫ z) v).inv := by
    rw [← cancel_epi (F.map₂ (α_ j z v).hom), ← F.map₂_comp]
    simp [Pseudofunctor.map₂_associator]
  simp [Pseudofunctor.mapComp₃, Pseudofunctor.mapCounitIso, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, hα,
    Pseudofunctor.map₂_left_unitor]

/-- A unit equation with the left triangle and the naturality moved to the first side. -/
theorem core_prism_move {o₀ o₁ o₂ o₃ o₄ o₅ o₆ : Q} {W : o₃ ⟶ o₄} {W₂ : o₄ ⟶ o₅} {Z : o₅ ⟶ o₀}
    {sA : o₄ ⟶ o₆} {L : o₆ ⟶ o₀} {sB : o₆ ⟶ o₁} {U : o₁ ⟶ o₀} {zb : o₃ ⟶ o₂}
    {za : o₂ ⟶ o₁} {V : o₃ ⟶ o₅} {R R₀ : o₂ ⟶ o₀} (π : W ≫ sA ≫ sB ≅ zb ≫ za)
    (μ : R ≅ za ≫ U) (N : W₂ ≫ Z ≅ sA ≫ L) (lam : sB ≫ U ≅ L) (mid : W ≫ W₂ ≅ V)
    (nV : V ≫ Z ≅ zb ≫ R₀) (e : R₀ ≅ R)
    (h : (W ≫ sA) ◁ lam.inv ⊗≫ π.hom ▷ U ⊗≫ zb ◁ μ.inv =
      𝟙 _ ⊗≫ W ◁ N.inv ⊗≫ mid.hom ▷ Z ⊗≫ nV.hom ⊗≫ zb ◁ e.hom ⊗≫ 𝟙 (zb ≫ R)) :
    𝟙 ((W ≫ W₂) ≫ Z) ⊗≫ W ◁ (N.hom ≫ sA ◁ lam.inv) ⊗≫ π.hom ▷ U ⊗≫ 𝟙 (zb ≫ za ≫ U) =
      𝟙 ((W ≫ W₂) ≫ Z) ⊗≫ mid.hom ▷ Z ⊗≫ (nV.hom ≫ zb ◁ e.hom) ⊗≫ zb ◁ μ.hom := by
  calc
    _ = 𝟙 _ ⊗≫ W ◁ N.hom ⊗≫ ((W ≫ sA) ◁ lam.inv ⊗≫ π.hom ▷ U ⊗≫
          zb ◁ (μ.inv ≫ μ.hom)) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ W ◁ N.hom ⊗≫ ((W ≫ sA) ◁ lam.inv ⊗≫ π.hom ▷ U ⊗≫ zb ◁ μ.inv) ⊗≫
          zb ◁ μ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ W ◁ (N.hom ≫ N.inv) ⊗≫ mid.hom ▷ Z ⊗≫ nV.hom ⊗≫ zb ◁ e.hom ⊗≫
          zb ◁ μ.hom := by rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M)

/-- The action merges composable pairs of 2-morphisms. -/
@[reassoc]
theorem act_map₂_pair {c c' : C} {m m' : M} {f f' f'' : c ⟶ c'} {g g' g'' : m ⟶ m'}
    (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g') (β' : g' ⟶ g'') :
    A.act.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (α ×ₘ β) ≫
        A.act.map₂ (f := f' ×ₘ g') (g := f'' ×ₘ g'') (α' ×ₘ β') =
      A.act.map₂ (f := f ×ₘ g) (g := f'' ×ₘ g'') ((α ≫ α') ×ₘ (β ≫ β')) :=
  (A.act.map₂_comp _ _).symm

/-- The section `y ⟶ I ▷ y` of the unit. -/
abbrev unitSection (y : M) : y ⟶ A.actObj MC.tensorUnit.unit y :=
  A.unit.inv.app y

/-- The section cancelled against the unit. -/
abbrev unitCounit (y : M) : unitSection A y ≫ A.unitApp y ≅ 𝟙 y :=
  modAppIso A.unit.counit y

/-- The section cancelled against the unit, under the action of an object. -/
abbrev actUnitCounit (c : C) (y : M) :
    A.actHom (𝟙 c) (unitSection A y) ≫ A.actHom (𝟙 c) (A.unitApp y) ≅ 𝟙 (A.actObj c y) :=
  (A.actBy c).mapCounitIso (unitCounit A y)

/-- An inverse associativity cancelled under the action of an object. -/
abbrev actActCounit (a b c : C) (y : M) :
    A.actHom (𝟙 a) (actInvApp A b c y) ≫ A.actHom (𝟙 a) (A.assocApp b c y) ≅
      𝟙 (A.actObj a (A.actObj b (A.actObj c y))) :=
  (A.actBy a).mapCounitIso (actCounit A b c y)

/-- The image of the counit of the associator. -/
abbrev assocImageCounit (a b c : C) (y : M) :
    A.actHom (MC.assocInvApp a b c) (𝟙 y) ≫ A.actHom (MC.assocApp a b c) (𝟙 y) ≅
      𝟙 (A.actObj (MC.tensorObj a (MC.tensorObj b c)) y) :=
  (A.freePseudofunctor y).mapCounitIso (MC.assocCounitIso a b c)

/-- The left triangle under the action of an object, split. -/
def actLambda (a c : C) (y : M) :
    A.actHom (𝟙 a) (A.actHom (MC.tensorUnit.lApp c) (𝟙 y)) ≅
      A.actHom (𝟙 a) (A.assocApp MC.tensorUnit.unit c y) ≫
        A.actHom (𝟙 a) (A.unitApp (A.actObj c y)) :=
  (A.actBy a).map₂Iso (A.lambda c y) ≪≫ (A.actBy a).mapComp _ _

/-- The middle 2-unitor acting. -/
def middleImage (a c : C) (y : M) :
    A.actHom (MC.assocApp a MC.tensorUnit.unit c) (𝟙 y) ≫
        A.actHom (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 y) ≅
      A.actHom (MC.tensorHom (MC.tensorUnit.rApp a) (𝟙 c)) (𝟙 y) :=
  ((A.freePseudofunctor y).mapComp _ _).symm ≪≫
    (A.freePseudofunctor y).map₂Iso (MC.twoUnitors.middleApp a c)

/-- The left triangle between inverse associativities. -/
def unitLeftCell (c : C) (y : M) :
    unitSection A (A.actObj c y) ≫ actInvApp A MC.tensorUnit.unit c y ≫
        A.actHom (MC.tensorUnit.lApp c) (𝟙 y) ≅
      𝟙 (A.actObj c y) :=
  whiskerLeftIso _ (whiskerLeftIso _ (A.lambda c y) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (actCounit A MC.tensorUnit.unit c y) _ ≪≫ λ_ _) ≪≫
    unitCounit A (A.actObj c y)

/-- The middle triangle between inverse associativities. -/
def unitRightCell (c : C) (y : M) :
    A.actHom (𝟙 c) (unitSection A y) ≫ actInvApp A c MC.tensorUnit.unit y ≫
        A.actHom (MC.tensorUnit.rApp c) (𝟙 y) ≅
      𝟙 (A.actObj c y) :=
  whiskerLeftIso _ (whiskerLeftIso _ (A.mu c y) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (actCounit A c MC.tensorUnit.unit y) _ ≪≫ λ_ _) ≪≫
    actUnitCounit A c y

/-- The left triangle under the action of an object. -/
def actUnitLeftCell (a c : C) (y : M) :
    A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫
        A.actHom (𝟙 a) (actInvApp A MC.tensorUnit.unit c y) ≫
        A.actHom (𝟙 a) (A.actHom (MC.tensorUnit.lApp c) (𝟙 y)) ≅
      𝟙 (A.actObj a (A.actObj c y)) :=
  ((A.actBy a).mapComp₃ _ _ _).symm ≪≫ (A.actBy a).map₂Iso (unitLeftCell A c y) ≪≫
    (A.actBy a).mapId _

/-- The square of the inverse associativity at identities of the last two variables. -/
theorem isCounitSquare_assoc {a a' b b' : C} (f : a ⟶ a') (g : b ⟶ b') (y : M) :
    IsCounitSquare (actCounit A a b y) (actCounit A a' b' y) (A.assocNat f g (𝟙 y))
      (A.assoc.inv.naturality ((f ×ₘ g) ×ₘ 𝟙 y)) := by
  refine isCounitSquare_of_squareComm ?_
  have h : SquareComm _ _ (actCounit A a b y).hom (actCounit A a' b' y).hom :=
    A.assoc.counit.hom.as.naturality ((f ×ₘ g) ×ₘ 𝟙 y)
  rw [naturality_id_eq_idNat', naturality_comp_eq_pasteNat] at h
  exact h

/-- The counit of a mapped adjunction with an identity is the one of the free pseudofunctor. -/
theorem free_mapAdjunction_counit {p q : C} {f : p ⟶ q} {g : q ⟶ p}
    (adj : Bicategory.Adjunction f g) (ε : g ≫ f ≅ 𝟙 q) (h : adj.counit = ε.hom) (y : M) :
    (A.act.mapAdjunction (adj.prod (Bicategory.Adjunction.id y))).counit =
      ((A.freePseudofunctor y).mapCounitIso ε).hom := by
  have hc : ((A.freePseudofunctor y).mapComp g f).inv =
      (A.act.mapComp (g ×ₘ 𝟙 y) (f ×ₘ 𝟙 y)).inv ≫
        A.act.map₂ (f := (g ≫ f) ×ₘ (𝟙 y ≫ 𝟙 y)) (g := (g ≫ f) ×ₘ 𝟙 y)
          (𝟙 (g ≫ f) ×ₘ (λ_ (𝟙 y)).hom) := rfl
  simp only [Pseudofunctor.mapCounitIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, hc, A.freePseudofunctor_map₂]
  rw [show ((A.freePseudofunctor y).mapId q).hom = (A.actIdIso q y).hom from
    A.freePseudofunctor_mapId y q]
  simp only [Pseudofunctor.mapAdjunction, Adjunction.prod, Bicategory.Adjunction.id, h,
    ActionData.actIdIso]
  erw [Category.assoc]
  have hP : (ε.hom ×ₘ (ρ_ (𝟙 y)).hom : ((g ≫ f) ×ₘ (𝟙 y ≫ 𝟙 y) : (q, y) ⟶ (q, y)) ⟶ 𝟙 (q, y)) =
      ((𝟙 (g ≫ f) ×ₘ (λ_ (𝟙 y)).hom) :
        ((g ≫ f) ×ₘ (𝟙 y ≫ 𝟙 y) : (q, y) ⟶ (q, y)) ⟶ (g ≫ f) ×ₘ 𝟙 y) ≫ (ε.hom ×ₘ 𝟙 (𝟙 y)) :=
    Prod.ext (Category.id_comp _).symm ((Category.comp_id _).trans unitors_equal).symm
  exact congrArg (fun z => _ ≫ z) ((congrArg (fun z => A.act.map₂ z ≫ _) hP).trans
    ((congrArg (fun z => z ≫ _) (A.act.map₂_comp _ _)).trans (Category.assoc _ _ _)))

/-- The conjugate pentagonator followed by the forward associativities. -/
theorem actConj_inv_counit (a b c : C) (y : M) :
    (actConj A a b c y).inv ▷ (A.actHom (MC.assocApp a b c) (𝟙 y) ≫
          A.assocApp a (MC.tensorObj b c) y ≫ A.actHom (𝟙 a) (A.assocApp b c y)) ⊗≫
        ((A.actHom (𝟙 a) (actInvApp A b c y) ≫ actInvApp A a (MC.tensorObj b c) y) ◁
          (assocImageCounit A a b c y).hom) ▷
          (A.assocApp a (MC.tensorObj b c) y ≫ A.actHom (𝟙 a) (A.assocApp b c y)) ⊗≫
        (A.actHom (𝟙 a) (actInvApp A b c y) ◁ (actCounit A a (MC.tensorObj b c) y).hom) ▷
          A.actHom (𝟙 a) (A.assocApp b c y) ⊗≫
        (actActCounit A a b c y).hom =
      (actInvApp A a b (A.actObj c y) ≫ actInvApp A (MC.tensorObj a b) c y) ◁
          (A.pentagonator a b c y).hom ⊗≫
        actInvApp A a b (A.actObj c y) ◁ (actCounit A (MC.tensorObj a b) c y).hom ▷
          A.assocApp a b (A.actObj c y) ⊗≫
        (actCounit A a b (A.actObj c y)).hom := by
  have h := Bicategory.Adjunction.conjugateEquiv_counit
    ((actAdjunction A (MC.tensorObj a b) c y).comp (actAdjunction A a b (A.actObj c y)))
    ((A.act.mapAdjunction ((MC.assocAdjunction a b c).prod (Adjunction.id y))).comp
      ((actAdjunction A a (MC.tensorObj b c) y).comp
        (A.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction A b c y)))))
    (A.pentagonator a b c y).hom
  have h₁ := free_mapAdjunction_counit A (MC.assocAdjunction a b c) (MC.assocCounitIso a b c) rfl y
  have h₂ : (A.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction A b c y))).counit =
      ((A.actBy a).mapCounitIso (actCounit A b c y)).hom := by
    have hc : ((A.actBy a).mapComp (actInvApp A b c y) (A.assocApp b c y)).inv =
        (A.mergeRight a (actInvApp A b c y) (A.assocApp b c y)).hom :=
      congrArg Iso.hom (A.actBy_mapComp a (actInvApp A b c y) (A.assocApp b c y))
    have hi : ((A.actBy a).mapId (A.actObj b (A.actObj c y))).hom =
        (A.actIdIso a (A.actObj b (A.actObj c y))).hom := by
      change A.act.map₂ (𝟙 _) ≫ _ = _
      erw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    simp only [Pseudofunctor.mapCounitIso, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, hc, hi]
    simp [Pseudofunctor.mapAdjunction, Adjunction.prod, Bicategory.Adjunction.id,
      ActionData.actIdIso, ActionData.actHomIso, ActionData.mergeRight, A.actBy_map₂,
      ActionData.actComp, unitors_equal]
    erw [Category.assoc, act_map₂_pair_assoc]
    simp
    rfl
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, h₁, h₂] at h
  simp only [actConj, Iso.symm_inv, Bicategory.conjugateIsoEquiv_apply_hom] at h ⊢
  refine Eq.trans ?_ (h.trans ?_)
  · bicategory
  · bicategory

/-- The first unit equation with the triangles written out. -/
theorem unitPrism_join (a c : C) (y : M) :
    let I := MC.tensorUnit.unit
    𝟙 ((A.actHom (MC.assocApp a I c) (𝟙 y) ≫
            A.actHom (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 y)) ≫ A.assocApp a c y) ⊗≫
        A.actHom (MC.assocApp a I c) (𝟙 y) ◁
          ((A.assocNat (𝟙 a) (MC.tensorUnit.lApp c) (𝟙 y)).hom ≫
            A.assocApp a (MC.tensorObj I c) y ◁ (actLambda A a c y).hom) ⊗≫
        (A.pentagonator a I c y).hom ▷ A.actHom (𝟙 a) (A.unitApp (A.actObj c y)) ⊗≫
        𝟙 (A.assocApp (MC.tensorObj a I) c y ≫ A.assocApp a I (A.actObj c y) ≫
          A.actHom (𝟙 a) (A.unitApp (A.actObj c y))) =
      𝟙 _ ⊗≫ (middleImage A a c y).hom ▷ A.assocApp a c y ⊗≫
        ((A.assocNat (MC.tensorUnit.rApp a) (𝟙 c) (𝟙 y)).hom ≫
          A.assocApp (MC.tensorObj a I) c y ◁
            (A.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (A.actIdIso c y)).hom) ⊗≫
        A.assocApp (MC.tensorObj a I) c y ◁ (A.mu a (A.actObj c y)).hom := by
  intro I
  let F := A.freePseudofunctor y
  let lam := (A.actComp (𝟙 a) (𝟙 a) (A.assocApp I c y) (A.unitApp (A.actObj c y)) ≪≫
    A.actHomIso (λ_ (𝟙 a)) (A.lambda c y).symm)
  have hl : (actLambda A a c y).hom = lam.inv := by
    refine (congrArg₂ (fun p q => p ≫ q) (A.actBy_map₂ a (A.lambda c y).hom)
      (congrArg Iso.inv (A.actBy_mapComp a (A.assocApp I c y)
        (A.unitApp (A.actObj c y))))).trans ?_
    simp [lam, ActionData.mergeRight, ActionData.actHomIso]
    erw [act_map₂_pair_assoc, Category.comp_id, Category.id_comp]
    rfl
  have hm : (middleImage A a c y).hom =
      (A.actComp (MC.assocApp a I c) (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 y) (𝟙 y) ≪≫
        A.actHomIso (MC.twoUnitors.middleApp a c) (λ_ (𝟙 y))).hom := by
    let p := MC.assocApp a I c
    let q := MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)
    have hc : (F.mapComp p q).inv = (A.act.mapComp (p ×ₘ 𝟙 y) (q ×ₘ 𝟙 y)).inv ≫
        A.act.map₂ (f := (p ≫ q) ×ₘ (𝟙 y ≫ 𝟙 y)) (g := (p ≫ q) ×ₘ 𝟙 y)
          (𝟙 (p ≫ q) ×ₘ (λ_ (𝟙 y)).hom) := rfl
    refine (congrArg (fun z => z ≫ _) hc).trans ((Category.assoc _ _ _).trans ?_)
    refine Eq.trans ?_ (rfl : (A.act.mapComp (p ×ₘ 𝟙 y) (q ×ₘ 𝟙 y)).inv ≫
      A.act.map₂ ((MC.twoUnitors.middleApp a c).hom ×ₘ (λ_ (𝟙 y)).hom) = _)
    refine congrArg (fun z => _ ≫ z) ((act_map₂_pair A _ _ _ _).trans ?_)
    exact congrArg A.act.map₂ (Prod.ext (Category.id_comp _) (Category.comp_id _))
  rw [hl, hm]
  exact core_prism_move (A.pentagonator a I c y) (A.mu a (A.actObj c y))
    (A.assocNat (𝟙 a) (MC.tensorUnit.lApp c) (𝟙 y)) lam
    (A.actComp (MC.assocApp a I c) (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 y) (𝟙 y) ≪≫
      A.actHomIso (MC.twoUnitors.middleApp a c) (λ_ (𝟙 y)))
    (A.assocNat (MC.tensorUnit.rApp a) (𝟙 c) (𝟙 y))
    (A.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (A.actIdIso c y)) (A.unitPrism₂ a c y)

/-- **The triangles and the join.** Cancelling by the middle triangle agrees with joining and
cancelling by the left triangle. -/
theorem joinCell_unitPrism (a c : C) (y : M) :
    let I := MC.tensorUnit.unit
    𝟙 (A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫ actInvApp A a I (A.actObj c y) ≫
          actInvApp A (MC.tensorObj a I) c y ≫ A.actHom (MC.assocApp a I c) (𝟙 y) ≫
          A.actHom (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 y)) ⊗≫
        (A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫ actInvApp A a I (A.actObj c y) ≫
          actInvApp A (MC.tensorObj a I) c y) ◁
            (middleImage A a c y).hom ⊗≫
        (A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫ actInvApp A a I (A.actObj c y)) ◁
          (actInvIdNat A (MC.tensorUnit.rApp a) c y).inv ⊗≫
        (unitRightCell A a (A.actObj c y)).hom ▷ actInvApp A a c y ⊗≫
        𝟙 (actInvApp A a c y) =
      𝟙 _ ⊗≫
        A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ◁ (joinCell A a I c y).hom ▷
          A.actHom (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 y) ⊗≫
        (A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ≫
            A.actHom (𝟙 a) (actInvApp A I c y)) ◁
          (actInvMidNat A a (MC.tensorUnit.lApp c) y).inv ⊗≫
        (actUnitLeftCell A a c y).hom ▷ actInvApp A a c y ⊗≫ 𝟙 (actInvApp A a c y) := by
  intro I
  have hε : (actUnitLeftCell A a c y).hom =
      A.actHom (𝟙 a) (unitSection A (A.actObj c y)) ◁
          (A.actHom (𝟙 a) (actInvApp A I c y) ◁ (actLambda A a c y).hom ≫ (α_ _ _ _).inv ≫
            (actActCounit A a I c y).hom ▷ A.actHom (𝟙 a) (A.unitApp (A.actObj c y)) ≫
            (λ_ _).hom) ≫
        (actUnitCounit A a (A.actObj c y)).hom := by
    exact map₂_cancelTriangle (A.actBy a) (A.lambda c y) (actCounit A I c y)
      (unitCounit A (A.actObj c y))
  have hJ : (joinCell A a I c y).hom =
      (α_ _ _ _).inv ≫ (actConj A a I c y).inv ▷ A.actHom (MC.assocApp a I c) (𝟙 y) ≫
        (α_ _ _ _).hom ≫ (A.actHom (𝟙 a) (actInvApp A I c y) ≫
          actInvApp A a (MC.tensorObj I c) y) ◁ (assocImageCounit A a I c y).hom ≫
        (ρ_ _).hom := by
    have hI : ((A.freePseudofunctor y).mapUnitIso (MC.assocCounitIso a I c).symm).symm =
        assocImageCounit A a I c y := by
      ext
      simp only [Pseudofunctor.mapUnitIso, assocImageCounit, Pseudofunctor.mapCounitIso,
        Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Category.assoc]
      rfl
    simp only [joinCell, hI, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
    rfl
  have h := core_joinUnit (actUnitCounit A a (A.actObj c y))
    (actCounit A a I (A.actObj c y)) (actCounit A (MC.tensorObj a I) c y) (actCounit A a c y)
    (assocImageCounit A a I c y) (actCounit A a (MC.tensorObj I c) y)
    (actActCounit A a I c y) (A.pentagonator a I c y) (actConj A a I c y)
    (middleImage A a c y)
    (A.assocNat (MC.tensorUnit.rApp a) (𝟙 c) (𝟙 y) ≪≫
      whiskerLeftIso _ (A.actHomIso (Iso.refl _) (A.actIdIso c y)))
    (A.mu a (A.actObj c y)) (A.assocNat (𝟙 a) (MC.tensorUnit.lApp c) (𝟙 y))
    (actLambda A a c y)
    (actInvIdNat A (MC.tensorUnit.rApp a) c y) (actInvMidNat A a (MC.tensorUnit.lApp c) y)
    (IsCounitSquare.changeSide (isCounitSquare_assoc A (MC.tensorUnit.rApp a) (𝟙 c) y) _)
    (isCounitSquare_assoc A (𝟙 a) (MC.tensorUnit.lApp c) y)
    (actConj_inv_counit A a I c y) (unitPrism_join A a c y)
    (fun p q e => by
      obtain ⟨g, ⟨η⟩, -⟩ := A.isEquivalence_assocApp a c y
      exact eq_of_whiskerRight η.symm e)
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [unitRightCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  · rw [hε, hJ]
    bicategory

end FarTopology.Fusion

end
