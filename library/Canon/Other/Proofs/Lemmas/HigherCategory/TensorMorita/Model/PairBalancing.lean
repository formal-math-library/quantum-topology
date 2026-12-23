import Canon.Other.Proofs.Lemmas.Category.Action.Prod
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Balancing

/-!
# Balancings over a pair of categories

A balancing over `D × D'` of a bifunctor on pairs amounts to two commuting balancings, one over
each of `D` and `D'`.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe v v₁ v₁' v₂ v₂' v₃ v₃' u u₁ u₁' u₂ u₂' u₃ u₃'

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {D' : Type u₁'} [Category.{v₁'} D'] [MonoidalCategory D']
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]
  {M' : Type u₂'} [Category.{v₂'} M'] [MonoidalRightAction D' M']
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction D N]
  {N' : Type u₃'} [Category.{v₃'} N'] [MonoidalLeftAction D' N']
  {L : Type u} [Category.{v} L]

attribute [local instance] prodLeftAction prodRightAction

namespace Balancing

variable {F : M × M' ⥤ N × N' ⥤ L} (β : Balancing (D × D') F)

/-- A balancing over a tensor product, through an isomorphism of acting objects. -/
theorem balance_tensor {c c' e : D × D'} (g : c ⊗ c' ≅ e) (x : M × M') (y : N × N') :
    (β.balance x e y).hom = (F.map (x ⊴ᵣ g.inv ≫ (αᵣ x c c').hom)).app y ≫
      (β.balance (x ⊙ᵣ c) c' y).hom ≫ (β.balance x c (c' ⊙ₗ y)).hom ≫
        (F.obj x).map ((αₗ c c' y).inv ≫ g.hom ⊵ₗ y) := by
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, Functor.map_comp,
    ← reassoc_of% β.pentagon, ← (F.obj x).map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ← β.naturality_middle,
    ← NatTrans.comp_app_assoc, ← F.map_comp, ← MonoidalRightAction.actionHomRight_comp,
    Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id, CategoryTheory.Functor.map_id]
  simp

/-- Two balancing steps, conjugated by morphisms, in one. -/
theorem balance_comp {x₀ x₁ x : M × M'} {c c' : D × D'} {y y₁ y₂ : N × N'}
    (a : x₀ ⟶ x₁ ⊙ᵣ c') (a' : x₁ ⟶ x ⊙ᵣ c) (b : c' ⊙ₗ y ⟶ y₁) (b' : c ⊙ₗ y₁ ⟶ y₂) :
    ((F.map a).app y ≫ (β.balance x₁ c' y).hom ≫ (F.obj x₁).map b) ≫
        (F.map a').app y₁ ≫ (β.balance x c y₁).hom ≫ (F.obj x).map b' =
      (F.map (a ≫ a' ⊵ᵣ c')).app y ≫ (β.balance (x ⊙ᵣ c) c' y).hom ≫
        (β.balance x c (c' ⊙ₗ y)).hom ≫ (F.obj x).map (c ⊴ₗ b ≫ b') := by
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [NatTrans.naturality_assoc, reassoc_of% β.naturality_left,
    reassoc_of% β.naturality_right]

/-- The balancing over the first category alone. -/
def balFst (x : M × M') (d : D) (y : N × N') :
    (F.obj ((x.1 ⊙ᵣ d, x.2) : M × M')).obj y ≅ (F.obj x).obj ((d ⊙ₗ y.1, y.2) : N × N') :=
  (F.mapIso (Iso.prod (Iso.refl _) (ρᵣ x.2).symm :
    ((x.1 ⊙ᵣ d, x.2) : M × M') ≅ x ⊙ᵣ ((d, 𝟙_ D') : D × D'))).app y ≪≫
      β.balance x (d, 𝟙_ D') y ≪≫ (F.obj x).mapIso (Iso.prod (Iso.refl _) (λₗ y.2) :
        ((d, 𝟙_ D') : D × D') ⊙ₗ y ≅ ((d ⊙ₗ y.1, y.2) : N × N'))

/-- The balancing over the second category alone. -/
def balSnd (x : M × M') (d : D') (y : N × N') :
    (F.obj ((x.1, x.2 ⊙ᵣ d) : M × M')).obj y ≅ (F.obj x).obj ((y.1, d ⊙ₗ y.2) : N × N') :=
  (F.mapIso (Iso.prod (ρᵣ x.1).symm (Iso.refl _) :
    ((x.1, x.2 ⊙ᵣ d) : M × M') ≅ x ⊙ᵣ ((𝟙_ D, d) : D × D'))).app y ≪≫
      β.balance x (𝟙_ D, d) y ≪≫ (F.obj x).mapIso (Iso.prod (λₗ y.1) (Iso.refl _) :
        ((𝟙_ D, d) : D × D') ⊙ₗ y ≅ ((y.1, d ⊙ₗ y.2) : N × N'))

theorem balFst_hom (x : M × M') (d : D) (y : N × N') : (β.balFst x d y).hom =
    (F.map ((𝟙 (x.1 ⊙ᵣ d), (ρᵣ x.2).inv) :
      ((x.1 ⊙ᵣ d, x.2) : M × M') ⟶ x ⊙ᵣ ((d, 𝟙_ D') : D × D'))).app y ≫
      (β.balance x (d, 𝟙_ D') y).hom ≫ (F.obj x).map ((𝟙 (d ⊙ₗ y.1), (λₗ y.2).hom) :
        ((d, 𝟙_ D') : D × D') ⊙ₗ y ⟶ ((d ⊙ₗ y.1, y.2) : N × N')) :=
  rfl

theorem balSnd_hom (x : M × M') (d : D') (y : N × N') : (β.balSnd x d y).hom =
    (F.map (((ρᵣ x.1).inv, 𝟙 (x.2 ⊙ᵣ d)) :
      ((x.1, x.2 ⊙ᵣ d) : M × M') ⟶ x ⊙ᵣ ((𝟙_ D, d) : D × D'))).app y ≫
      (β.balance x (𝟙_ D, d) y).hom ≫ (F.obj x).map (((λₗ y.1).hom, 𝟙 (d ⊙ₗ y.2)) :
        ((𝟙_ D, d) : D × D') ⊙ₗ y ⟶ ((y.1, d ⊙ₗ y.2) : N × N')) :=
  rfl

section Units

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {X : Type u₂} [Category.{v₂} X]
  [MonoidalRightAction E X] {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction E Y]

theorem actionRight_leftUnitor_inv (x : X) (c : E) :
    x ⊴ᵣ (λ_ c).inv ≫ (αᵣ x (𝟙_ E) c).hom = (ρᵣ x).inv ⊵ᵣ c := by
  rw [← cancel_epi (x ⊴ᵣ (λ_ c).hom), ← MonoidalRightAction.actionHomRight_comp_assoc]
  simp [MonoidalRightAction.actionHom_leftUnitor]

theorem actionRight_rightUnitor_inv (x : X) (c : E) :
    x ⊴ᵣ (ρ_ c).inv ≫ (αᵣ x c (𝟙_ E)).hom = (ρᵣ (x ⊙ᵣ c)).inv := by
  rw [← cancel_epi (x ⊴ᵣ (ρ_ c).hom), ← MonoidalRightAction.actionHomRight_comp_assoc]
  simp [MonoidalRightAction.actionHom_rightUnitor]

theorem actionLeft_leftUnitor (c : E) (y : Y) :
    (αₗ (𝟙_ E) c y).inv ≫ (λ_ c).hom ⊵ₗ y = (λₗ (c ⊙ₗ y)).hom := by
  simp

theorem actionLeft_rightUnitor (c : E) (y : Y) :
    (αₗ c (𝟙_ E) y).inv ≫ (ρ_ c).hom ⊵ₗ y = c ⊴ₗ (λₗ y).hom := by
  simp

end Units

/-- The balancing is that over the first category followed by that over the second. -/
theorem balance_eq_fst_snd (x : M × M') (d : D) (d' : D') (y : N × N') :
    (β.balance x (d, d') y).hom = (β.balFst (x.1, x.2 ⊙ᵣ d') d y).hom ≫
      (β.balSnd x d' (d ⊙ₗ y.1, y.2)).hom := by
  rw [balFst_hom, balSnd_hom, balance_comp,
    β.balance_tensor (Iso.prod (λ_ d) (ρ_ d') :
      ((𝟙_ D, d') : D × D') ⊗ (d, 𝟙_ D') ≅ (d, d')) x y]
  congr 1
  · congr 2
    ext
    · exact (actionRight_leftUnitor_inv x.1 d).trans (Category.id_comp _).symm
    · exact (actionRight_rightUnitor_inv x.2 d').trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalRightAction.id_actionHomLeft _ _).symm))
  · congr 3
    ext
    · exact (actionLeft_leftUnitor d y.1).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_id _ _).symm))
    · exact (actionLeft_rightUnitor d' y.2).trans (Category.comp_id _).symm

/-- The balancing is that over the second category followed by that over the first. -/
theorem balance_eq_snd_fst (x : M × M') (d : D) (d' : D') (y : N × N') :
    (β.balance x (d, d') y).hom = (β.balSnd (x.1 ⊙ᵣ d, x.2) d' y).hom ≫
      (β.balFst x d (y.1, d' ⊙ₗ y.2)).hom := by
  rw [balFst_hom, balSnd_hom, balance_comp,
    β.balance_tensor (Iso.prod (ρ_ d) (λ_ d') :
      ((d, 𝟙_ D') : D × D') ⊗ (𝟙_ D, d') ≅ (d, d')) x y]
  congr 1
  · congr 2
    ext
    · exact (actionRight_rightUnitor_inv x.1 d).trans ((Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (MonoidalRightAction.id_actionHomLeft _ _).symm))
    · exact (actionRight_leftUnitor_inv x.2 d').trans (Category.id_comp _).symm
  · congr 3
    ext
    · exact (actionLeft_rightUnitor d y.1).trans (Category.comp_id _).symm
    · exact (actionLeft_leftUnitor d' y.2).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_id _ _).symm))

theorem balFst_pentagon (x : M × M') (d d' : D) (y : N × N') :
    (β.balFst x (d ⊗ d') y).hom ≫ (F.obj x).map (((αₗ d d' y.1).hom, 𝟙 y.2) :
        (((d ⊗ d') ⊙ₗ y.1, y.2) : N × N') ⟶ (d ⊙ₗ d' ⊙ₗ y.1, y.2)) =
      (F.map (((αᵣ x.1 d d').hom, 𝟙 x.2) :
        ((x.1 ⊙ᵣ (d ⊗ d'), x.2) : M × M') ⟶ ((x.1 ⊙ᵣ d) ⊙ᵣ d', x.2))).app y ≫
        (β.balFst (x.1 ⊙ᵣ d, x.2) d' y).hom ≫ (β.balFst x d (d' ⊙ₗ y.1, y.2)).hom := by
  rw [balFst_hom, balFst_hom, balFst_hom, balance_comp, ← NatTrans.comp_app_assoc, ← F.map_comp,
    β.balance_tensor (Iso.prod (Iso.refl (d ⊗ d')) (λ_ (𝟙_ D')) :
      ((d, 𝟙_ D') : D × D') ⊗ (d', 𝟙_ D') ≅ (d ⊗ d', 𝟙_ D')) x y]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [← NatTrans.comp_app_assoc, ← F.map_comp]
  congr 1
  · congr 2
    ext
    · change 𝟙 _ ≫ x.1 ⊴ᵣ 𝟙 (d ⊗ d') ≫ (αᵣ x.1 d d').hom =
        (αᵣ x.1 d d').hom ≫ 𝟙 _ ≫ 𝟙 (x.1 ⊙ᵣ d) ⊵ᵣ d'
      rw [MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft]
      simp
    · change (ρᵣ x.2).inv ≫ x.2 ⊴ᵣ (λ_ (𝟙_ D')).inv ≫ (αᵣ x.2 _ _).hom =
        𝟙 x.2 ≫ (ρᵣ x.2).inv ≫ (ρᵣ x.2).inv ⊵ᵣ 𝟙_ D'
      rw [actionRight_leftUnitor_inv, Category.id_comp]
  · congr 3
    ext
    · change (αₗ d d' y.1).inv ≫ 𝟙 (d ⊗ d') ⊵ₗ y.1 ≫ 𝟙 _ ≫ (αₗ d d' y.1).hom =
        d ⊴ₗ 𝟙 (d' ⊙ₗ y.1) ≫ 𝟙 _
      rw [MonoidalLeftAction.actionHomRight_id, MonoidalLeftAction.id_actionHomLeft]
      simp
    · change (αₗ _ _ y.2).inv ≫ (λ_ (𝟙_ D')).hom ⊵ₗ y.2 ≫ (λₗ y.2).hom ≫ 𝟙 y.2 =
        𝟙_ D' ⊴ₗ (λₗ y.2).hom ≫ (λₗ y.2).hom
      rw [Category.comp_id, ← Category.assoc, actionLeft_leftUnitor,
        MonoidalLeftAction.actionUnitIso_hom_naturality]

theorem balSnd_pentagon (x : M × M') (d d' : D') (y : N × N') :
    (β.balSnd x (d ⊗ d') y).hom ≫ (F.obj x).map ((𝟙 y.1, (αₗ d d' y.2).hom) :
        ((y.1, (d ⊗ d') ⊙ₗ y.2) : N × N') ⟶ (y.1, d ⊙ₗ d' ⊙ₗ y.2)) =
      (F.map ((𝟙 x.1, (αᵣ x.2 d d').hom) :
        ((x.1, x.2 ⊙ᵣ (d ⊗ d')) : M × M') ⟶ (x.1, (x.2 ⊙ᵣ d) ⊙ᵣ d'))).app y ≫
        (β.balSnd (x.1, x.2 ⊙ᵣ d) d' y).hom ≫ (β.balSnd x d (y.1, d' ⊙ₗ y.2)).hom := by
  rw [balSnd_hom, balSnd_hom, balSnd_hom, balance_comp, ← NatTrans.comp_app_assoc, ← F.map_comp,
    β.balance_tensor (Iso.prod (λ_ (𝟙_ D)) (Iso.refl (d ⊗ d')) :
      ((𝟙_ D, d) : D × D') ⊗ (𝟙_ D, d') ≅ (𝟙_ D, d ⊗ d')) x y]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [← NatTrans.comp_app_assoc, ← F.map_comp]
  congr 1
  · congr 2
    ext
    · change (ρᵣ x.1).inv ≫ x.1 ⊴ᵣ (λ_ (𝟙_ D)).inv ≫ (αᵣ x.1 _ _).hom =
        𝟙 x.1 ≫ (ρᵣ x.1).inv ≫ (ρᵣ x.1).inv ⊵ᵣ 𝟙_ D
      rw [actionRight_leftUnitor_inv, Category.id_comp]
    · change 𝟙 _ ≫ x.2 ⊴ᵣ 𝟙 (d ⊗ d') ≫ (αᵣ x.2 d d').hom =
        (αᵣ x.2 d d').hom ≫ 𝟙 _ ≫ 𝟙 (x.2 ⊙ᵣ d) ⊵ᵣ d'
      rw [MonoidalRightAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft]
      simp
  · congr 3
    ext
    · change (αₗ _ _ y.1).inv ≫ (λ_ (𝟙_ D)).hom ⊵ₗ y.1 ≫ (λₗ y.1).hom ≫ 𝟙 y.1 =
        𝟙_ D ⊴ₗ (λₗ y.1).hom ≫ (λₗ y.1).hom
      rw [Category.comp_id, ← Category.assoc, actionLeft_leftUnitor,
        MonoidalLeftAction.actionUnitIso_hom_naturality]
    · change (αₗ d d' y.2).inv ≫ 𝟙 (d ⊗ d') ⊵ₗ y.2 ≫ 𝟙 _ ≫ (αₗ d d' y.2).hom =
        d ⊴ₗ 𝟙 (d' ⊙ₗ y.2) ≫ 𝟙 _
      rw [MonoidalLeftAction.actionHomRight_id, MonoidalLeftAction.id_actionHomLeft]
      simp

theorem balFst_triangle (x : M × M') (y : N × N') :
    (β.balFst x (𝟙_ D) y).hom ≫ (F.obj x).map (((λₗ y.1).hom, 𝟙 y.2) :
        ((𝟙_ D ⊙ₗ y.1, y.2) : N × N') ⟶ y) =
      (F.map (((ρᵣ x.1).hom, 𝟙 x.2) : ((x.1 ⊙ᵣ 𝟙_ D, x.2) : M × M') ⟶ x)).app y := by
  rw [balFst_hom]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show ((𝟙 (𝟙_ D ⊙ₗ y.1), (λₗ y.2).hom) :
      ((𝟙_ D, 𝟙_ D') : D × D') ⊙ₗ y ⟶ ((𝟙_ D ⊙ₗ y.1, y.2) : N × N')) ≫ ((λₗ y.1).hom, 𝟙 y.2) =
        (λₗ y : 𝟙_ (D × D') ⊙ₗ y ≅ y).hom from
      Prod.ext (Category.id_comp _) (Category.comp_id _)]
  erw [β.triangle]
  rw [← NatTrans.comp_app, ← F.map_comp]
  exact congrArg (fun t => (F.map t).app y)
    (Prod.ext (Category.id_comp _) (Iso.inv_hom_id _))

theorem balSnd_triangle (x : M × M') (y : N × N') :
    (β.balSnd x (𝟙_ D') y).hom ≫ (F.obj x).map ((𝟙 y.1, (λₗ y.2).hom) :
        ((y.1, 𝟙_ D' ⊙ₗ y.2) : N × N') ⟶ y) =
      (F.map ((𝟙 x.1, (ρᵣ x.2).hom) : ((x.1, x.2 ⊙ᵣ 𝟙_ D') : M × M') ⟶ x)).app y := by
  rw [balSnd_hom]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show (((λₗ y.1).hom, 𝟙 (𝟙_ D' ⊙ₗ y.2)) :
      ((𝟙_ D, 𝟙_ D') : D × D') ⊙ₗ y ⟶ ((y.1, 𝟙_ D' ⊙ₗ y.2) : N × N')) ≫ (𝟙 y.1, (λₗ y.2).hom) =
        (λₗ y : 𝟙_ (D × D') ⊙ₗ y ≅ y).hom from
      Prod.ext (Category.comp_id _) (Category.id_comp _)]
  erw [β.triangle]
  rw [← NatTrans.comp_app, ← F.map_comp]
  exact congrArg (fun t => (F.map t).app y)
    (Prod.ext (Iso.inv_hom_id _) (Category.id_comp _))

theorem balFst_naturality_left {x x' : M × M'} (f : x ⟶ x') (d : D) (y : N × N') :
    (F.map ((f.1 ⊵ᵣ d, f.2) : ((x.1 ⊙ᵣ d, x.2) : M × M') ⟶ (x'.1 ⊙ᵣ d, x'.2))).app y ≫
        (β.balFst x' d y).hom =
      (β.balFst x d y).hom ≫ (F.map f).app ((d ⊙ₗ y.1, y.2) : N × N') := by
  rw [balFst_hom, balFst_hom, ← NatTrans.comp_app_assoc, ← F.map_comp, Category.assoc,
    Category.assoc, NatTrans.naturality, ← reassoc_of% β.naturality_left,
    ← NatTrans.comp_app_assoc, ← F.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
      (MonoidalRightAction.actionUnitIso_hom_naturality _)))

theorem balSnd_naturality_left {x x' : M × M'} (f : x ⟶ x') (d : D') (y : N × N') :
    (F.map ((f.1, f.2 ⊵ᵣ d) : ((x.1, x.2 ⊙ᵣ d) : M × M') ⟶ (x'.1, x'.2 ⊙ᵣ d))).app y ≫
        (β.balSnd x' d y).hom =
      (β.balSnd x d y).hom ≫ (F.map f).app ((y.1, d ⊙ₗ y.2) : N × N') := by
  rw [balSnd_hom, balSnd_hom, ← NatTrans.comp_app_assoc, ← F.map_comp, Category.assoc,
    Category.assoc, NatTrans.naturality, ← reassoc_of% β.naturality_left,
    ← NatTrans.comp_app_assoc, ← F.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · exact (Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
      (MonoidalRightAction.actionUnitIso_hom_naturality _)))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem balFst_naturality_middle (x : M × M') {d d' : D} (g : d ⟶ d') (y : N × N') :
    (F.map ((x.1 ⊴ᵣ g, 𝟙 x.2) : ((x.1 ⊙ᵣ d, x.2) : M × M') ⟶ (x.1 ⊙ᵣ d', x.2))).app y ≫
        (β.balFst x d' y).hom =
      (β.balFst x d y).hom ≫
        (F.obj x).map ((g ⊵ₗ y.1, 𝟙 y.2) : ((d ⊙ₗ y.1, y.2) : N × N') ⟶ (d' ⊙ₗ y.1, y.2)) := by
  rw [balFst_hom, balFst_hom, ← NatTrans.comp_app_assoc, ← F.map_comp]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show ((x.1 ⊴ᵣ g, 𝟙 x.2) : ((x.1 ⊙ᵣ d, x.2) : M × M') ⟶ (x.1 ⊙ᵣ d', x.2)) ≫
      ((𝟙 (x.1 ⊙ᵣ d'), (ρᵣ x.2).inv) :
        ((x.1 ⊙ᵣ d', x.2) : M × M') ⟶ x ⊙ᵣ ((d', 𝟙_ D') : D × D')) =
    ((𝟙 (x.1 ⊙ᵣ d), (ρᵣ x.2).inv) : ((x.1 ⊙ᵣ d, x.2) : M × M') ⟶ x ⊙ᵣ ((d, 𝟙_ D') : D × D')) ≫
      x ⊴ᵣ ((g, 𝟙 (𝟙_ D')) : ((d, 𝟙_ D') : D × D') ⟶ (d', 𝟙_ D')) from Prod.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_id _ _).symm))),
    F.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% β.naturality_middle,
    ← Functor.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem balSnd_naturality_middle (x : M × M') {d d' : D'} (g : d ⟶ d') (y : N × N') :
    (F.map ((𝟙 x.1, x.2 ⊴ᵣ g) : ((x.1, x.2 ⊙ᵣ d) : M × M') ⟶ (x.1, x.2 ⊙ᵣ d'))).app y ≫
        (β.balSnd x d' y).hom =
      (β.balSnd x d y).hom ≫
        (F.obj x).map ((𝟙 y.1, g ⊵ₗ y.2) : ((y.1, d ⊙ₗ y.2) : N × N') ⟶ (y.1, d' ⊙ₗ y.2)) := by
  rw [balSnd_hom, balSnd_hom, ← NatTrans.comp_app_assoc, ← F.map_comp]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show ((𝟙 x.1, x.2 ⊴ᵣ g) : ((x.1, x.2 ⊙ᵣ d) : M × M') ⟶ (x.1, x.2 ⊙ᵣ d')) ≫
      (((ρᵣ x.1).inv, 𝟙 (x.2 ⊙ᵣ d')) :
        ((x.1, x.2 ⊙ᵣ d') : M × M') ⟶ x ⊙ᵣ ((𝟙_ D, d') : D × D')) =
    (((ρᵣ x.1).inv, 𝟙 (x.2 ⊙ᵣ d)) : ((x.1, x.2 ⊙ᵣ d) : M × M') ⟶ x ⊙ᵣ ((𝟙_ D, d) : D × D')) ≫
      x ⊴ᵣ ((𝟙 (𝟙_ D), g) : ((𝟙_ D, d) : D × D') ⟶ (𝟙_ D, d')) from Prod.ext
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_id _ _).symm)))
        ((Category.comp_id _).trans (Category.id_comp _).symm),
    F.map_comp, NatTrans.comp_app, Category.assoc, reassoc_of% β.naturality_middle,
    ← Functor.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · exact (congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem balFst_naturality_right (x : M × M') (d : D) {y y' : N × N'} (h : y ⟶ y') :
    (F.obj ((x.1 ⊙ᵣ d, x.2) : M × M')).map h ≫ (β.balFst x d y').hom =
      (β.balFst x d y).hom ≫ (F.obj x).map
        ((d ⊴ₗ h.1, h.2) : ((d ⊙ₗ y.1, y.2) : N × N') ⟶ (d ⊙ₗ y'.1, y'.2)) := by
  rw [balFst_hom, balFst_hom, NatTrans.naturality_assoc, reassoc_of% β.naturality_right,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (MonoidalLeftAction.actionUnitIso_hom_naturality _).symm

theorem balSnd_naturality_right (x : M × M') (d : D') {y y' : N × N'} (h : y ⟶ y') :
    (F.obj ((x.1, x.2 ⊙ᵣ d) : M × M')).map h ≫ (β.balSnd x d y').hom =
      (β.balSnd x d y).hom ≫ (F.obj x).map
        ((h.1, d ⊴ₗ h.2) : ((y.1, d ⊙ₗ y.2) : N × N') ⟶ (y'.1, d ⊙ₗ y'.2)) := by
  rw [balSnd_hom, balSnd_hom, NatTrans.naturality_assoc, reassoc_of% β.naturality_right,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 3
  refine Prod.ext ?_ ?_
  · exact (MonoidalLeftAction.actionUnitIso_hom_naturality _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {β} {F' : M × M' ⥤ N × N' ⥤ L} {β' : Balancing (D × D') F'} (t : F ⟶ F')

/-- A transformation that commutes with a balancing commutes with that over the first category. -/
theorem Commutes.balFst (h : β.Commutes β' fun x y => (t.app x).app y) (x : M × M') (d : D)
    (y : N × N') :
    (β.balFst x d y).hom ≫ (t.app x).app ((d ⊙ₗ y.1, y.2) : N × N') =
      (t.app ((x.1 ⊙ᵣ d, x.2) : M × M')).app y ≫ (β'.balFst x d y).hom := by
  rw [balFst_hom, balFst_hom, Category.assoc, Category.assoc, NatTrans.naturality,
    reassoc_of% (h x (d, 𝟙_ D') y), ← NatTrans.comp_app_assoc, t.naturality,
    NatTrans.comp_app_assoc]

/-- A transformation that commutes with a balancing commutes with that over the second
category. -/
theorem Commutes.balSnd (h : β.Commutes β' fun x y => (t.app x).app y) (x : M × M') (d : D')
    (y : N × N') :
    (β.balSnd x d y).hom ≫ (t.app x).app ((y.1, d ⊙ₗ y.2) : N × N') =
      (t.app ((x.1, x.2 ⊙ᵣ d) : M × M')).app y ≫ (β'.balSnd x d y).hom := by
  rw [balSnd_hom, balSnd_hom, Category.assoc, Category.assoc, NatTrans.naturality,
    reassoc_of% (h x (𝟙_ D, d) y), ← NatTrans.comp_app_assoc, t.naturality,
    NatTrans.comp_app_assoc]

/-- A family that commutes with the balancings over the two categories commutes with that over
their product. -/
theorem commutes_of_balFst_balSnd (φ : ∀ x y, (F.obj x).obj y ⟶ (F'.obj x).obj y)
    (h₁ : ∀ (x : M × M') (d : D) (y : N × N'),
      (β.balFst x d y).hom ≫ φ x (d ⊙ₗ y.1, y.2) = φ (x.1 ⊙ᵣ d, x.2) y ≫ (β'.balFst x d y).hom)
    (h₂ : ∀ (x : M × M') (d : D') (y : N × N'),
      (β.balSnd x d y).hom ≫ φ x (y.1, d ⊙ₗ y.2) = φ (x.1, x.2 ⊙ᵣ d) y ≫ (β'.balSnd x d y).hom) :
    β.Commutes β' φ := by
  intro x c y
  have e₁ := h₁ (x.1, x.2 ⊙ᵣ c.2) c.1 y
  have e₂ := h₂ x c.2 (c.1 ⊙ₗ y.1, y.2)
  rw [β.balance_eq_fst_snd x c.1 c.2 y, β'.balance_eq_fst_snd x c.1 c.2 y]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (β'.balSnd x c.2 (c.1 ⊙ₗ y.1, y.2)).hom) e₁).trans (Category.assoc _ _ _))))

end Balancing

end Canon
