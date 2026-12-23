import Canon.Other.Proofs.Lemmas.Category.Action.Prod
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.UnitCoagreement
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Transport
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.TripleProjection

/-!
# The crossings of triples in the second triangle

Triples from `D`, `C` and `D` act on pairs from `D` and `C` from the right and on pairs from `C`
and `D` from the left, the middle of a triple with either neighbour by multiplication from both
sides. An object of `D` gives triples as either outer entry and, through the pairing, reversing
tensor products, as the middle one; on the pair of units these move past `D` and agree.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u u₁ u₂

section

/-- A unit is exchanged with any object by the unitors. -/
abbrev unitExchange {X : Type u₁} [Category.{v} X] [MonoidalCategory X] (a : X) :
    𝟙_ X ⊗ a ≅ a ⊗ 𝟙_ X :=
  λ_ a ≪≫ (ρ_ a).symm

/-- Passing a unit on the right of a morphism between translates. -/
theorem unit_pass {W : Type u₁} [Category.{v} W] [MonoidalCategory W] {M : Type u₂}
    [Category.{v} M] [MonoidalRightAction W M] {c : M} {a b : W} (g : c ⊙ᵣ a ⟶ c ⊙ᵣ b) :
    g ≫ (ρᵣ c).inv ⊵ᵣ b ≫ (αᵣ c (𝟙_ W) b).inv =
      (ρᵣ c).inv ⊵ᵣ a ≫ (αᵣ c (𝟙_ W) a).inv ≫ c ⊴ᵣ ((λ_ a).hom ≫ (ρ_ a).inv) ≫
        (αᵣ c a (𝟙_ W)).hom ≫ g ⊵ᵣ 𝟙_ W ≫ (αᵣ c b (𝟙_ W)).inv ≫
          c ⊴ᵣ ((ρ_ b).hom ≫ (λ_ b).inv) := by
  have e₁ : ∀ w : W, (ρᵣ c).inv ⊵ᵣ w ≫ (αᵣ c (𝟙_ W) w).inv = c ⊴ᵣ (λ_ w).inv := fun w ↦ by
    rw [← cancel_mono (c ⊴ᵣ (λ_ w).hom), MonoidalRightAction.actionHomRight_inv_hom,
      MonoidalRightAction.actionHom_leftUnitor]
    simp
  have e₂ : ∀ w : W, c ⊴ᵣ (ρ_ w).inv ≫ (αᵣ c w (𝟙_ W)).hom = (ρᵣ (c ⊙ᵣ w)).inv := fun w ↦ by
    rw [← cancel_epi (c ⊴ᵣ (ρ_ w).hom), MonoidalRightAction.actionHomRight_hom_inv_assoc,
      MonoidalRightAction.actionHom_rightUnitor]
    simp
  have e₃ : ∀ w : W, (αᵣ c w (𝟙_ W)).inv ≫ c ⊴ᵣ (ρ_ w).hom = (ρᵣ (c ⊙ᵣ w)).hom := fun w ↦ by
    rw [MonoidalRightAction.actionHom_rightUnitor, Iso.inv_hom_id_assoc]
  simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (e₁ a), e₁ b, MonoidalRightAction.actionHomRight_inv_hom_assoc,
    reassoc_of% (e₂ a), reassoc_of% (e₃ b),
    ← reassoc_of% (MonoidalRightAction.actionUnitIso_hom_naturality (C := W) g),
    Iso.inv_hom_id_assoc]

/-- Passing a unit on the left of a morphism between translates. -/
theorem unit_pass_left {W : Type u₁} [Category.{v} W] [MonoidalCategory W] {M : Type u₂}
    [Category.{v} M] [MonoidalLeftAction W M] {c : M} {a b : W} (g : a ⊙ₗ c ⟶ b ⊙ₗ c) :
    g ≫ b ⊴ₗ (λₗ c).inv ≫ (αₗ b (𝟙_ W) c).inv =
      a ⊴ₗ (λₗ c).inv ≫ (αₗ a (𝟙_ W) c).inv ≫ ((ρ_ a).hom ≫ (λ_ a).inv) ⊵ₗ c ≫
        (αₗ (𝟙_ W) a c).hom ≫ 𝟙_ W ⊴ₗ g ≫ (αₗ (𝟙_ W) b c).inv ≫
          ((λ_ b).hom ≫ (ρ_ b).inv) ⊵ₗ c := by
  have e₁ : ∀ w : W, w ⊴ₗ (λₗ c).inv ≫ (αₗ w (𝟙_ W) c).inv = (ρ_ w).inv ⊵ₗ c := fun w ↦ by
    rw [← cancel_mono ((ρ_ w).hom ⊵ₗ c), MonoidalLeftAction.inv_hom_actionHomLeft,
      MonoidalLeftAction.rightUnitor_actionHom]
    simp
  have e₂ : ∀ w : W, (λ_ w).inv ⊵ₗ c ≫ (αₗ (𝟙_ W) w c).hom = (λₗ (w ⊙ₗ c)).inv := fun w ↦ by
    rw [← cancel_epi ((λ_ w).hom ⊵ₗ c), MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
      MonoidalLeftAction.leftUnitor_actionHom]
    simp
  have e₃ : ∀ w : W, (αₗ (𝟙_ W) w c).inv ≫ (λ_ w).hom ⊵ₗ c = (λₗ (w ⊙ₗ c)).hom := fun w ↦ by
    rw [MonoidalLeftAction.leftUnitor_actionHom, Iso.inv_hom_id_assoc]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% (e₁ a), e₁ b, MonoidalLeftAction.inv_hom_actionHomLeft_assoc,
    reassoc_of% (e₂ a), reassoc_of% (e₃ b),
    ← reassoc_of% (MonoidalLeftAction.actionUnitIso_hom_naturality (C := W) g),
    Iso.inv_hom_id_assoc]

end

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

attribute [local instance] endofunctorMonoidalCategory

namespace CentralAlgebra.MopPairing

variable {C : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)

/-- An object of `D` as the first entry of a triple. -/
abbrev tripleFst : D.carrier ⥤ D.carrier × (C.carrier × D.carrier) :=
  inclLeft D.carrier (C.carrier × D.carrier)

/-- An object of `D` as the last entry of a triple. -/
abbrev tripleSnd : D.carrier ⥤ D.carrier × (C.carrier × D.carrier) :=
  inclRight C.carrier D.carrier ⋙ inclRight D.carrier (C.carrier × D.carrier)

/-- An object of `D` as the middle entry of a triple, through the pairing. -/
abbrev tripleMid : D.carrier ⥤ D.carrier × (C.carrier × D.carrier) :=
  (h.functor ⋙ unmopFunctor C.carrier) ⋙ inclLeft C.carrier D.carrier ⋙
    inclRight D.carrier (C.carrier × D.carrier)

/-- The three embeddings of `D` into triples, with the commutations of their values. -/
@[simps fst snd mid]
def tripleFrame : CrossingFrame D.carrier (D.carrier × (C.carrier × D.carrier)) where
  fst := tripleFst
  snd := tripleSnd
  mid := h.tripleMid
  midMul x y := Iso.prod (λ_ (𝟙_ D.carrier)) (Iso.prod (h.imageMul x y) (λ_ (𝟙_ D.carrier)))
  fstSnd x y := Iso.prod (unitExchange x).symm (Iso.prod (Iso.refl _) (unitExchange y))
  fstMid x y := Iso.prod (unitExchange x).symm
    (Iso.prod (unitExchange (h.image y)) (Iso.refl _))
  sndMid y x := Iso.prod (Iso.refl _) (Iso.prod (unitExchange (h.image x)) (unitExchange y).symm)

omit h in
theorem tripleFst_δ (x y : D.carrier) : δ (tripleFst (C := C) (D := D)) x y =
    𝟙 (x ⊗ y) ×ₘ ((λ_ (𝟙_ C.carrier)).inv ×ₘ (λ_ (𝟙_ D.carrier)).inv) :=
  Prod.ext (by simp) (by simp; rfl)

omit h in
theorem tripleSnd_δ (x y : D.carrier) : δ (tripleSnd (C := C) (D := D)) x y =
    (λ_ (𝟙_ D.carrier)).inv ×ₘ ((λ_ (𝟙_ C.carrier)).inv ×ₘ 𝟙 (x ⊗ y)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
    exact Category.id_comp _
  · simp
    rfl
  · simp

/-- `D` acts on pairs from `D` and `C` by multiplying the first entry. -/
@[instance_reducible]
noncomputable def pairsLeftAction : MonoidalLeftAction D.carrier (D.carrier × C.carrier) :=
  letI := MonoidalCategory.selfLeftAction D.carrier
  fstFactorLeftAction D.carrier D.carrier C.carrier

/-- Triples act on pairs from `D` and `C`. -/
@[instance_reducible]
noncomputable def pairsRightAction :
    MonoidalRightAction (D.carrier × (C.carrier × D.carrier)) (D.carrier × C.carrier) :=
  letI := MonoidalCategory.selRightfAction D.carrier
  letI := h.pairRightAction
  prodRightAction D.carrier (C.carrier × D.carrier)

attribute [local instance] pairsLeftAction

/-- The two actions on pairs from `D` and `C` commute. -/
noncomputable def pairsMiddle (x : D.carrier) (c : D.carrier × C.carrier)
    (q : D.carrier × (C.carrier × D.carrier)) :
    letI := h.pairsRightAction
    (x ⊙ₗ c) ⊙ᵣ q ≅ x ⊙ₗ (c ⊙ᵣ q) :=
  letI := h.pairsRightAction
  Iso.prod (α_ x c.1 q.1) (Iso.refl _)

/-- The pair of units is moved past `D` and the two agreements hold on it. -/
noncomputable def unitPairLeft :
    letI := h.pairsRightAction
    h.tripleFrame.Left h.pairsMiddle ((𝟙_ D.carrier, 𝟙_ C.carrier) : D.carrier × C.carrier) :=
  letI := h.pairsRightAction
  letI := h.pairRightAction
  { move := fun x ↦ Iso.prod (ρ_ x ≪≫ (λ_ x).symm)
      (MonoidalRightAction.actionUnitIso (C := C.carrier × D.carrier) (𝟙_ C.carrier)).symm
    move_natural := fun {x y} g ↦ Prod.ext
      (by
        change g ▷ 𝟙_ D.carrier ≫ (ρ_ y).hom ≫ (λ_ y).inv =
          ((ρ_ x).hom ≫ (λ_ x).inv) ≫ 𝟙_ D.carrier ◁ g
        simp)
      (by
        change 𝟙 (𝟙_ C.carrier) ≫ (MonoidalRightAction.actionUnitIso (C := C.carrier × D.carrier)
            (𝟙_ C.carrier)).inv =
          (MonoidalRightAction.actionUnitIso (C := C.carrier × D.carrier) (𝟙_ C.carrier)).inv ≫
            𝟙_ C.carrier ⊴ᵣ (𝟙 (𝟙_ (C.carrier × D.carrier)))
        simp)
    move_tensor := fun x y ↦ by
      rw [show δ h.tripleFrame.fst x y = _ from tripleFst_δ (C := C) x y]
      refine Prod.ext ?_ ?_
      · change ((ρ_ (x ⊗ y)).hom ≫ (λ_ (x ⊗ y)).inv) ≫ 𝟙_ D.carrier ◁ 𝟙 (x ⊗ y) ≫
            (α_ (𝟙_ D.carrier) x y).inv =
          (α_ x y (𝟙_ D.carrier)).hom ≫ x ◁ ((ρ_ y).hom ≫ (λ_ y).inv) ≫
            (α_ x (𝟙_ D.carrier) y).inv ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ▷ y
        simp only [MonoidalCategory.whiskerLeft_id]
        monoidal
      · change (MonoidalRightAction.actionUnitIso (C := C.carrier × D.carrier)
            (𝟙_ C.carrier)).inv ≫ 𝟙_ C.carrier ⊴ᵣ (λ_ (𝟙_ (C.carrier × D.carrier))).inv ≫
              (αᵣ (𝟙_ C.carrier) (𝟙_ (C.carrier × D.carrier)) (𝟙_ (C.carrier × D.carrier))).hom =
          𝟙 (𝟙_ C.carrier) ≫ (MonoidalRightAction.actionUnitIso (C := C.carrier × D.carrier)
              (𝟙_ C.carrier)).inv ≫ 𝟙 _ ≫ (MonoidalRightAction.actionUnitIso
                (C := C.carrier × D.carrier) (𝟙_ C.carrier)).inv ⊵ᵣ 𝟙_ (C.carrier × D.carrier)
        simp only [Category.id_comp]
        refine congrArg (_ ≫ ·) ?_
        rw [← cancel_epi (𝟙_ C.carrier ⊴ᵣ (λ_ (𝟙_ (C.carrier × D.carrier))).hom),
          MonoidalRightAction.actionHomRight_hom_inv_assoc,
          MonoidalRightAction.actionHom_leftUnitor, Category.assoc,
          MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
    agree := fun x ↦ Iso.prod (Iso.refl _) (h.unitAgree x)
    agree_natural := fun {x y} g ↦ Prod.ext
      (by
        change 𝟙_ D.carrier ◁ 𝟙 (𝟙_ D.carrier) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙_ D.carrier ◁ 𝟙 (𝟙_ D.carrier)
        simp)
      (by
        change ((h.functor.map g).unmop ▷ 𝟙_ C.carrier ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫
            (h.unitAgree y).hom = (h.unitAgree x).hom ≫
          ((h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ 𝟙_ C.carrier ⊗ₘ (h.functor.map g).unmop)
        have nat : ((h.functor.map (𝟙 (𝟙_ D.carrier))).unmop ▷ 𝟙_ C.carrier ⊗ₘ
            (h.functor.map g).unmop) ≫ (h.fstTranslate (𝟙_ C.carrier) (h.image y)).hom =
              (h.fstTranslate (𝟙_ C.carrier) (h.image x)).hom ≫
                𝟙_ C.carrier ◁ (h.functor.map g).unmop := by
          rw [fstTranslate_hom, fstTranslate_hom, ← whisker_exchange]
          simp [tensorHom_def]
        rw [← cancel_mono (h.fstTranslate (𝟙_ C.carrier) (h.image y)).hom, Category.assoc,
          Category.assoc, nat]
        simp [unitAgree, tensorHom_def])
    agree_tensor := fun x y ↦ by
      rw [show δ h.tripleFrame.snd x y = _ from tripleSnd_δ (C := C) x y]
      refine Prod.ext ?_ ?_
      · change 𝟙 _ = 𝟙_ D.carrier ◁ (λ_ (𝟙_ D.carrier)).inv ≫ (α_ _ _ _).inv ≫ 𝟙 _ ▷ 𝟙_ D.carrier ≫
          (α_ _ _ _).hom ≫ 𝟙_ D.carrier ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ 𝟙 _ ▷ 𝟙_ D.carrier ≫
            (α_ _ _ _).hom ≫ 𝟙_ D.carrier ◁ (λ_ (𝟙_ D.carrier)).hom
        simp
      · change (h.unitAgree (x ⊗ y)).hom =
          ((h.functor.map (𝟙 (x ⊗ y))).unmop ▷ 𝟙_ C.carrier ⊗ₘ (λ_ (𝟙_ C.carrier)).inv) ≫
            (αᵣ (𝟙_ C.carrier) ((𝟙_ C.carrier, x) : C.carrier × D.carrier)
              (𝟙_ C.carrier, y)).hom ≫
              (h.image y ◁ (h.unitAgree x).hom) ▷ 𝟙_ C.carrier ≫
                (αᵣ (𝟙_ C.carrier) ((h.image x, 𝟙_ D.carrier) : C.carrier × D.carrier)
                  (𝟙_ C.carrier, y)).inv ≫
                  ((h.functor.map ((λ_ y).hom ≫ (ρ_ y).inv)).unmop ▷ 𝟙_ C.carrier ⊗ₘ
                      ((ρ_ (h.image x)).hom ≫ (λ_ (h.image x)).inv)) ≫
                    (αᵣ (𝟙_ C.carrier) ((𝟙_ C.carrier, y) : C.carrier × D.carrier)
                      (h.image x, 𝟙_ D.carrier)).hom ≫
                      (h.image (𝟙_ D.carrier) ◁ (h.unitAgree y).hom) ▷ h.image x ≫
                        (αᵣ (𝟙_ C.carrier) ((h.image y, 𝟙_ D.carrier) : C.carrier × D.carrier)
                          (h.image x, 𝟙_ D.carrier)).inv ≫
                          ((h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop ▷ 𝟙_ C.carrier ⊗ₘ
                            (h.imageMul x y).hom)
        simp only [Iso.ext (h.pairRightAction_assoc _ _ _)]
        rw [h.unitAgree_tensor, Functor.map_comp, unmop_comp]
        simp
    move_agree := fun x y ↦ Prod.ext
      (by
        change x ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ▷ 𝟙_ D.carrier ≫
            (α_ _ _ _).hom =
          (α_ _ _ _).inv ≫ ((ρ_ x).hom ≫ (λ_ x).inv) ▷ 𝟙_ D.carrier ≫ (α_ _ _ _).hom ≫
            𝟙_ D.carrier ◁ ((ρ_ x).hom ≫ (λ_ x).inv) ≫ (α_ _ _ _).inv ≫ 𝟙 _ ▷ x ≫
              (α_ _ _ _).hom ≫ 𝟙_ D.carrier ◁ ((λ_ x).hom ≫ (ρ_ x).inv)
        simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
        monoidal)
      (by
        change (h.unitAgree y).hom ≫ 𝟙 _ ≫
            (MonoidalRightAction.actionUnitIso (C := C.carrier × D.carrier)
              (𝟙_ C.carrier)).inv ⊵ᵣ ((h.image y, 𝟙_ D.carrier) : C.carrier × D.carrier) ≫
              (αᵣ (𝟙_ C.carrier) (𝟙_ (C.carrier × D.carrier)) (h.image y, 𝟙_ D.carrier)).inv =
          𝟙 _ ≫ (MonoidalRightAction.actionUnitIso (C := C.carrier × D.carrier)
              (𝟙_ C.carrier)).inv ⊵ᵣ ((𝟙_ C.carrier, y) : C.carrier × D.carrier) ≫
              (αᵣ (𝟙_ C.carrier) (𝟙_ (C.carrier × D.carrier)) (𝟙_ C.carrier, y)).inv ≫
                𝟙_ C.carrier ⊴ᵣ (𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ×ₘ
                  ((λ_ y).hom ≫ (ρ_ y).inv)) ≫
                  (αᵣ (𝟙_ C.carrier) ((𝟙_ C.carrier, y) : C.carrier × D.carrier)
                    (𝟙_ (C.carrier × D.carrier))).hom ≫
                    (h.unitAgree y).hom ⊵ᵣ 𝟙_ (C.carrier × D.carrier) ≫
                      (αᵣ (𝟙_ C.carrier) ((h.image y, 𝟙_ D.carrier) : C.carrier × D.carrier)
                        (𝟙_ (C.carrier × D.carrier))).inv ≫
                        𝟙_ C.carrier ⊴ᵣ (((ρ_ (h.image y)).hom ≫ (λ_ (h.image y)).inv) ×ₘ
                          𝟙 (𝟙_ D.carrier ⊗ 𝟙_ D.carrier))
        have e₁ : (𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ×ₘ ((λ_ y).hom ≫ (ρ_ y).inv) :
            𝟙_ (C.carrier × D.carrier) ⊗ (𝟙_ C.carrier, y) ⟶ _) =
            (λ_ ((𝟙_ C.carrier, y) : C.carrier × D.carrier)).hom ≫
              (ρ_ ((𝟙_ C.carrier, y) : C.carrier × D.carrier)).inv :=
          Prod.ext (by simp [unitors_equal]) (by simp)
        have e₂ : (((ρ_ (h.image y)).hom ≫ (λ_ (h.image y)).inv) ×ₘ
            𝟙 (𝟙_ D.carrier ⊗ 𝟙_ D.carrier) :
              (h.image y, 𝟙_ D.carrier) ⊗ 𝟙_ (C.carrier × D.carrier) ⟶ _) =
            (ρ_ ((h.image y, 𝟙_ D.carrier) : C.carrier × D.carrier)).hom ≫
              (λ_ ((h.image y, 𝟙_ D.carrier) : C.carrier × D.carrier)).inv :=
          Prod.ext (by simp) (by simp [← unitors_equal])
        rw [Category.id_comp, Category.id_comp, e₁, e₂]
        exact unit_pass (W := C.carrier × D.carrier) (c := 𝟙_ C.carrier) (a := (𝟙_ C.carrier, y))
          (b := (h.image y, 𝟙_ D.carrier)) (h.unitAgree y).hom) }

/-- `D` acts on pairs from `C` and `D` by multiplying the second entry. -/
@[instance_reducible]
noncomputable def copairsRightAction : MonoidalRightAction D.carrier (C.carrier × D.carrier) :=
  letI := MonoidalCategory.selRightfAction D.carrier
  sndFactorRightAction D.carrier C.carrier D.carrier

/-- Regrouped triples act on pairs from `C` and `D`. -/
@[instance_reducible]
noncomputable def copairsGroupedAction :
    MonoidalLeftAction ((D.carrier × C.carrier) × D.carrier) (C.carrier × D.carrier) :=
  letI := MonoidalCategory.selfLeftAction D.carrier
  letI := h.copairLeftAction
  prodLeftAction (D.carrier × C.carrier) D.carrier C.carrier D.carrier

/-- Triples act on pairs from `C` and `D`. -/
@[instance_reducible]
noncomputable def copairsLeftAction :
    MonoidalLeftAction (D.carrier × (C.carrier × D.carrier)) (C.carrier × D.carrier) :=
  letI := h.copairsGroupedAction
  restrictLeftAction (prodLeftBracket D.carrier C.carrier D.carrier) _

attribute [local instance] copairsRightAction

/-- Associativity of the action of triples, in the regrouped form. -/
theorem copairsLeftAction_assoc (p q : D.carrier × (C.carrier × D.carrier))
    (m : C.carrier × D.carrier) :
    letI := h.copairsLeftAction
    letI := h.copairLeftAction
    αₗ p q m = Iso.prod (αₗ ((p.1, p.2.1) : D.carrier × C.carrier) (q.1, q.2.1) m.1)
      (α_ p.2.2 q.2.2 m.2) := by
  let _ := h.copairsGroupedAction
  refine Iso.ext ?_
  change 𝟙 ((prodLeftBracket D.carrier C.carrier D.carrier).obj (p ⊗ q)) ⊵ₗ m ≫ _ = _
  exact (congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ _)).trans (Category.id_comp _)

/-- The two actions on pairs from `C` and `D` commute. -/
noncomputable def copairsMiddle (q : D.carrier × (C.carrier × D.carrier))
    (m : C.carrier × D.carrier) (y : D.carrier) :
    letI := h.copairsLeftAction
    (q ⊙ₗ m) ⊙ᵣ y ≅ q ⊙ₗ (m ⊙ᵣ y) :=
  letI := h.copairsLeftAction
  Iso.prod (Iso.refl _) (α_ q.2.2 m.2 y)

/-- The pair of units is moved past `D` from the other side and the two agreements hold on it. -/
noncomputable def unitPairRight :
    letI := h.copairsLeftAction
    h.tripleFrame.Right h.copairsMiddle
      ((𝟙_ C.carrier, 𝟙_ D.carrier) : C.carrier × D.carrier) :=
  letI := h.copairsLeftAction
  letI := h.copairLeftAction
  { move := fun x ↦ Iso.prod
      (MonoidalLeftAction.actionUnitIso (C := D.carrier × C.carrier) (𝟙_ C.carrier))
      (ρ_ x ≪≫ (λ_ x).symm)
    move_natural := fun {x y} g ↦ Prod.ext
      (by
        change (𝟙 (𝟙_ (D.carrier × C.carrier))) ⊵ₗ 𝟙_ C.carrier ≫
            (MonoidalLeftAction.actionUnitIso (C := D.carrier × C.carrier) (𝟙_ C.carrier)).hom =
          (MonoidalLeftAction.actionUnitIso (C := D.carrier × C.carrier) (𝟙_ C.carrier)).hom ≫
            𝟙 (𝟙_ C.carrier)
        simp)
      (by
        change g ▷ 𝟙_ D.carrier ≫ (ρ_ y).hom ≫ (λ_ y).inv =
          ((ρ_ x).hom ≫ (λ_ x).inv) ≫ 𝟙_ D.carrier ◁ g
        simp)
    move_tensor := fun x y ↦ by
      rw [show δ h.tripleFrame.snd x y = _ from tripleSnd_δ (C := C) x y,
        h.copairsLeftAction_assoc]
      refine Prod.ext ?_ ?_
      · change (MonoidalLeftAction.actionUnitIso (C := D.carrier × C.carrier)
            (𝟙_ C.carrier)).hom ≫ 𝟙 (𝟙_ C.carrier) =
          (λ_ (𝟙_ (D.carrier × C.carrier))).inv ⊵ₗ 𝟙_ C.carrier ≫
            (αₗ (𝟙_ (D.carrier × C.carrier)) (𝟙_ (D.carrier × C.carrier)) (𝟙_ C.carrier)).hom ≫
              𝟙_ (D.carrier × C.carrier) ⊴ₗ (MonoidalLeftAction.actionUnitIso
                (C := D.carrier × C.carrier) (𝟙_ C.carrier)).hom ≫ 𝟙 _ ≫
                (MonoidalLeftAction.actionUnitIso (C := D.carrier × C.carrier)
                  (𝟙_ C.carrier)).hom
        rw [Category.id_comp, Category.comp_id,
          ← MonoidalLeftAction.actionUnitIso_hom_naturality,
          ← cancel_epi ((λ_ (𝟙_ (D.carrier × C.carrier))).hom ⊵ₗ 𝟙_ C.carrier),
          MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
          MonoidalLeftAction.leftUnitor_actionHom]
        simp
      · change ((ρ_ (x ⊗ y)).hom ≫ (λ_ (x ⊗ y)).inv) ≫ (α_ (𝟙_ D.carrier) x y).inv =
          𝟙 (x ⊗ y) ▷ 𝟙_ D.carrier ≫ (α_ x y (𝟙_ D.carrier)).hom ≫
            x ◁ ((ρ_ y).hom ≫ (λ_ y).inv) ≫ (α_ x (𝟙_ D.carrier) y).inv ≫
              ((ρ_ x).hom ≫ (λ_ x).inv) ▷ y
        simp only [MonoidalCategory.id_whiskerRight]
        monoidal
    agree := fun x ↦ Iso.prod (h.unitCoagree x) (Iso.refl _)
    agree_natural := fun {x y} g ↦ Prod.ext
      (by
        change (𝟙 (𝟙_ C.carrier) ▷ 𝟙_ C.carrier ⊗ₘ (h.functor.map g).unmop) ≫
            (h.unitCoagree y).hom = (h.unitCoagree x).hom ≫
          ((h.functor.map g).unmop ▷ 𝟙_ C.carrier ⊗ₘ (h.functor.map (𝟙 (𝟙_ D.carrier))).unmop)
        have nat : ((h.functor.map g).unmop ▷ 𝟙_ C.carrier ⊗ₘ
            (h.functor.map (𝟙 (𝟙_ D.carrier))).unmop) ≫
              (h.sndTranslate (h.image y) (𝟙_ C.carrier)).hom =
              (h.sndTranslate (h.image x) (𝟙_ C.carrier)).hom ≫
                (h.functor.map g).unmop ▷ 𝟙_ C.carrier := by
          rw [sndTranslate_hom, sndTranslate_hom, CategoryTheory.Functor.map_id, unmop_id,
            tensorHom_id, ← whisker_exchange_assoc, Category.assoc]
          exact congrArg (_ ≫ ·)
            (MonoidalCategory.rightUnitor_naturality ((h.functor.map g).unmop ▷ 𝟙_ C.carrier))
        rw [← cancel_mono (h.sndTranslate (h.image y) (𝟙_ C.carrier)).hom, Category.assoc,
          Category.assoc, nat]
        simp [unitCoagree, tensorHom_def])
      (by
        change 𝟙 (𝟙_ D.carrier) ▷ 𝟙_ D.carrier ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (𝟙_ D.carrier) ▷ 𝟙_ D.carrier
        simp)
    agree_tensor := fun x y ↦ by
      rw [show δ h.tripleFrame.fst x y = _ from tripleFst_δ (C := C) x y]
      simp only [h.copairsLeftAction_assoc]
      refine Prod.ext ?_ ?_
      · change (h.unitCoagree (x ⊗ y)).hom =
          ((λ_ (𝟙_ C.carrier)).inv ▷ 𝟙_ C.carrier ⊗ₘ (h.functor.map (𝟙 (x ⊗ y))).unmop) ≫
            (αₗ ((x, 𝟙_ C.carrier) : D.carrier × C.carrier) (y, 𝟙_ C.carrier)
              (𝟙_ C.carrier)).hom ≫
              (𝟙_ C.carrier ◁ (h.unitCoagree y).hom) ▷ h.image x ≫
                (αₗ ((x, 𝟙_ C.carrier) : D.carrier × C.carrier) (𝟙_ D.carrier, h.image y)
                  (𝟙_ C.carrier)).inv ≫
                  (((λ_ (h.image y)).hom ≫ (ρ_ (h.image y)).inv) ▷ 𝟙_ C.carrier ⊗ₘ
                      (h.functor.map ((ρ_ x).hom ≫ (λ_ x).inv)).unmop) ≫
                    (αₗ ((𝟙_ D.carrier, h.image y) : D.carrier × C.carrier) (x, 𝟙_ C.carrier)
                      (𝟙_ C.carrier)).hom ≫
                      (h.image y ◁ (h.unitCoagree x).hom) ▷ h.image (𝟙_ D.carrier) ≫
                        (αₗ ((𝟙_ D.carrier, h.image y) : D.carrier × C.carrier)
                          (𝟙_ D.carrier, h.image x) (𝟙_ C.carrier)).inv ≫
                          ((h.imageMul x y).hom ▷ 𝟙_ C.carrier ⊗ₘ
                            (h.functor.map (λ_ (𝟙_ D.carrier)).hom).unmop)
        simp only [Iso.ext (h.copairLeftAction_assoc _ _ _)]
        rw [h.unitCoagree_tensor, Functor.map_comp, unmop_comp]
        simp
      · change 𝟙 _ = (λ_ (𝟙_ D.carrier)).inv ▷ 𝟙_ D.carrier ≫ (α_ _ _ _).hom ≫
          𝟙_ D.carrier ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ 𝟙 _ ▷ 𝟙_ D.carrier ≫ (α_ _ _ _).hom ≫
            𝟙_ D.carrier ◁ 𝟙 _ ≫ (α_ _ _ _).inv ≫ (λ_ (𝟙_ D.carrier)).hom ▷ 𝟙_ D.carrier
        simp
    move_agree := fun x y ↦ by
      simp only [h.copairsLeftAction_assoc]
      refine Prod.ext ?_ ?_
      · change (h.unitCoagree x).hom ≫ 𝟙 _ ≫
            ((𝟙_ D.carrier, h.image x) : D.carrier × C.carrier) ⊴ₗ
              (MonoidalLeftAction.actionUnitIso (C := D.carrier × C.carrier)
                (𝟙_ C.carrier)).inv ≫
              (αₗ ((𝟙_ D.carrier, h.image x) : D.carrier × C.carrier)
                (𝟙_ (D.carrier × C.carrier)) (𝟙_ C.carrier)).inv =
          𝟙 _ ≫ ((x, 𝟙_ C.carrier) : D.carrier × C.carrier) ⊴ₗ
              (MonoidalLeftAction.actionUnitIso (C := D.carrier × C.carrier)
                (𝟙_ C.carrier)).inv ≫
            (αₗ ((x, 𝟙_ C.carrier) : D.carrier × C.carrier)
              (𝟙_ (D.carrier × C.carrier)) (𝟙_ C.carrier)).inv ≫
              (((ρ_ x).hom ≫ (λ_ x).inv) ×ₘ 𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)) ⊵ₗ 𝟙_ C.carrier ≫
                (αₗ (𝟙_ (D.carrier × C.carrier)) ((x, 𝟙_ C.carrier) : D.carrier × C.carrier)
                  (𝟙_ C.carrier)).hom ≫
                  𝟙_ (D.carrier × C.carrier) ⊴ₗ (h.unitCoagree x).hom ≫
                    (αₗ (𝟙_ (D.carrier × C.carrier))
                      ((𝟙_ D.carrier, h.image x) : D.carrier × C.carrier) (𝟙_ C.carrier)).inv ≫
                      ((𝟙 (𝟙_ D.carrier ⊗ 𝟙_ D.carrier)) ×ₘ
                        ((λ_ (h.image x)).hom ≫ (ρ_ (h.image x)).inv)) ⊵ₗ 𝟙_ C.carrier
        have e₁ : (((ρ_ x).hom ≫ (λ_ x).inv) ×ₘ 𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) :
            (x, 𝟙_ C.carrier) ⊗ 𝟙_ (D.carrier × C.carrier) ⟶ _) =
            (ρ_ ((x, 𝟙_ C.carrier) : D.carrier × C.carrier)).hom ≫
              (λ_ ((x, 𝟙_ C.carrier) : D.carrier × C.carrier)).inv :=
          Prod.ext (by simp) (by simp [← unitors_equal])
        have e₂ : ((𝟙 (𝟙_ D.carrier ⊗ 𝟙_ D.carrier)) ×ₘ
            ((λ_ (h.image x)).hom ≫ (ρ_ (h.image x)).inv) :
              𝟙_ (D.carrier × C.carrier) ⊗ (𝟙_ D.carrier, h.image x) ⟶ _) =
            (λ_ ((𝟙_ D.carrier, h.image x) : D.carrier × C.carrier)).hom ≫
              (ρ_ ((𝟙_ D.carrier, h.image x) : D.carrier × C.carrier)).inv :=
          Prod.ext (by simp [unitors_equal]) (by simp)
        rw [Category.id_comp, Category.id_comp, e₁, e₂]
        exact unit_pass_left (W := D.carrier × C.carrier) (c := 𝟙_ C.carrier)
          (a := (x, 𝟙_ C.carrier)) (b := (𝟙_ D.carrier, h.image x)) (h.unitCoagree x).hom
      · change 𝟙 _ ▷ y ≫ (α_ _ _ _).hom ≫ 𝟙_ D.carrier ◁ ((λ_ y).hom ≫ (ρ_ y).inv) ≫
            (α_ _ _ _).inv =
          (α_ _ _ _).hom ≫ 𝟙_ D.carrier ◁ ((λ_ y).hom ≫ (ρ_ y).inv) ≫ (α_ _ _ _).inv ≫
            ((λ_ y).hom ≫ (ρ_ y).inv) ▷ 𝟙_ D.carrier ≫ (α_ _ _ _).hom ≫ y ◁ 𝟙 _ ≫
              (α_ _ _ _).inv ≫ ((ρ_ y).hom ≫ (λ_ y).inv) ▷ 𝟙_ D.carrier
        simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight]
        monoidal }

end CentralAlgebra.MopPairing

end Canon
