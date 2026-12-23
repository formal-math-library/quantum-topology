import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.InternalEnd

/-!
# Separability of the internal endomorphism monad

A section of the multiplication of the internal endomorphism algebra that is a map of bimodules
gives, for every right module category, a natural section of the counit of the free algebra
adjunction of the internal endomorphism monad.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace Canon.InternalEnd

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction A N] {g : N} {U : N ⥤ A}
  (adj : MonoidalLeftAction.actionRight A g ⊣ U)
  (M : Type u₃) [Category.{v₃} M] [MonoidalRightAction A M]
  {s : U.obj g ⟶ U.obj g ⊗ U.obj g}
  (hl : act adj g ≫ s = U.obj g ◁ s ≫ (α_ _ _ _).inv ≫ act adj g ▷ U.obj g)
  (hr : act adj g ≫ s = s ▷ U.obj g ≫ (α_ _ _ _).hom ≫ U.obj g ◁ act adj g)
  (hs : s ≫ act adj g = 𝟙 _)

include hl in
lemma casimir_left :
    (ρ_ (U.obj g)).inv ≫ U.obj g ◁ (one adj ≫ s) ≫ (α_ _ _ _).inv ≫ act adj g ▷ U.obj g = s := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hl, reassoc_of% (act_one adj g),
    Iso.inv_hom_id_assoc]

include hr in
lemma casimir_right :
    (λ_ (U.obj g)).inv ≫ (one adj ≫ s) ▷ U.obj g ≫ (α_ _ _ _).hom ≫ U.obj g ◁ act adj g = s := by
  rw [comp_whiskerRight, Category.assoc, ← hr, reassoc_of% (one_act adj), Iso.inv_hom_id_assoc]

variable {M}

/-- The candidate section at an object with an action of the algebra. -/
def sectionMap (e : 𝟙_ A ⟶ U.obj g ⊗ U.obj g) {m : M} (a : m ⊙ᵣ U.obj g ⟶ m) :
    m ⟶ m ⊙ᵣ U.obj g :=
  (ρᵣ m).inv ≫ m ⊴ᵣ e ≫ (αᵣ m (U.obj g) (U.obj g)).hom ≫ a ⊵ᵣ U.obj g

omit [MonoidalLeftAction A N] in
lemma sectionMap_naturality (e : 𝟙_ A ⟶ U.obj g ⊗ U.obj g) {m m' : M}
    {a : m ⊙ᵣ U.obj g ⟶ m} {a' : m' ⊙ᵣ U.obj g ⟶ m'} (f : m ⟶ m')
    (h : f ⊵ᵣ U.obj g ≫ a' = a ≫ f) :
    f ≫ sectionMap e a' = sectionMap e a ≫ f ⊵ᵣ U.obj g := by
  simp only [sectionMap, Category.assoc]
  rw [← MonoidalRightAction.actionUnitIso_inv_naturality_assoc,
    ← MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, h, MonoidalRightAction.comp_actionHomLeft]

lemma actionUnitIso_inv_action (m : M) (R : A) :
    (ρᵣ (m ⊙ᵣ R)).inv = m ⊴ᵣ (ρ_ R).inv ≫ (αᵣ m R (𝟙_ A)).hom := by
  rw [← cancel_mono (ρᵣ (m ⊙ᵣ R)).hom, Iso.inv_hom_id, Category.assoc,
    ← MonoidalRightAction.actionHom_rightUnitor, ← MonoidalRightAction.actionHomRight_comp,
    Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id]

lemma actionUnitIso_inv_actionHomLeft (m : M) (R : A) :
    (ρᵣ m).inv ⊵ᵣ R = m ⊴ᵣ (λ_ R).inv ≫ (αᵣ m (𝟙_ A) R).hom := by
  rw [← cancel_mono ((ρᵣ m).hom ⊵ᵣ R), MonoidalRightAction.inv_hom_actionHomLeft, Category.assoc,
    ← MonoidalRightAction.actionHom_leftUnitor, ← MonoidalRightAction.actionHomRight_comp,
    Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id]

lemma sectionMap_free (e : 𝟙_ A ⟶ U.obj g ⊗ U.obj g) (m : M) :
    sectionMap e ((αᵣ m (U.obj g) (U.obj g)).inv ≫ m ⊴ᵣ act adj g) =
      m ⊴ᵣ ((ρ_ (U.obj g)).inv ≫ U.obj g ◁ e ≫ (α_ _ _ _).inv ≫ act adj g ▷ U.obj g) ≫
        (αᵣ m (U.obj g) (U.obj g)).hom := by
  have h := MonoidalRightAction.actionHom_associator (U.obj g) (U.obj g) (U.obj g) m
  have h1 : (m ⊴ᵣ act adj g) ⊵ᵣ U.obj g = (αᵣ m (U.obj g ⊗ U.obj g) (U.obj g)).inv ≫
      m ⊴ᵣ (act adj g ▷ U.obj g) ≫ (αᵣ m (U.obj g) (U.obj g)).hom := by simp
  have h2 : (αᵣ m (U.obj g) (U.obj g ⊗ U.obj g)).hom ≫
      (αᵣ (m ⊙ᵣ U.obj g) (U.obj g) (U.obj g)).hom ≫
        (αᵣ m (U.obj g) (U.obj g)).inv ⊵ᵣ U.obj g =
      m ⊴ᵣ (α_ (U.obj g) (U.obj g) (U.obj g)).inv ≫
        (αᵣ m (U.obj g ⊗ U.obj g) (U.obj g)).hom := by
    rw [← cancel_epi (m ⊴ᵣ (α_ (U.obj g) (U.obj g) (U.obj g)).hom), reassoc_of% h]
    simp
  rw [sectionMap, actionUnitIso_inv_action, MonoidalRightAction.comp_actionHomLeft, h1]
  simp only [MonoidalRightAction.action_actionHomRight, Category.assoc, Iso.hom_inv_id_assoc,
    reassoc_of% h2, MonoidalRightAction.actionHomRight_comp]

include hl hr in
lemma sectionMap_hom {m : M} (a : m ⊙ᵣ U.obj g ⟶ m)
    (h : a ⊵ᵣ U.obj g ≫ a = ((αᵣ m (U.obj g) (U.obj g)).inv ≫ m ⊴ᵣ act adj g) ≫ a) :
    sectionMap (one adj ≫ s) a ⊵ᵣ U.obj g ≫ (αᵣ m (U.obj g) (U.obj g)).inv ≫ m ⊴ᵣ act adj g =
      a ≫ sectionMap (one adj ≫ s) a := by
  have hR : a ≫ sectionMap (one adj ≫ s) a =
      m ⊴ᵣ s ≫ (αᵣ m (U.obj g) (U.obj g)).hom ≫ a ⊵ᵣ U.obj g := by
    rw [sectionMap_naturality (one adj ≫ s)
      (a := (αᵣ m (U.obj g) (U.obj g)).inv ≫ m ⊴ᵣ act adj g) a h, sectionMap_free,
      casimir_left adj hl, Category.assoc]
  have h1 : ∀ x : 𝟙_ A ⟶ U.obj g ⊗ U.obj g, (m ⊴ᵣ x) ⊵ᵣ U.obj g =
      (αᵣ m (𝟙_ A) (U.obj g)).inv ≫ m ⊴ᵣ (x ▷ U.obj g) ≫
        (αᵣ m (U.obj g ⊗ U.obj g) (U.obj g)).hom := fun x ↦ by simp
  have h2 : (αᵣ m (U.obj g ⊗ U.obj g) (U.obj g)).hom ≫
      (αᵣ m (U.obj g) (U.obj g)).hom ⊵ᵣ U.obj g ≫
        (αᵣ (m ⊙ᵣ U.obj g) (U.obj g) (U.obj g)).inv =
      m ⊴ᵣ (α_ (U.obj g) (U.obj g) (U.obj g)).hom ≫
        (αᵣ m (U.obj g) (U.obj g ⊗ U.obj g)).hom := by
    rw [← reassoc_of% (MonoidalRightAction.actionHom_associator (U.obj g) (U.obj g) (U.obj g) m),
      Iso.hom_inv_id, Category.comp_id]
  have h3 : (a ⊵ᵣ U.obj g) ⊵ᵣ U.obj g ≫ (αᵣ m (U.obj g) (U.obj g)).inv ≫ m ⊴ᵣ act adj g =
      (αᵣ (m ⊙ᵣ U.obj g) (U.obj g) (U.obj g)).inv ≫ (m ⊙ᵣ U.obj g) ⊴ᵣ act adj g ≫
        a ⊵ᵣ U.obj g := by
    rw [MonoidalRightAction.action_exchange, MonoidalRightAction.actionHomLeft_tensor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hR]
  simp only [sectionMap, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [h3, h1, actionUnitIso_inv_actionHomLeft]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h2,
    MonoidalRightAction.action_actionHomRight]
  simp only [← MonoidalRightAction.actionHomRight_comp_assoc, casimir_right adj hr]

include hs in
lemma sectionMap_comp {m : M} (a : m ⊙ᵣ U.obj g ⟶ m)
    (h : a ⊵ᵣ U.obj g ≫ a = ((αᵣ m (U.obj g) (U.obj g)).inv ≫ m ⊴ᵣ act adj g) ≫ a)
    (h₁ : ((ρᵣ m).inv ≫ m ⊴ᵣ one adj) ≫ a = 𝟙 m) :
    sectionMap (one adj ≫ s) a ≫ a = 𝟙 m := by
  simp only [sectionMap, Category.assoc]
  rw [h, Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
    Category.assoc, hs, Category.comp_id, ← Category.assoc]
  exact h₁

variable (M)

include hl hr hs in
/-- A bimodule section of the multiplication makes the internal endomorphism monad separable. -/
theorem exists_counit_section :
    ∃ σ : 𝟭 (monad adj M).Algebra ⟶ (monad adj M).forget ⋙ (monad adj M).free,
      σ ≫ (monad adj M).adj.counit = 𝟙 _ :=
  ⟨{ app := fun X ↦
        { f := sectionMap (one adj ≫ s) X.a
          h := sectionMap_hom adj hl hr X.a X.assoc.symm }
     naturality := fun _ _ f ↦
       Monad.Algebra.Hom.ext (sectionMap_naturality (one adj ≫ s) f.f f.h) },
    NatTrans.ext (funext fun X ↦ Monad.Algebra.Hom.ext (by
      simp only [NatTrans.comp_app, Monad.adj_counit]
      exact sectionMap_comp adj hs X.a X.assoc.symm X.unit))⟩

end Canon.InternalEnd
