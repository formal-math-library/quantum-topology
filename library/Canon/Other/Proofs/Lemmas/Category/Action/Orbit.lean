import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Orbits of monoidal functors

For a monoidal functor `F : D ⥤ P` and an object `e` of a right `P`-module category, the orbit
`d ↦ e ⊙ᵣ F d` turns tensor products into repeated actions. A monoidal functor `R : A ⥤ D` makes it
linear over `A`, for any monoidal functor isomorphic to `R ⋙ F`.
-/

open CategoryTheory MonoidalCategory
open MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

variable {A D P Z : Type*} [Category A] [MonoidalCategory A] [Category D] [MonoidalCategory D]
  [Category P] [MonoidalCategory P] [Category Z] [MonoidalRightAction P Z]
  (F : D ⥤ P) [F.Monoidal] (e : Z)

/-- The orbit of an object under a monoidal functor. -/
abbrev orbit : D ⥤ Z := F ⋙ MonoidalRightAction.actionLeft P e

/-- Acting further on the orbit is tensoring. -/
def orbitMul (d d' : D) : (e ⊙ᵣ F.obj d) ⊙ᵣ F.obj d' ≅ e ⊙ᵣ F.obj (d ⊗ d') where
  hom := (αᵣ e (F.obj d) (F.obj d')).inv ≫ e ⊴ᵣ μ F d d'
  inv := e ⊴ᵣ δ F d d' ≫ (αᵣ e (F.obj d) (F.obj d')).hom
  hom_inv_id := by simp [← MonoidalRightAction.actionHomRight_comp_assoc]
  inv_hom_id := by simp [← MonoidalRightAction.actionHomRight_comp]

theorem orbitMul_naturality_left {d₀ d₁ : D} (f : d₀ ⟶ d₁) (d' : D) :
    (e ⊴ᵣ F.map f) ⊵ᵣ F.obj d' ≫ (orbitMul F e d₁ d').hom =
      (orbitMul F e d₀ d').hom ≫ e ⊴ᵣ F.map (f ▷ d') := by
  rw [← cancel_epi (αᵣ e (F.obj d₀) (F.obj d')).hom]
  simp only [orbitMul, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalRightAction.actionHomRight_whiskerRight_assoc,
    ← MonoidalRightAction.actionHomRight_comp, μ_natural_left,
    MonoidalRightAction.actionHomRight_comp]

theorem orbitMul_naturality_right (d : D) {d₀ d₁ : D} (f : d₀ ⟶ d₁) :
    (e ⊙ᵣ F.obj d) ⊴ᵣ F.map f ≫ (orbitMul F e d d₁).hom =
      (orbitMul F e d d₀).hom ≫ e ⊴ᵣ F.map (d ◁ f) := by
  simp [orbitMul, ← MonoidalRightAction.actionHomRight_comp]

theorem orbitMul_assoc (d d' d'' : D) :
    (e ⊙ᵣ F.obj d) ⊴ᵣ μ F d' d'' ≫ (orbitMul F e d (d' ⊗ d'')).hom =
      (αᵣ (e ⊙ᵣ F.obj d) (F.obj d') (F.obj d'')).hom ≫
        (orbitMul F e d d').hom ⊵ᵣ F.obj d'' ≫
          (orbitMul F e (d ⊗ d') d'').hom ≫ e ⊴ᵣ F.map (α_ d d' d'').hom := by
  have h := congrArg (e ⊴ᵣ ·)
    ((Iso.inv_hom_id_assoc (α_ (F.obj d) (F.obj d') (F.obj d'')) _).symm.trans
      (congrArg ((α_ _ _ _).inv ≫ ·)
        (Functor.LaxMonoidal.associativity F d d' d'').symm))
  rw [← cancel_epi (αᵣ e (F.obj d) (F.obj d' ⊗ F.obj d'')).hom]
  have rel : e ⊴ᵣ (α_ (F.obj d) (F.obj d') (F.obj d'')).inv ≫ (αᵣ e _ (F.obj d'')).hom =
      (αᵣ e _ _).hom ≫ (αᵣ (e ⊙ᵣ F.obj d) _ _).hom ≫
        (αᵣ e (F.obj d) (F.obj d')).inv ⊵ᵣ F.obj d'' := by
    rw [← cancel_epi (e ⊴ᵣ (α_ (F.obj d) (F.obj d') (F.obj d'')).hom)]
    simp
  simp only [MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc] at h
  rw [reassoc_of% rel] at h
  simp [orbitMul]
  exact h

theorem orbitMul_unit (d : D) :
    (e ⊙ᵣ F.obj d) ⊴ᵣ ε F ≫ (orbitMul F e d (𝟙_ D)).hom ≫ e ⊴ᵣ F.map (ρ_ d).hom =
      (ρᵣ (e ⊙ᵣ F.obj d)).hom := by
  simp only [orbitMul, Category.assoc]
  rw [← cancel_epi (αᵣ e (F.obj d) (𝟙_ P)).hom, ← MonoidalRightAction.actionHom_rightUnitor,
    Functor.LaxMonoidal.right_unitality F d]
  simp

variable {F} (R : A ⥤ D) [R.Monoidal] {S : A ⥤ P} [S.Monoidal] (σ : S ≅ R ⋙ F)
  [NatTrans.IsMonoidal σ.hom]

/-- The orbit is linear over a category mapping compatibly to both monoidal categories. -/
@[instance_reducible]
def orbitRightLinear :
    letI := MonoidalCategory.selRightfAction D
    letI := restrictRightAction R D
    letI := restrictRightAction S Z
    (orbit F e).RightLinear A :=
  letI := MonoidalCategory.selRightfAction D
  letI := restrictRightAction R D
  letI := restrictRightAction S Z
  rightLinearOfIso
    (fun d a ↦ (MonoidalRightAction.actionLeft P (e ⊙ᵣ F.obj d)).mapIso (σ.app a) ≪≫
      orbitMul F e d (R.obj a))
    (fun d {a a'} f ↦ by
      change (e ⊙ᵣ F.obj d) ⊴ᵣ S.map f ≫ (e ⊙ᵣ F.obj d) ⊴ᵣ σ.hom.app a' ≫ _ =
        ((e ⊙ᵣ F.obj d) ⊴ᵣ σ.hom.app a ≫ _) ≫ e ⊴ᵣ F.map (d ◁ R.map f)
      rw [← MonoidalRightAction.actionHomRight_comp_assoc, σ.hom.naturality,
        MonoidalRightAction.actionHomRight_comp_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (orbitMul_naturality_right F e d (R.map f)))
    (fun {d d'} f a ↦ by
      change (e ⊴ᵣ F.map f) ⊵ᵣ S.obj a ≫ (e ⊙ᵣ F.obj d') ⊴ᵣ σ.hom.app a ≫ _ =
        ((e ⊙ᵣ F.obj d) ⊴ᵣ σ.hom.app a ≫ _) ≫ e ⊴ᵣ F.map (f ▷ R.obj a)
      rw [← MonoidalRightAction.action_exchange_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (orbitMul_naturality_left F e f (R.obj a)))
    (fun d a b ↦ by
      let z := e ⊙ᵣ F.obj d
      change (z ⊴ᵣ σ.hom.app (a ⊗ b) ≫ (orbitMul F e d (R.obj (a ⊗ b))).hom) ≫
          e ⊴ᵣ F.map (d ◁ δ R a b ≫ (α_ d (R.obj a) (R.obj b)).inv) =
        (z ⊴ᵣ δ S a b ≫ (αᵣ z (S.obj a) (S.obj b)).hom) ≫
          (z ⊴ᵣ σ.hom.app a ≫ (orbitMul F e d (R.obj a)).hom) ⊵ᵣ S.obj b ≫
            (e ⊙ᵣ F.obj (d ⊗ R.obj a)) ⊴ᵣ σ.hom.app b ≫
              (orbitMul F e (d ⊗ R.obj a) (R.obj b)).hom
      have hσ : σ.hom.app (a ⊗ b) =
          δ S a b ≫ (σ.hom.app a ⊗ₘ σ.hom.app b) ≫ μ F (R.obj a) (R.obj b) ≫
            F.map (μ R a b) := by
        rw [← cancel_epi (μ S a b), NatTrans.IsMonoidal.tensor]
        simp
      have h := orbitMul_naturality_right F e d (μ R a b)
      have h' := orbitMul_assoc F e d (R.obj a) (R.obj b)
      rw [hσ]
      simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
      rw [reassoc_of% h, ← MonoidalRightAction.actionHomRight_comp, ← F.map_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc,
        Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        reassoc_of% h', ← MonoidalRightAction.actionHomRight_comp, ← F.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, MonoidalRightAction.actionHomRight_id,
        Category.comp_id]
      have hx : z ⊴ᵣ (σ.hom.app a ⊗ₘ σ.hom.app b) ≫ (αᵣ z _ _).hom =
          (αᵣ z (S.obj a) (S.obj b)).hom ≫ (z ⊴ᵣ σ.hom.app a) ⊵ᵣ S.obj b ≫
            (z ⊙ᵣ F.obj (R.obj a)) ⊴ᵣ σ.hom.app b := by
        simp [tensorHom_def]
      rw [reassoc_of% hx, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (MonoidalRightAction.action_exchange_assoc (orbitMul F e d (R.obj a)).hom
          (σ.hom.app b) _))))
    (fun d ↦ by
      let z := e ⊙ᵣ F.obj d
      change z ⊴ᵣ η S ≫ (ρᵣ z).hom =
        (z ⊴ᵣ σ.hom.app (𝟙_ A) ≫ (orbitMul F e d (R.obj (𝟙_ A))).hom) ≫
          e ⊴ᵣ F.map (d ◁ η R ≫ (ρ_ d).hom)
      have hσ : σ.hom.app (𝟙_ A) = η S ≫ ε F ≫ F.map (ε R) := by
        rw [← cancel_epi (ε S), NatTrans.IsMonoidal.unit]
        simp
      have h := orbitMul_naturality_right F e d (ε R)
      rw [hσ, ← orbitMul_unit F e d]
      simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc]
      rw [reassoc_of% h, ← MonoidalRightAction.actionHomRight_comp, ← F.map_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc,
        Functor.Monoidal.ε_η, MonoidalCategory.whiskerLeft_id, Category.id_comp])

end Canon
