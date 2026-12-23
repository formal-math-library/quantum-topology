import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Tensor-compatible isomorphisms of monoidal functors

A natural isomorphism between monoidal functors that respects tensor products respects units;
monoidal transformations respect the inverse structure morphisms.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- A natural isomorphism between monoidal functors that respects tensor products is monoidal. -/
theorem natTrans_isMonoidal_of_tensor (θ : F ≅ G)
    (h : ∀ a b, μ F a b ≫ θ.hom.app (a ⊗ b) = (θ.hom.app a ⊗ₘ θ.hom.app b) ≫ μ G a b) :
    NatTrans.IsMonoidal θ.hom where
  tensor := h
  unit := by
    have hF : μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom =
        η F ▷ F.obj (𝟙_ C) ≫ (λ_ (F.obj (𝟙_ C))).hom := by
      rw [Functor.LaxMonoidal.left_unitality]
      simp [← comp_whiskerRight_assoc]
    have hG : μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom =
        η G ▷ G.obj (𝟙_ C) ≫ (λ_ (G.obj (𝟙_ C))).hom := by
      rw [Functor.LaxMonoidal.left_unitality]
      simp [← comp_whiskerRight_assoc]
    have e₁ := congrArg (· ≫ G.map (λ_ (𝟙_ C)).hom) (h (𝟙_ C) (𝟙_ C))
    simp only [Category.assoc, ← θ.hom.naturality] at e₁
    rw [reassoc_of% hF, hG, ← leftUnitor_naturality, ← whisker_exchange_assoc,
      tensorHom_def_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc] at e₁
    have e₂ : θ.hom.app (𝟙_ C) ≫ η G = η F := by
      have h₃ : (θ.hom.app (𝟙_ C) ≫ η G) ▷ G.obj (𝟙_ C) = η F ▷ G.obj (𝟙_ C) := by
        rw [← cancel_epi (F.obj (𝟙_ C) ◁ θ.hom.app (𝟙_ C)), ← cancel_mono (λ_ _).hom]
        simp only [Category.assoc, comp_whiskerRight, whisker_exchange_assoc]
        simp only [← comp_whiskerRight_assoc, ← whisker_exchange_assoc] at e₁ ⊢
        exact e₁.symm
      have : IsIso (η G) := (Functor.Monoidal.εIso G).isIso_inv
      rw [← whiskerRight_iff, ← cancel_epi (F.obj (𝟙_ C) ◁ η G), whisker_exchange, h₃,
        whisker_exchange]
    rw [← cancel_mono (η G), Category.assoc, e₂]
    simp

/-- The structure morphism of a composite of three monoidal functors. -/
theorem μ_comp_comp {A : Type*} [Category A] [MonoidalCategory A] {E : Type*} [Category E]
    [MonoidalCategory E] {B : Type*} [Category B] [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]
    (G : B ⥤ C) [G.Monoidal] (H : C ⥤ E) [H.Monoidal] (a b : A) :
    μ (F ⋙ G ⋙ H) a b = μ H (G.obj (F.obj a)) (G.obj (F.obj b)) ≫ H.map (μ (F ⋙ G) a b) := by
  simp

/-- Monoidal transformations commute with the inverse structure morphisms of tensor products. -/
theorem natTrans_isMonoidal_δ (τ : F ⟶ G) [NatTrans.IsMonoidal τ] (a b : C) :
    δ F a b ≫ (τ.app a ⊗ₘ τ.app b) = τ.app (a ⊗ b) ≫ δ G a b := by
  rw [← cancel_epi (μ F a b), Functor.Monoidal.μ_δ_assoc, ← Category.assoc,
    NatTrans.IsMonoidal.tensor, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- Monoidal transformations commute with the inverse structure morphisms of units. -/
theorem natTrans_isMonoidal_η (τ : F ⟶ G) [NatTrans.IsMonoidal τ] :
    τ.app (𝟙_ C) ≫ η G = η F := by
  rw [← cancel_epi (ε F), ← Category.assoc, NatTrans.IsMonoidal.unit]
  simp

/-- Two successive translations, compared one after the other or at once. -/
theorem comp_map_app_eq_of_comp_app_map {Q : Type*} [Category Q] {T S : Q ⥤ Q} (t : T ⟶ S)
    {s s' x x' u o w : Q} {d : s ⟶ T.obj x} {tq : x ⟶ x'} {eq : x' ⟶ u} {ip : S.obj u ⟶ o}
    {tpq : s ⟶ s'} {d' : s' ⟶ S.obj x'} {epq : s' ⟶ w} {a : w ⟶ o}
    (h : d ≫ t.app x ≫ S.map tq = tpq ≫ d') (hd : d' ≫ S.map eq ≫ ip = epq ≫ a) :
    d ≫ T.map (tq ≫ eq) ≫ t.app u ≫ ip = (tpq ≫ epq) ≫ a := by
  rw [Category.assoc, ← hd, ← reassoc_of% h, T.map_comp, Category.assoc, ← t.naturality_assoc,
    ← t.naturality_assoc]

end Canon
