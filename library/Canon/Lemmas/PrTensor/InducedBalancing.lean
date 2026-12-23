/-
Squares that relate the balancings of two products to the actions on them.
-/
import Canon.TensorCat.BimoduleFunctor

/-!
# Balancings and actions under a comparison of products

Let `P` and `P'` be functors of two variables and `e m n : H (P m n) ≅ P' (F m) (G n)` natural
isomorphisms.  A morphism `B` of products that is the middle of a chain of morphisms, and so
expressed by actions on the products, is carried by `e` to the corresponding morphism `B'` as soon
as the other morphisms of the chain are.  For horizontal composites of centered bimodule categories
this shows that the isomorphisms of an induced functor respect the balancings when they respect the
left lineators.

* `PrTensorLemmas.middle_square`, `PrTensorLemmas.cancel_square`, `PrTensorLemmas.natural_square`:
  the square for `B`, without further isomorphisms, and at isomorphic objects.
* `PrTensorLemmas.map_across`: a bimodule functor and the passage of an object across another.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

section Core

variable {M N Q M' N' Q' : Type*} [Category M] [Category N] [Category Q] [Category M']
  [Category N'] [Category Q'] {P : M ⥤ N ⥤ Q} {P' : M' ⥤ N' ⥤ Q'} {F : M ⥤ M'} {G : N ⥤ N'}
  {H : Q ⥤ Q'}

/-- Two squares that exhibit `H` as induced by `F` and `G` at the ends of a chain of morphisms
give the square in its middle. -/
theorem middle_square
    (e : ∀ (m : M) (n : N), H.obj ((P.obj m).obj n) ≅ (P'.obj (F.obj m)).obj (G.obj n))
    (he : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((P.map f).app n ≫ (P.obj m').map g) ≫ (e m' n').hom =
        (e m n).hom ≫ (P'.map (F.map f)).app (G.obj n) ≫ (P'.obj (F.obj m')).map (G.map g))
    {m₁ m₂ m₃ : M} {n₁ n₂ n₃ : N} {m₁' m₂' m₃' : M'} {n₁' n₂' n₃' : N'} {q₁ q₂ : Q} {q₁' q₂' : Q'}
    {X : m₁ ⟶ m₃} {Y : n₃ ⟶ n₂} {X' : m₁' ⟶ m₃'} {Y' : n₃' ⟶ n₂'}
    {φ₁ : F.obj m₁ ⟶ m₁'} {φ₂ : F.obj m₂ ⟶ m₂'} {φ₃ : F.obj m₃ ⟶ m₃'}
    {γ₁ : G.obj n₁ ⟶ n₁'} {γ₂ : G.obj n₂ ⟶ n₂'} {γ₃ : G.obj n₃ ⟶ n₃'}
    (hX : F.map X ≫ φ₃ = φ₁ ≫ X') (hY : G.map Y ≫ γ₂ = γ₃ ≫ Y')
    {B : (P.obj m₃).obj n₁ ⟶ (P.obj m₂).obj n₃} {B' : (P'.obj m₃').obj n₁' ⟶ (P'.obj m₂').obj n₃'}
    {L₁ : (P.obj m₁).obj n₁ ⟶ q₁} {L₂ : (P.obj m₂).obj n₂ ⟶ q₂} {b : q₁ ⟶ q₂}
    {L₁' : (P'.obj m₁').obj n₁' ⟶ q₁'} {L₂' : (P'.obj m₂').obj n₂' ⟶ q₂'} {b' : q₁' ⟶ q₂'}
    (isoX : IsIso X) (isoY : IsIso Y') (isoL : IsIso L₂')
    (hL : L₁ ≫ b = (P.map X).app n₁ ≫ B ≫ (P.obj m₂).map Y ≫ L₂)
    (hL' : L₁' ≫ b' = (P'.map X').app n₁' ≫ B' ≫ (P'.obj m₂').map Y' ≫ L₂')
    {κ₁ : H.obj q₁ ⟶ q₁'} {κ₂ : H.obj q₂ ⟶ q₂'} (hκ : H.map b ≫ κ₂ = κ₁ ≫ b')
    (h₁ : H.map L₁ ≫ κ₁ =
      (e m₁ n₁).hom ≫ (P'.map φ₁).app (G.obj n₁) ≫ (P'.obj m₁').map γ₁ ≫ L₁')
    (h₂ : H.map L₂ ≫ κ₂ =
      (e m₂ n₂).hom ≫ (P'.map φ₂).app (G.obj n₂) ≫ (P'.obj m₂').map γ₂ ≫ L₂') :
    H.map B ≫ (e m₂ n₃).hom ≫ (P'.map φ₂).app (G.obj n₃) ≫ (P'.obj m₂').map γ₃ =
      (e m₃ n₁).hom ≫ (P'.map φ₃).app (G.obj n₁) ≫ (P'.obj m₃').map γ₁ ≫ B' := by
  have heX : H.map ((P.map X).app n₁) ≫ (e m₃ n₁).hom =
      (e m₁ n₁).hom ≫ (P'.map (F.map X)).app (G.obj n₁) := by
    simpa using he X (𝟙 n₁)
  have heY : H.map ((P.obj m₂).map Y) ≫ (e m₂ n₂).hom =
      (e m₂ n₃).hom ≫ (P'.obj (F.obj m₂)).map (G.map Y) := by
    simpa using he (𝟙 m₂) Y
  rw [← cancel_epi (H.map ((P.map X).app n₁)), ← cancel_mono ((P'.obj m₂').map Y' ≫ L₂')]
  have hl := congrArg (fun t => H.map t ≫ κ₂) hL
  simp only [Functor.map_comp, Category.assoc, hκ, h₂, reassoc_of% h₁, reassoc_of% heY, hL'] at hl
  have hφ : (P'.map (F.map X)).app (G.obj n₁) ≫ (P'.map φ₃).app (G.obj n₁) =
      (P'.map φ₁).app (G.obj n₁) ≫ (P'.map X').app (G.obj n₁) := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp, hX]
  have hγ : (P'.obj m₂').map γ₃ ≫ (P'.obj m₂').map Y' =
      (P'.obj m₂').map (G.map Y) ≫ (P'.obj m₂').map γ₂ := by
    simp only [← Functor.map_comp, hY]
  simp only [NatTrans.naturality_assoc] at hl
  simp only [Category.assoc, reassoc_of% heX, reassoc_of% hφ, reassoc_of% hγ]
  exact hl.symm

/-- Isomorphisms at the ends of such a square can be removed. -/
theorem cancel_square {x₁ x₂ x₃ x₄ x₅ : M'} {y₁ y₂ y₃ y₄ y₅ : N'} {p q : Q'} {φ : x₁ ⟶ x₂}
    {φ' : x₃ ⟶ x₄} {γ : y₁ ⟶ y₂} {γ' : y₃ ⟶ y₄} (isoφ : IsIso φ) (isoγ : IsIso γ')
    {B : (P'.obj x₃).obj y₁ ⟶ (P'.obj x₁).obj y₃} {B' : (P'.obj x₄).obj y₂ ⟶ (P'.obj x₂).obj y₄}
    (hB : (P'.map φ').app y₁ ≫ (P'.obj x₄).map γ ≫ B' =
      B ≫ (P'.map φ).app y₃ ≫ (P'.obj x₂).map γ')
    {σ : y₅ ⟶ y₃} {τ : x₅ ⟶ x₃} {t : p ⟶ q} {u : q ⟶ (P'.obj x₁).obj y₅}
    {v : p ⟶ (P'.obj x₅).obj y₁}
    (h : t ≫ u ≫ (P'.map φ).app y₅ ≫ (P'.obj x₂).map (σ ≫ γ') =
      v ≫ (P'.map (τ ≫ φ')).app y₁ ≫ (P'.obj x₄).map γ ≫ B') :
    t ≫ u ≫ (P'.obj x₁).map σ = v ≫ (P'.map τ).app y₁ ≫ B := by
  rw [← cancel_mono ((P'.map φ).app y₃ ≫ (P'.obj x₂).map γ')]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, hB] at h
  simpa only [Category.assoc, NatTrans.naturality_assoc] using h

/-- Such a square holds at two objects when it holds at isomorphic ones. -/
theorem natural_square
    (e : ∀ (m : M) (n : N), H.obj ((P.obj m).obj n) ≅ (P'.obj (F.obj m)).obj (G.obj n))
    (he : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((P.map f).app n ≫ (P.obj m').map g) ≫ (e m' n').hom =
        (e m n).hom ≫ (P'.map (F.map f)).app (G.obj n) ≫ (P'.obj (F.obj m')).map (G.map g))
    {m₁ m₂ m₃ m₄ : M} {n₁ n₂ n₃ n₄ : N} {x₁ x₂ : M'} {y₁ y₂ : N'} {f : m₁ ⟶ m₂} {g : n₁ ⟶ n₂}
    {f' : m₃ ⟶ m₄} {g' : n₃ ⟶ n₄} {f'' : x₁ ⟶ x₂} {g'' : y₁ ⟶ y₂} (isoF : IsIso (F.map f))
    (isoG : IsIso g'') {B₁ : (P.obj m₃).obj n₁ ⟶ (P.obj m₁).obj n₃}
    {B₂ : (P.obj m₄).obj n₂ ⟶ (P.obj m₂).obj n₄}
    {B₁' : (P'.obj x₁).obj (G.obj n₁) ⟶ (P'.obj (F.obj m₁)).obj y₁}
    {B₂' : (P'.obj x₂).obj (G.obj n₂) ⟶ (P'.obj (F.obj m₂)).obj y₂}
    (hB : (P.map f').app n₁ ≫ (P.obj m₄).map g ≫ B₂ = B₁ ≫ (P.map f).app n₃ ≫ (P.obj m₂).map g')
    (hB' : (P'.map f'').app (G.obj n₁) ≫ (P'.obj x₂).map (G.map g) ≫ B₂' =
      B₁' ≫ (P'.map (F.map f)).app y₁ ≫ (P'.obj (F.obj m₂)).map g'')
    {τ₁ : F.obj m₃ ⟶ x₁} {τ₂ : F.obj m₄ ⟶ x₂} {σ₁ : G.obj n₃ ⟶ y₁} {σ₂ : G.obj n₄ ⟶ y₂}
    (hτ : F.map f' ≫ τ₂ = τ₁ ≫ f'') (hσ : G.map g' ≫ σ₂ = σ₁ ≫ g'')
    (h : H.map B₂ ≫ (e m₂ n₄).hom ≫ (P'.obj (F.obj m₂)).map σ₂ =
      (e m₄ n₂).hom ≫ (P'.map τ₂).app (G.obj n₂) ≫ B₂') :
    H.map B₁ ≫ (e m₁ n₃).hom ≫ (P'.obj (F.obj m₁)).map σ₁ =
      (e m₃ n₁).hom ≫ (P'.map τ₁).app (G.obj n₁) ≫ B₁' := by
  have hf := he f' g
  have hg := he f g'
  have hB₁ := congrArg (fun t => H.map t ≫ (e m₂ n₄).hom ≫ (P'.obj (F.obj m₂)).map σ₂) hB
  simp only [Functor.map_comp, Category.assoc] at hf hg hB₁
  rw [h, reassoc_of% hf, reassoc_of% hg] at hB₁
  rw [← cancel_mono ((P'.map (F.map f)).app y₁ ≫ (P'.obj (F.obj m₂)).map g'')]
  have hτ' : (P'.map (F.map f')).app (G.obj n₁) ≫ (P'.map τ₂).app (G.obj n₁) =
      (P'.map τ₁).app (G.obj n₁) ≫ (P'.map f'').app (G.obj n₁) := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp, hτ]
  have hσ' : (P'.obj (F.obj m₂)).map (G.map g') ≫ (P'.obj (F.obj m₂)).map σ₂ =
      (P'.obj (F.obj m₂)).map σ₁ ≫ (P'.obj (F.obj m₂)).map g'' := by
    simp only [← Functor.map_comp, hσ]
  rw [hσ', NatTrans.naturality_assoc, reassoc_of% hτ'] at hB₁
  simp only [Category.assoc, ← hB', NatTrans.naturality_assoc]
  exact hB₁.symm

/-- A functor that commutes with a left action carries the action of a morphism `b` to that of `b`,
along a comparison `e` of the objects acted on. -/
theorem map_act {C : Type*} [Category C] [MonoidalCategory C] [MonoidalLeftAction C Q]
    [MonoidalLeftAction C Q'] [H.OplaxLeftLinear C] {z₁ z₂ : C} (b : z₁ ⟶ z₂) {q : Q} {q' : Q'}
    (e : H.obj q ⟶ q') :
    H.map (b ⊵ₗ q) ≫ δₗ H z₂ q ≫ (z₂ ⊴ₗ e) = (δₗ H z₁ q ≫ (z₁ ⊴ₗ e)) ≫ (b ⊵ₗ q') := by
  rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange]

end Core

section Across

universe w v u

variable {k : Type w} [Field k] {C D : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] {M N : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [TensorCat.BimoduleCategory C D M]

/-- The passage of `x` across `c ⊙ₗ m` made of an isomorphism `x ⊙ₗ m ≅ m ⊙ᵣ d` is invertible. -/
theorem isIso_across (c x : C) (d : D) (m : M) (s : x ⊙ₗ m ≅ m ⊙ᵣ d) :
    IsIso ((αₗ c x m).hom ≫ (c ⊴ₗ s.hom) ≫
      (TensorCat.BimoduleCategory.middleAssocIso c m d).inv) :=
  inferInstance

variable [Preadditive M] [Linear k M] [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [TensorCat.BimoduleCategory C D N]

/-- A bimodule functor that carries a passage `x ⊙ₗ m ⟶ m ⊙ᵣ d` of an object `x` across `m` to a
passage across its image carries the passage across `c ⊙ₗ m` to that across the image. -/
theorem map_across (F : TensorCat.BimoduleFunctor k C D M N) (c x : C) (d : D) (m : M)
    {s : x ⊙ₗ m ⟶ m ⊙ᵣ d} {s' : x ⊙ₗ F.toFunctor.obj m ⟶ F.toFunctor.obj m ⊙ᵣ d}
    (h : F.toFunctor.map s ≫ δᵣ F.toFunctor m d = δₗ F.toFunctor x m ≫ s') :
    F.toFunctor.map ((αₗ c x m).hom ≫ (c ⊴ₗ s) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m d).inv) ≫
        δᵣ F.toFunctor (c ⊙ₗ m) d ≫ (δₗ F.toFunctor c m ⊵ᵣ d) =
      δₗ F.toFunctor (c ⊗ x) m ≫ (αₗ c x (F.toFunctor.obj m)).hom ≫ (c ⊴ₗ s') ≫
        (TensorCat.BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).inv := by
  have h₂ : F.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso c m d).inv ≫
      δᵣ F.toFunctor (c ⊙ₗ m) d ≫ (δₗ F.toFunctor c m ⊵ᵣ d) =
      δₗ F.toFunctor c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F.toFunctor m d) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).inv := by
    rw [← cancel_mono (TensorCat.BimoduleCategory.middleAssocIso c (F.toFunctor.obj m) d).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.middle c m d,
      Iso.map_inv_hom_id_assoc]
  simp only [Functor.map_comp, Category.assoc, h₂, δₗ_naturality_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, h]
  rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    δₗ_associativity_assoc F.toFunctor c x m]

end Across

end PrTensorLemmas
