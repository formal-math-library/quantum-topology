import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered

/-!
# Exchanging the factors of a balanced product

When `A` acts on `M` and on `N` from both sides, with isomorphisms `a ⊙ₗ m ≅ m ⊙ᵣ a` that turn
tensor products into exchanged ones along isomorphisms `a ⊗ b ≅ b ⊗ a`, balanced functors out of
`M` and `N` are balanced functors out of `N` and `M`. This is an equivalence, so it carries
balanced Deligne–Kelly products to balanced Deligne–Kelly products. Centred structures give such
isomorphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]

/-- Isomorphisms between a left and a right action of `A` on `M`, natural, and turning tensor
products into exchanged ones along the isomorphisms `γ`. -/
structure ActionSwap (γ : ∀ a b : A, a ⊗ b ≅ b ⊗ a) (M : Type u₂) [Category.{v} M]
    [MonoidalLeftAction A M] [MonoidalRightAction A M] where
  /-- The comparison of the two actions. -/
  iso (a : A) (m : M) : a ⊙ₗ m ≅ m ⊙ᵣ a
  /-- The comparison is natural in the object of `A`. -/
  naturality_left {a a' : A} (f : a ⟶ a') (m : M) :
    f ⊵ₗ m ≫ (iso a' m).hom = (iso a m).hom ≫ m ⊴ᵣ f
  /-- The comparison is natural in the object of `M`. -/
  naturality_right (a : A) {m m' : M} (g : m ⟶ m') :
    a ⊴ₗ g ≫ (iso a m').hom = (iso a m).hom ≫ g ⊵ᵣ a
  /-- The comparison exchanges the factors of a tensor product. -/
  tensor (a b : A) (m : M) :
    (αₗ a b m).hom ≫ (iso a (b ⊙ₗ m)).hom ≫ (iso b m).hom ⊵ᵣ a =
      (iso (a ⊗ b) m).hom ≫ m ⊴ᵣ (γ a b).hom ≫ (αᵣ m b a).hom
  /-- The comparison respects the unit. -/
  unit (m : M) : (iso (𝟙_ A) m).hom ≫ (ρᵣ m).hom = (λₗ m).hom

/-- A comparison of two actions that is multiplicative at the unit respects the unit. -/
theorem unit_of_tensor_unit {M : Type u₂} [Category.{v} M] [MonoidalLeftAction A M]
    [MonoidalRightAction A M] {m : M} {J : 𝟙_ A ⊙ₗ m ≅ m ⊙ᵣ 𝟙_ A}
    {K : (𝟙_ A ⊗ 𝟙_ A) ⊙ₗ m ⟶ m ⊙ᵣ (𝟙_ A ⊗ 𝟙_ A)}
    {mid : (𝟙_ A ⊙ₗ m) ⊙ᵣ 𝟙_ A ≅ 𝟙_ A ⊙ₗ (m ⊙ᵣ 𝟙_ A)}
    (ht : mid.hom ≫ (λₗ (m ⊙ᵣ 𝟙_ A)).hom = (λₗ m).hom ⊵ᵣ 𝟙_ A)
    (h₁ : K = (αₗ (𝟙_ A) (𝟙_ A) m).hom ≫ 𝟙_ A ⊴ₗ J.hom ≫ mid.inv ≫ J.hom ⊵ᵣ 𝟙_ A ≫
      (αᵣ m (𝟙_ A) (𝟙_ A)).inv)
    (h₂ : (λ_ (𝟙_ A)).hom ⊵ₗ m ≫ J.hom = K ≫ m ⊴ᵣ (λ_ (𝟙_ A)).hom) :
    J.hom ≫ (ρᵣ m).hom = (λₗ m).hom := by
  let e : m ≅ m := (λₗ m).symm ≪≫ J ≪≫ ρᵣ m
  suffices h : e.hom ⊵ᵣ 𝟙_ A = 𝟙 _ by
    have he := MonoidalRightAction.actionUnitIso_hom_naturality (C := A) e.hom
    rw [h, Category.id_comp] at he
    have he' : e.hom = 𝟙 m := (cancel_epi (ρᵣ[A] m).hom).1 (he.trans (Category.comp_id _).symm)
    calc _ = (λₗ m).hom ≫ e.hom := by simp [e]
      _ = _ := by simp [he']
  have hJ : 𝟙_ A ⊴ₗ J.hom ≫ mid.inv =
      (λₗ (𝟙_ A ⊙ₗ m)).hom ≫ J.hom ≫ (λₗ m).inv ⊵ᵣ 𝟙_ A := by
    have hn := MonoidalLeftAction.actionUnitIso_hom_naturality (C := A) J.hom
    rw [← cancel_mono mid.hom, ← cancel_mono (λₗ (m ⊙ᵣ 𝟙_ A)).hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simp only [ht, MonoidalRightAction.inv_hom_actionHomLeft, Category.comp_id]
    exact hn.symm
  have hρ : (αᵣ m (𝟙_ A) (𝟙_ A)).inv ≫ m ⊴ᵣ (λ_ (𝟙_ A)).hom = (ρᵣ m).hom ⊵ᵣ 𝟙_ A := by
    rw [MonoidalRightAction.actionHom_leftUnitor, Iso.inv_hom_id_assoc]
  rw [h₁, MonoidalLeftAction.leftUnitor_actionHom] at h₂
  simp only [Category.assoc, hρ, reassoc_of% hJ] at h₂
  rw [cancel_epi, cancel_epi] at h₂
  rw [← cancel_epi J.hom, Category.comp_id]
  simp only [e, Iso.trans_hom, Iso.symm_hom, MonoidalRightAction.comp_actionHomLeft]
  exact h₂.symm

variable {k : Type w} [CommRing k]

section Centered

variable {C : Type u₂} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₃} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {G : A ⥤ DrinfeldCenter D} [G.Monoidal]
  {M : Type u₄} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  (η' : CenteredStructure k F G M)

/-- A centred structure respects the unit. -/
theorem CenteredStructure.iso_unit (m : M) :
    (η'.iso (𝟙_ A) m).hom ≫ m ⊴ᵣ (η G).f ≫ (ρᵣ m).hom = (η F).f ⊵ₗ m ≫ (λₗ m).hom := by
  let := restrictLeftAction (F ⋙ DrinfeldCenter.forget C) M
  let := restrictRightAction (G ⋙ DrinfeldCenter.forget D) M
  have h := unit_of_tensor_unit (A := A) (J := η'.iso (𝟙_ A) m)
    (K := (η'.iso (𝟙_ A ⊗ 𝟙_ A) m).hom)
    (mid := BimoduleCategory.middle k (F.obj (𝟙_ A)).1 m (G.obj (𝟙_ A)).1) ?_ ?_
    (η'.naturality_left (λ_ (𝟙_ A)).hom m)
  · change (η'.iso (𝟙_ A) m).hom ≫ m ⊴ᵣ η (G ⋙ DrinfeldCenter.forget D) ≫ (ρᵣ m).hom =
      η (F ⋙ DrinfeldCenter.forget C) ⊵ₗ m ≫ (λₗ m).hom at h
    simp at h
    erw [Category.comp_id, Category.comp_id] at h
    exact h
  · change (BimoduleCategory.middle k (F.obj (𝟙_ A)).1 m (G.obj (𝟙_ A)).1).hom ≫
        η (F ⋙ DrinfeldCenter.forget C) ⊵ₗ (m ⊙ᵣ (G.obj (𝟙_ A)).1) ≫ (λₗ _).hom =
      (η (F ⋙ DrinfeldCenter.forget C) ⊵ₗ m ≫ (λₗ m).hom) ⊵ᵣ (G.obj (𝟙_ A)).1
    rw [MonoidalRightAction.comp_actionHomLeft, ← BimoduleCategory.triangle_left (k := k)]
    have hn := BimoduleCategory.middle_naturality_left (k := k)
      (η (F ⋙ DrinfeldCenter.forget C)) m (G.obj (𝟙_ A)).1
    exact ((reassoc_of% hn) (λₗ _).hom).symm
  · rw [η'.iso_tensor]
    change _ = (δ (F ⋙ DrinfeldCenter.forget C) (𝟙_ A) (𝟙_ A) ⊵ₗ m ≫ (αₗ _ _ m).hom) ≫
      _ ≫ _ ≫ _ ≫ (αᵣ m _ _).inv ≫ m ⊴ᵣ μ (G ⋙ DrinfeldCenter.forget D) (𝟙_ A) (𝟙_ A)
    simp only [comp_δ, comp_μ, Category.assoc]
    erw [Category.comp_id, Category.id_comp]
    rfl

/-- A centred structure swaps the two restricted actions when the half-braidings of the images
of `A` in the target are images of `γ`. -/
@[simps]
def ActionSwap.ofCentered (γ : ∀ a b : A, a ⊗ b ≅ b ⊗ a)
    (hγ : ∀ a b, ((G.obj a).2.β (G.obj b).1).hom =
      (μ G a b).f ≫ (G.map (γ a b).hom).f ≫ (δ G b a).f) :
    letI := restrictLeftAction (F ⋙ DrinfeldCenter.forget C) M
    letI := restrictRightAction (G ⋙ DrinfeldCenter.forget D) M
    ActionSwap γ M :=
  letI := restrictLeftAction (F ⋙ DrinfeldCenter.forget C) M
  letI := restrictRightAction (G ⋙ DrinfeldCenter.forget D) M
  { iso := η'.iso
    naturality_left := η'.naturality_left
    naturality_right := fun a _ _ g ↦ η'.naturality_right a g
    tensor := fun a b m ↦ by
      change ((δ (F ⋙ DrinfeldCenter.forget C) a b) ⊵ₗ m ≫
          (αₗ (F.obj a).1 (F.obj b).1 m).hom) ≫ (η'.iso a ((F.obj b).1 ⊙ₗ m)).hom ≫
            (η'.iso b m).hom ⊵ᵣ (G.obj a).1 =
        (η'.iso (a ⊗ b) m).hom ≫ m ⊴ᵣ (G.map (γ a b).hom).f ≫
          m ⊴ᵣ δ (G ⋙ DrinfeldCenter.forget D) b a ≫ (αᵣ m (G.obj b).1 (G.obj a).1).hom
      rw [← η'.naturality_right, η'.iso_right_action, η'.iso_tensor, hγ]
      simp
      erw [Category.comp_id, Category.comp_id]
      have h₃ : ∀ {x y z w : D} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) {t : M} (r : m ⊙ᵣ w ⟶ t),
          m ⊴ᵣ (f ≫ g ≫ h) ≫ r = m ⊴ᵣ f ≫ m ⊴ᵣ g ≫ m ⊴ᵣ h ≫ r := fun f g h _ r ↦ by simp
      erw [h₃]
    unit := fun m ↦ by
      change (η'.iso (𝟙_ A) m).hom ≫ m ⊴ᵣ η (G ⋙ DrinfeldCenter.forget D) ≫ (ρᵣ m).hom =
        η (F ⋙ DrinfeldCenter.forget C) ⊵ₗ m ≫ (λₗ m).hom
      simp
      erw [Category.comp_id, Category.comp_id]
      exact η'.iso_unit m }

end Centered

namespace BalancedFunctor

variable {γ : ∀ a b : A, a ⊗ b ≅ b ⊗ a}
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N] [MonoidalRightAction A N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

omit [Preadditive L] in
/-- A commutative square of isomorphisms, read backwards. -/
private theorem square_of_inv {a b c d : L} {e : a ≅ b} {e' : c ≅ d} {f : a ⟶ c} {g : b ⟶ d}
    (h : g ≫ e'.inv = e.inv ≫ f) : f ≫ e'.hom = e.hom ≫ g := by
  rw [← cancel_mono e'.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, h,
    Iso.hom_inv_id_assoc]

variable (T : BalancedFunctor k A M N L) (σ : ActionSwap γ M)
  (τ : ActionSwap (fun a b ↦ (γ b a).symm) N)

/-- The balancing after exchanging the factors. -/
def exchangeBalance (n : N) (a : A) (m : M) :
    (T.toFunctor.obj m).obj (n ⊙ᵣ a) ≅ (T.toFunctor.obj (a ⊙ₗ m)).obj n :=
  ((T.toFunctor.mapIso (σ.iso a m)).app n ≪≫ T.balance m a n ≪≫
    (T.toFunctor.obj m).mapIso (τ.iso a n)).symm

theorem exchangeBalance_inv (n : N) (a : A) (m : M) :
    (exchangeBalance T σ τ n a m).inv = (T.toFunctor.map (σ.iso a m).hom).app n ≫
      (T.balance m a n).hom ≫ (T.toFunctor.obj m).map (τ.iso a n).hom :=
  rfl

/-- A balanced functor out of `M` and `N` as one out of `N` and `M`. -/
def exchange : BalancedFunctor k A N M L where
  toFunctor := T.toFunctor.flip
  rightExactLinear_left n := T.rightExactLinear_right n
  rightExactLinear_right m := T.rightExactLinear_left m
  balance n a m := exchangeBalance T σ τ n a m
  balance_naturality_left {n n'} f a m := square_of_inv <| by
    change (T.toFunctor.obj (a ⊙ₗ m)).map f ≫ (exchangeBalance T σ τ n' a m).inv =
      (exchangeBalance T σ τ n a m).inv ≫ (T.toFunctor.obj m).map (f ⊵ᵣ a)
    simp only [exchangeBalance_inv, Category.assoc, NatTrans.naturality_assoc,
      reassoc_of% (T.balance_naturality_right m a f), ← Functor.map_comp, τ.naturality_right]
  balance_naturality_middle n {a a'} g m := square_of_inv <| by
    change (T.toFunctor.map (g ⊵ₗ m)).app n ≫ (exchangeBalance T σ τ n a' m).inv =
      (exchangeBalance T σ τ n a m).inv ≫ (T.toFunctor.obj m).map (n ⊴ᵣ g)
    simp only [exchangeBalance_inv, Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      σ.naturality_left]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      reassoc_of% (T.balance_naturality_middle m g n)]
    simp only [← Functor.map_comp, τ.naturality_left]
  balance_naturality_right n a {m m'} h := square_of_inv <| by
    change (T.toFunctor.map (a ⊴ₗ h)).app n ≫ (exchangeBalance T σ τ n a m').inv =
      (exchangeBalance T σ τ n a m).inv ≫ (T.toFunctor.map h).app (n ⊙ᵣ a)
    simp only [exchangeBalance_inv, Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      σ.naturality_right]
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
      reassoc_of% (T.balance_naturality_left h a n), NatTrans.naturality]
  pentagon n a b m := by
    change (exchangeBalance T σ τ n (a ⊗ b) m).hom ≫ (T.toFunctor.map (αₗ a b m).hom).app n =
      (T.toFunctor.obj m).map (αᵣ n a b).hom ≫ (exchangeBalance T σ τ (n ⊙ᵣ a) b m).hom ≫
        (exchangeBalance T σ τ n a (b ⊙ₗ m)).hom
    have key : (T.toFunctor.map (αₗ a b m).hom).app n ≫
        (exchangeBalance T σ τ n a (b ⊙ₗ m)).inv ≫ (exchangeBalance T σ τ (n ⊙ᵣ a) b m).inv =
          (exchangeBalance T σ τ n (a ⊗ b) m).inv ≫ (T.toFunctor.obj m).map (αᵣ n a b).hom := by
      simp only [exchangeBalance_inv, Category.assoc]
      rw [NatTrans.naturality_assoc,
        ← reassoc_of% (T.balance_naturality_left (σ.iso b m).hom a n),
        reassoc_of% (T.balance_naturality_right m b (τ.iso a n).hom)]
      simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
      rw [σ.tensor]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [← reassoc_of% (T.pentagon m b a n),
        reassoc_of% (T.balance_naturality_middle m (γ a b).hom n)]
      simp only [← Functor.map_comp]
      refine congrArg (fun t ↦ _ ≫ _ ≫ (T.toFunctor.obj m).map t) ?_
      have h := τ.tensor b a n
      rw [τ.naturality_right, h, reassoc_of% (τ.naturality_left (γ a b).hom n)]
      simp
    rw [← cancel_epi (exchangeBalance T σ τ n (a ⊗ b) m).inv, Iso.inv_hom_id_assoc,
      ← reassoc_of% key]
    simp
  triangle n m := by
    change (exchangeBalance T σ τ n (𝟙_ A) m).hom ≫ (T.toFunctor.map (λₗ m).hom).app n =
      (T.toFunctor.obj m).map (ρᵣ n).hom
    rw [← cancel_epi (exchangeBalance T σ τ n (𝟙_ A) m).inv, Iso.inv_hom_id_assoc,
      exchangeBalance_inv, Category.assoc, Category.assoc, ← Functor.map_comp, τ.unit, T.triangle,
      ← NatTrans.comp_app, ← Functor.map_comp, σ.unit]

/-- Exchanging the factors of balanced functors cocontinuous in each variable. -/
def exchangeFunctor :
    CocontinuousBalancedFunctor k A M N L ⥤ CocontinuousBalancedFunctor k A N M L where
  obj T := ⟨exchange T.obj σ τ,
    T.property.cocontinuousLinear_right, T.property.cocontinuousLinear_left⟩
  map {T T'} η := ObjectProperty.homMk
    { toNatTrans := (CategoryTheory.flipFunctor M N L).map η.hom.toNatTrans
      comm := fun n a m ↦ square_of_inv (e := exchangeBalance T.obj σ τ n a m)
        (e' := exchangeBalance T'.obj σ τ n a m) (f := (η.hom.toNatTrans.app m).app (n ⊙ᵣ a))
        (g := (η.hom.toNatTrans.app (a ⊙ₗ m)).app n) (by
          simp only [exchangeBalance_inv, Category.assoc, NatTrans.naturality,
            reassoc_of% (η.hom.comm m a n)]
          rw [← NatTrans.comp_app_assoc, ← η.hom.toNatTrans.naturality, NatTrans.comp_app,
            Category.assoc]) |>.symm }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Exchanging twice changes nothing. -/
theorem exchangeBalance_exchange (m : M) (a : A) (n : N) :
    (exchangeBalance (exchange T σ τ) τ σ m a n).hom = (T.balance m a n).hom := by
  change ((T.toFunctor.map (σ.iso a m).inv).app n ≫ (exchangeBalance T σ τ n a m).inv) ≫
    (T.toFunctor.obj m).map (τ.iso a n).inv = _
  simp only [exchangeBalance_inv, Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    Iso.inv_hom_id, Iso.hom_inv_id]
  simp

/-- Exchanging back and forth is the identity. -/
def exchangeExchangeIso :
    exchangeFunctor (k := k) (L := L) σ τ ⋙ exchangeFunctor τ σ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun T ↦ ObjectProperty.isoMk _
    { hom := { toNatTrans := 𝟙 T.obj.toFunctor
               comm := fun m a n ↦ (Category.comp_id _).trans
                 ((exchangeBalance_exchange T.obj σ τ m a n).trans (Category.id_comp _).symm) }
      inv := { toNatTrans := 𝟙 T.obj.toFunctor
               comm := fun m a n ↦ (Category.comp_id _).trans
                 ((exchangeBalance_exchange T.obj σ τ m a n).symm.trans
                   (Category.id_comp _).symm) }
      hom_inv_id := BalancedFunctor.hom_ext (Category.id_comp _)
      inv_hom_id := BalancedFunctor.hom_ext (Category.id_comp _) })
    fun _ ↦ ObjectProperty.hom_ext _
      (BalancedFunctor.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Exchanging the factors is an equivalence of categories of balanced functors. -/
instance isEquivalence_exchangeFunctor :
    (exchangeFunctor (k := k) (L := L) σ τ).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (exchangeFunctor σ τ) (exchangeFunctor τ σ)
    (exchangeExchangeIso σ τ).symm (exchangeExchangeIso τ σ)).isEquivalence_functor

variable {T}

/-- Exchanging the factors keeps being a balanced Deligne–Kelly product. -/
theorem IsBalancedDeligneKellyProduct.exchange (h : T.IsBalancedDeligneKellyProduct) :
    (exchange T σ τ).IsBalancedDeligneKellyProduct where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear :=
    ⟨h.isCocontinuousBilinear.cocontinuousLinear_right,
      h.isCocontinuousBilinear.cocontinuousLinear_left⟩
  isEquivalence L' _ _ _ _ := by
    have := h.isEquivalence L'
    have hc : ∀ (G : CocontinuousLinearFunctor k L L') m a n,
        G.obj.map (exchangeBalance T σ τ n a m).hom =
          (exchangeBalance ((cocontinuousPostcomp h.isCocontinuousBilinear L').obj G).obj
            σ τ n a m).hom := fun G m a n ↦ by
      refine congrArg Iso.inv (Iso.ext (α := (G.obj.mapIso (exchangeBalance T σ τ n a m)).symm)
        (β := (exchangeBalance ((cocontinuousPostcomp h.isCocontinuousBilinear L').obj G).obj
          σ τ n a m).symm) ?_)
      simp only [Iso.symm_hom, Functor.mapIso_inv, exchangeBalance_inv, Functor.map_comp]
      rfl
    refine Functor.isEquivalence_of_iso
      (F := cocontinuousPostcomp h.isCocontinuousBilinear L' ⋙ exchangeFunctor σ τ)
      (NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _
        { hom := { toNatTrans := 𝟙 _, comm := fun n a m ↦ (Category.comp_id _).trans
                     ((hc G m a n).symm.trans (Category.id_comp _).symm) }
          inv := { toNatTrans := 𝟙 _, comm := fun n a m ↦ (Category.comp_id _).trans
                     ((hc G m a n).trans (Category.id_comp _).symm) }
          hom_inv_id := BalancedFunctor.hom_ext (Category.id_comp _)
          inv_hom_id := BalancedFunctor.hom_ext (Category.id_comp _) }) fun f ↦ ?_)
    exact ObjectProperty.hom_ext _
      (BalancedFunctor.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))

end BalancedFunctor

end Canon
