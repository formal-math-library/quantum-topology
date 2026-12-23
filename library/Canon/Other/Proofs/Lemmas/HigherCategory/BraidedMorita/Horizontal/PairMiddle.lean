import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairData

/-!
# Middle morphisms of componentwise actions

On balanced pairs over the middle braided category, the two images of that category in pairs of
sources, and likewise of targets, act through morphisms built from a centred structure and the
balancing. They are natural, multiplicative, and cross translations by the half-braidings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction
  fstLeftAction sndLeftAction fstRightAction sndRightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃}

section Paste

variable {A : Type*} [Category A] [MonoidalCategory A] {X : Type*} [Category X]

private theorem paste_fst [MonoidalRightAction A X] {Y y y' z z' Z : X} {a c : A}
    {e : Y ⟶ y ⊙ᵣ a} {W : y ⟶ y'} {U : y' ⟶ z' ⊙ᵣ c} {w : z ⟶ z'} {u : y ⟶ z ⊙ᵣ c}
    {P : Y ⟶ Z ⊙ᵣ c} {e' : Z ⟶ z ⊙ᵣ a} {χ : (z ⊙ᵣ a) ⊙ᵣ c ⟶ (z ⊙ᵣ c) ⊙ᵣ a}
    {χ' : (z' ⊙ᵣ a) ⊙ᵣ c ⟶ (z' ⊙ᵣ c) ⊙ᵣ a} {β : a ⊗ c ⟶ c ⊗ a}
    (h₁ : W ≫ U = u ≫ w ⊵ᵣ c) (h₂ : P ≫ e' ⊵ᵣ c ≫ χ = e ≫ u ⊵ᵣ a)
    (h₃ : (w ⊵ᵣ a) ⊵ᵣ c ≫ χ' = χ ≫ (w ⊵ᵣ c) ⊵ᵣ a)
    (h₄ : χ' ≫ (αᵣ z' c a).inv = (αᵣ z' a c).inv ≫ z' ⊴ᵣ β) :
    (e ≫ W ⊵ᵣ a) ≫ U ⊵ᵣ a ≫ (αᵣ z' c a).inv =
      (P ≫ (e' ≫ w ⊵ᵣ a) ⊵ᵣ c ≫ (αᵣ z' a c).inv) ≫ z' ⊴ᵣ β := by
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, h₁,
    MonoidalRightAction.comp_actionHomLeft_assoc, ← reassoc_of% h₂, ← reassoc_of% h₃, h₄]

private theorem paste_snd [MonoidalLeftAction A X] {q q' n n' : X} {a c : A}
    {L : q ⟶ n} {v : c ⊙ₗ n ⟶ n'} {S : c ⊙ₗ q ⟶ q'} {T : q' ⟶ n'}
    {σ : c ⊙ₗ (a ⊙ₗ n) ⟶ a ⊙ₗ (c ⊙ₗ n)} {σ' : c ⊙ₗ (a ⊙ₗ q) ⟶ a ⊙ₗ (c ⊙ₗ q)}
    {β : a ⊗ c ≅ c ⊗ a}
    (h₁ : S ≫ T = c ⊴ₗ L ≫ v) (h₂ : c ⊴ₗ (a ⊴ₗ L) ≫ σ = σ' ≫ a ⊴ₗ (c ⊴ₗ L))
    (h₃ : (αₗ c a q).hom ≫ σ' = β.inv ⊵ₗ q ≫ (αₗ a c q).hom) :
    (αₗ a c q).hom ≫ a ⊴ₗ S ≫ a ⊴ₗ T =
      β.hom ⊵ₗ q ≫ (αₗ c a q).hom ≫ c ⊴ₗ (a ⊴ₗ L) ≫ σ ≫ a ⊴ₗ v := by
  rw [reassoc_of% h₂, reassoc_of% h₃, MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, h₁, MonoidalLeftAction.actionHomRight_comp]

variable {k : Type*} [CommRing k] {M : Type*} [Category M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M] [Preadditive X] [Linear k X] [MonoidalLeftAction A X]
  [∀ c : A, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : A, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : A, (MonoidalLeftAction.actionLeft X c).Additive]
  [∀ c : A, (MonoidalLeftAction.actionLeft X c).Linear k]

theorem BalancedPair.pair_homMk_pair {x y z t : BalancedPair k A M X} (c : A) (u : x.fst ⟶ y.fst)
    (u' : x.snd ⟶ y.snd) (f : y.fst ⟶ z.fst ⊙ᵣ c) (g : c ⊙ₗ y.snd ⟶ z.snd) (w : z.fst ⟶ t.fst)
    (w' : z.snd ⟶ t.snd) :
    (BalancedPair.pair u u' : x ⟶ y) ≫ (BalancedPair.homMk c f g : y ⟶ z) ≫
        (BalancedPair.pair w w' : z ⟶ t) =
      BalancedPair.homMk c (u ≫ f ≫ w ⊵ᵣ c) (c ⊴ₗ u' ≫ g ≫ w') := by
  rw [BalancedPair.homMk_comp_pair, BalancedPair.pair_comp_homMk]

theorem BalancedPair.pair_pair_homMk_pair_pair {x₁ x y z t t' : BalancedPair k A M X} (c : A)
    (u₁ : x₁.fst ⟶ x.fst) (u₁' : x₁.snd ⟶ x.snd) (u : x.fst ⟶ y.fst) (u' : x.snd ⟶ y.snd)
    (f : y.fst ⟶ z.fst ⊙ᵣ c) (g : c ⊙ₗ y.snd ⟶ z.snd) (w : z.fst ⟶ t.fst) (w' : z.snd ⟶ t.snd)
    (w₁ : t.fst ⟶ t'.fst) (w₁' : t.snd ⟶ t'.snd) :
    (BalancedPair.pair u₁ u₁' : x₁ ⟶ x) ≫ (BalancedPair.pair u u' : x ⟶ y) ≫
        (BalancedPair.homMk c f g : y ⟶ z) ≫ (BalancedPair.pair w w' : z ⟶ t) ≫
          (BalancedPair.pair w₁ w₁' : t ⟶ t') =
      BalancedPair.homMk c ((u₁ ≫ u) ≫ f ≫ (w ≫ w₁) ⊵ᵣ c)
        (c ⊴ₗ (u₁' ≫ u') ≫ g ≫ w' ≫ w₁') := by
  rw [BalancedPair.pair_comp_pair, pair_homMk_pair, BalancedPair.pair_comp_homMk]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]

end Paste

section Crossing

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {M : Type*} [Category M] [MonoidalLeftAction C M]

private theorem unit_shuffle_inv (q : C) (m : M) :
    (MonoidalLeftAction.actionUnitIso (q ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) q m).inv =
      q ⊴ₗ (MonoidalLeftAction.actionUnitIso m).inv ≫ (αₗ q (𝟙_ C) m).inv ≫
        ((ρ_ q).hom ≫ (λ_ q).inv) ⊵ₗ m := by
  have h₁ : (αₗ (𝟙_ C) q m).hom ≫ (MonoidalLeftAction.actionUnitIso (q ⊙ₗ m)).hom =
      (λ_ q).hom ⊵ₗ m := (MonoidalLeftAction.leftUnitor_actionHom q m).symm
  have h₂ : (αₗ q (𝟙_ C) m).hom ≫ q ⊴ₗ (MonoidalLeftAction.actionUnitIso m).hom =
      (ρ_ q).hom ⊵ₗ m := (MonoidalLeftAction.rightUnitor_actionHom q m).symm
  rw [MonoidalLeftAction.comp_actionHomLeft, ← h₂]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc]
  rw [← cancel_mono ((λ_ q).hom ⊵ₗ m), MonoidalLeftAction.inv_hom_actionHomLeft, ← h₁]
  simp

private theorem unit_shuffle (q : C) (m : M) :
    ((λ_ q).hom ≫ (ρ_ q).inv) ⊵ₗ m ≫ (αₗ q (𝟙_ C) m).hom ≫
        q ⊴ₗ (MonoidalLeftAction.actionUnitIso m).hom =
      (αₗ (𝟙_ C) q m).hom ≫ (MonoidalLeftAction.actionUnitIso (q ⊙ₗ m)).hom := by
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    ← MonoidalLeftAction.rightUnitor_actionHom, MonoidalLeftAction.inv_hom_actionHomLeft,
    Category.comp_id, MonoidalLeftAction.leftUnitor_actionHom]

private theorem crossing_snd {x q : C} {m : M} {β : x ⊗ q ≅ q ⊗ x}
    {χ : x ⊙ₗ q ⊙ₗ 𝟙_ C ⊙ₗ m ⟶ q ⊙ₗ x ⊙ₗ 𝟙_ C ⊙ₗ m} {χ' : x ⊙ₗ q ⊙ₗ m ⟶ q ⊙ₗ x ⊙ₗ m}
    (hχ' : χ' = (αₗ x q m).inv ≫ β.hom ⊵ₗ m ≫ (αₗ q x m).hom)
    (hχ : x ⊴ₗ (q ⊴ₗ (MonoidalLeftAction.actionUnitIso m).hom) ≫ χ' =
      χ ≫ q ⊴ₗ (x ⊴ₗ (MonoidalLeftAction.actionUnitIso m).hom)) :
    x ⊴ₗ (αₗ (𝟙_ C) q m).hom ≫ x ⊴ₗ (MonoidalLeftAction.actionUnitIso (q ⊙ₗ m)).hom ≫
        (αₗ x q m).inv =
      x ⊴ₗ (((λ_ q).hom ≫ (ρ_ q).inv) ⊵ₗ m ≫ (αₗ q (𝟙_ C) m).hom) ≫
        (χ ≫ q ⊴ₗ (x ⊴ₗ (MonoidalLeftAction.actionUnitIso m).hom)) ≫
          (αₗ q x m).inv ≫ β.inv ⊵ₗ m := by
  rw [← hχ, hχ']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalLeftAction.hom_inv_actionHomLeft,
    Category.comp_id]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← unit_shuffle, Category.assoc]

variable [MonoidalRightAction D M]

private theorem crossing_fst {x q : C} {d : D} {m : M} {β : x ⊗ q ⟶ q ⊗ x}
    {e : x ⊙ₗ m ⟶ m ⊙ᵣ d} {e' : x ⊙ₗ q ⊙ₗ m ⟶ (q ⊙ₗ m) ⊙ᵣ d}
    {i : q ⊙ₗ (m ⊙ᵣ d) ⟶ (q ⊙ₗ m) ⊙ᵣ d} {i' : q ⊙ₗ ((𝟙_ C ⊙ₗ m) ⊙ᵣ d) ⟶ (q ⊙ₗ 𝟙_ C ⊙ₗ m) ⊙ᵣ d}
    (he : e' = (αₗ x q m).inv ≫ β ⊵ₗ m ≫ (αₗ q x m).hom ≫ q ⊴ₗ e ≫ i)
    (hi : q ⊴ₗ ((MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ d) ≫ i' =
      i ≫ (q ⊴ₗ (MonoidalLeftAction.actionUnitIso m).inv) ⊵ᵣ d) :
    (αₗ x q m).hom ≫ (e' ≫ (MonoidalLeftAction.actionUnitIso (q ⊙ₗ m)).inv ⊵ᵣ d) ≫
        (αₗ (𝟙_ C) q m).inv ⊵ᵣ d =
      (β ⊵ₗ m ≫ (αₗ q x m).hom) ≫
        (q ⊴ₗ (e ≫ (MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ d) ≫ i') ≫
          ((αₗ q (𝟙_ C) m).inv ≫ ((ρ_ q).hom ≫ (λ_ q).inv) ⊵ₗ m) ⊵ᵣ d := by
  subst he
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hi, ← MonoidalRightAction.comp_actionHomLeft,
    ← MonoidalRightAction.comp_actionHomLeft, unit_shuffle_inv]

end Crossing

section Tensor

variable {A : Type*} [Category A] [MonoidalCategory A] {C : Type*} [Category C]
  [MonoidalCategory C] {M : Type*} [Category M] [MonoidalLeftAction C M]

private theorem unit_unit (m : M) :
    (MonoidalLeftAction.actionUnitIso m).inv ≫
        (MonoidalLeftAction.actionUnitIso (𝟙_ C ⊙ₗ m)).inv ≫
          (αₗ (𝟙_ C) (𝟙_ C) m).inv ≫ (λ_ (𝟙_ C)).hom ⊵ₗ m =
      (MonoidalLeftAction.actionUnitIso m).inv := by
  rw [MonoidalLeftAction.leftUnitor_actionHom]
  simp

private theorem tensor_fst [MonoidalRightAction A M] {xa xb xab : C} {a b : A} {m : M}
    {μx : xa ⊗ xb ⟶ xab} {δx : xab ⟶ xa ⊗ xb} {ea : xa ⊙ₗ m ⟶ m ⊙ᵣ a}
    {ea' : xa ⊙ₗ (𝟙_ C ⊙ₗ m) ⟶ (𝟙_ C ⊙ₗ m) ⊙ᵣ a} {eb : xb ⊙ₗ m ⟶ m ⊙ᵣ b}
    {eab : xab ⊙ₗ m ⟶ m ⊙ᵣ (a ⊗ b)} {i : xa ⊙ₗ (m ⊙ᵣ b) ⟶ (xa ⊙ₗ m) ⊙ᵣ b}
    {i' : xa ⊙ₗ ((𝟙_ C ⊙ₗ m) ⊙ᵣ b) ⟶ (xa ⊙ₗ 𝟙_ C ⊙ₗ m) ⊙ᵣ b}
    (hx : μx ≫ δx = 𝟙 _)
    (he : eab = δx ⊵ₗ m ≫ (αₗ xa xb m).hom ≫ xa ⊴ₗ eb ≫ i ≫ ea ⊵ᵣ b ≫ (αᵣ m a b).inv)
    (hi : xa ⊴ₗ ((MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ b) ≫ i' =
      i ≫ (xa ⊴ₗ (MonoidalLeftAction.actionUnitIso m).inv) ⊵ᵣ b)
    (hea : xa ⊴ₗ (MonoidalLeftAction.actionUnitIso m).inv ≫ ea' =
      ea ≫ (MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ a) :
    ((αₗ xa xb m).inv ≫ μx ⊵ₗ m) ≫
        eab ≫ (MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ (a ⊗ b) =
      ((xa ⊴ₗ (eb ≫ (MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ b) ≫ i') ≫
        (ea' ≫ (MonoidalLeftAction.actionUnitIso (𝟙_ C ⊙ₗ m)).inv ⊵ᵣ a) ⊵ᵣ b ≫
          (αᵣ (𝟙_ C ⊙ₗ 𝟙_ C ⊙ₗ m) a b).inv) ≫
        ((αₗ (𝟙_ C) (𝟙_ C) m).inv ≫ (λ_ (𝟙_ C)).hom ⊵ₗ m) ⊵ᵣ (a ⊗ b) := by
  subst he
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hx, MonoidalLeftAction.id_actionHomLeft,
    Category.id_comp, Iso.inv_hom_id_assoc, reassoc_of% hi,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hea]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, unit_unit]

private theorem tensor_snd [MonoidalLeftAction A M] {a b : A} {n : M}
    {χ : b ⊙ₗ (𝟙_ C ⊙ₗ (𝟙_ C ⊙ₗ n)) ⟶ 𝟙_ C ⊙ₗ (b ⊙ₗ (𝟙_ C ⊙ₗ n))}
    (hχ : χ ≫ (MonoidalLeftAction.actionUnitIso (b ⊙ₗ (𝟙_ C ⊙ₗ n))).hom =
      b ⊴ₗ (MonoidalLeftAction.actionUnitIso (𝟙_ C ⊙ₗ n)).hom) :
    (a ⊗ b) ⊴ₗ ((αₗ (𝟙_ C) (𝟙_ C) n).inv ≫ (λ_ (𝟙_ C)).hom ⊵ₗ n) ≫
        (a ⊗ b) ⊴ₗ (MonoidalLeftAction.actionUnitIso (C := C) n).hom =
      ((αₗ a b (𝟙_ C ⊙ₗ 𝟙_ C ⊙ₗ n)).hom ≫
        a ⊴ₗ (χ ≫ 𝟙_ C ⊴ₗ (b ⊴ₗ (MonoidalLeftAction.actionUnitIso (C := C) n).hom)) ≫
          a ⊴ₗ (MonoidalLeftAction.actionUnitIso (C := C) (b ⊙ₗ n)).hom) ≫ (αₗ a b n).inv := by
  rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
    Category.assoc χ, ← MonoidalLeftAction.actionUnitIso_hom_naturality, reassoc_of% hχ,
    MonoidalLeftAction.leftUnitor_actionHom, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.tensor_actionHomRight]
  simp

end Tensor

section Comm

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {M : Type*} [Category M] [MonoidalLeftAction C M] [MonoidalRightAction D M]

private theorem comm_fst {x : C} {d q : D} {m : M} {e : x ⊙ₗ m ⟶ m ⊙ᵣ d}
    {e' : x ⊙ₗ (m ⊙ᵣ q) ⟶ (m ⊙ᵣ q) ⊙ᵣ d} {i : (x ⊙ₗ m) ⊙ᵣ q ≅ x ⊙ₗ (m ⊙ᵣ q)}
    {i₁ : (𝟙_ C ⊙ₗ m) ⊙ᵣ q ≅ 𝟙_ C ⊙ₗ (m ⊙ᵣ q)} {χ : (m ⊙ᵣ d) ⊙ᵣ q ⟶ (m ⊙ᵣ q) ⊙ᵣ d}
    {χ₁ : ((𝟙_ C ⊙ₗ m) ⊙ᵣ d) ⊙ᵣ q ⟶ ((𝟙_ C ⊙ₗ m) ⊙ᵣ q) ⊙ᵣ d}
    (he : e' = i.inv ≫ e ⊵ᵣ q ≫ χ)
    (hχ : ((MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ d) ⊵ᵣ q ≫ χ₁ =
      χ ≫ ((MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ q) ⊵ᵣ d)
    (h₁ : i₁.hom ≫ (MonoidalLeftAction.actionUnitIso (m ⊙ᵣ q)).hom =
      (MonoidalLeftAction.actionUnitIso m).hom ⊵ᵣ q) :
    ((e ≫ (MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ d) ⊵ᵣ q ≫ χ₁) ≫ i₁.hom ⊵ᵣ d =
      i.hom ≫ e' ≫ (MonoidalLeftAction.actionUnitIso (m ⊙ᵣ q)).inv ⊵ᵣ d := by
  have h : (MonoidalLeftAction.actionUnitIso m).inv ⊵ᵣ q ≫ i₁.hom =
      (MonoidalLeftAction.actionUnitIso (m ⊙ᵣ q)).inv := by
    rw [← cancel_mono (MonoidalLeftAction.actionUnitIso (m ⊙ᵣ q)).hom, Category.assoc, h₁]
    simp
  subst he
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hχ, ← MonoidalRightAction.comp_actionHomLeft, h]

private theorem comm_snd {x : C} {q : D} {n : M}
    {i : (x ⊙ₗ (𝟙_ C ⊙ₗ n)) ⊙ᵣ q ≅ x ⊙ₗ ((𝟙_ C ⊙ₗ n) ⊙ᵣ q)}
    {i' : (x ⊙ₗ n) ⊙ᵣ q ≅ x ⊙ₗ (n ⊙ᵣ q)} {i₁ : (𝟙_ C ⊙ₗ n) ⊙ᵣ q ≅ 𝟙_ C ⊙ₗ (n ⊙ᵣ q)}
    (hi : (x ⊴ₗ (MonoidalLeftAction.actionUnitIso n).hom) ⊵ᵣ q ≫ i'.hom =
      i.hom ≫ x ⊴ₗ ((MonoidalLeftAction.actionUnitIso n).hom ⊵ᵣ q))
    (h₁ : i₁.hom ≫ (MonoidalLeftAction.actionUnitIso (n ⊙ᵣ q)).hom =
      (MonoidalLeftAction.actionUnitIso n).hom ⊵ᵣ q) :
    (i.inv ≫ (x ⊴ₗ (MonoidalLeftAction.actionUnitIso n).hom) ⊵ᵣ q) ≫ i'.hom =
      x ⊴ₗ i₁.hom ≫ x ⊴ₗ (MonoidalLeftAction.actionUnitIso (n ⊙ᵣ q)).hom := by
  rw [Category.assoc, hi, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp, h₁]

end Comm

section Braiding

variable {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂}

theorem CenteredBimodule.actionAssocIso_centralLeftCross (c a : A₂.carrier) (n : N.carrier) :
    (αₗ c a n).hom ≫ (centralLeftCross C₂.central.left c (C₂.central.left.obj a).1 n).hom =
      (β_ c a).hom ⊵ₗ n ≫ (αₗ a c n).hom := by
  let F := C₂.central.left
  have h₀ : (δ F c a).f ≫ ((F.obj c).2.β (F.obj a).1).hom =
      (F.map (β_ c a).hom).f ≫ (δ F a c).f :=
    congrArg Center.Hom.f (show δ F c a ≫ (β_ (F.obj c) (F.obj a)).hom =
      F.map (β_ c a).hom ≫ δ F a c by simp [Functor.map_braiding])
  have e : ∀ c a : A₂.carrier, (αₗ c a n).hom =
      (δ F c a).f ⊵ₗ n ≫ (αₗ (F.obj c).1 (F.obj a).1 n).hom :=
    fun c a ↦ congrArg (· ⊵ₗ n ≫ _) (Category.comp_id _)
  rw [e c a, e a c]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _) ((MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
    ((congrArg (· ⊵ₗ n) h₀).trans (MonoidalLeftAction.comp_actionHomLeft _ _ _)))

theorem CenteredBimodule.centralRightCross_actionAssocIso (m : M.carrier) (a c : A₂.carrier) :
    (centralRightCross D₁.central.right m a (D₁.central.right.obj c).1).hom ≫
        (αᵣ m c a).inv =
      (αᵣ m a c).inv ≫ m ⊴ᵣ (β_ c a).inv := by
  let F := D₁.central.right
  have h₀ : ((F.obj a).2.β (F.obj c).1).hom ≫ (μ F c a).f =
      (μ F a c).f ≫ (F.map (β_ c a).inv).f :=
    (congrArg Center.Hom.f (D₁.central.right_braided a c)).symm
  have e : ∀ c a : A₂.carrier, (αᵣ m c a).inv =
      (αᵣ m (F.obj c).1 (F.obj a).1).inv ≫ m ⊴ᵣ (μ F c a).f :=
    fun c a ↦ congrArg (fun t ↦ _ ≫ m ⊴ᵣ t) (Category.id_comp _)
  rw [e c a, e a c, centralRightCross_hom]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)))).trans ?_)
  refine (congrArg (_ ≫ ·) ((MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans
    ((congrArg (m ⊴ᵣ ·) h₀).trans (MonoidalRightAction.actionHomRight_comp _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm

end Braiding

namespace CenteredBimodule

variable (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂)

/-- The middle morphism of pairs in the sources: the centred structure of `M`, balanced. -/
noncomputable def sourceMiddle (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    BalancedPair.ComponentwiseData.act
        (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) y ⟶
      BalancedPair.ComponentwiseData.act
        ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier) y :=
  BalancedPair.homMk a
    ((M.centeredRight.iso a y.fst).hom ≫ (MonoidalLeftAction.actionUnitIso y.fst).inv ⊵ᵣ a)
    ((C₂.central.left.obj a).1 ⊴ₗ (MonoidalLeftAction.actionUnitIso y.snd).hom)

variable [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]

/-- The middle morphism is natural in the object of the middle category. -/
theorem sourceMiddle_naturality_left {a a' : A₂.carrier} (f : a ⟶ a')
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    BalancedPair.pair (x := BalancedPair.ComponentwiseData.act
          (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) y)
        (y := BalancedPair.ComponentwiseData.act
          (((C₁.central.right.obj a').1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) y)
        ((C₁.central.right.map f).f ⊵ₗ y.fst) (𝟙 _) ≫ sourceMiddle M N a' y =
      sourceMiddle M N a y ≫ BalancedPair.pair (x := BalancedPair.ComponentwiseData.act
          ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier) y)
        (y := BalancedPair.ComponentwiseData.act
          ((𝟙_ C₁.carrier, (C₂.central.left.obj a').1) : C₁.carrier × C₂.carrier) y)
        (𝟙 _) ((C₂.central.left.map f).f ⊵ₗ y.snd) := by
  let l (a : A₂.carrier) : C₁.carrier × C₂.carrier := ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier)
  let r (a : A₂.carrier) : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, (C₂.central.left.obj a).1)
  refine (BalancedPair.pair_comp_homMk (x := BalancedPair.ComponentwiseData.act (l a) y)
    (y := BalancedPair.ComponentwiseData.act (l a') y)
    (z := BalancedPair.ComponentwiseData.act (r a') y) _ _ _ _ _).trans (Eq.trans ?_
      (BalancedPair.homMk_comp_pair (x := BalancedPair.ComponentwiseData.act (l a) y)
        (y := BalancedPair.ComponentwiseData.act (r a) y)
        (z := BalancedPair.ComponentwiseData.act (r a') y) _ _ _ _ _).symm)
  have hf : (C₁.central.right.map f).f ⊵ₗ y.fst ≫ (M.centeredRight.iso a' y.fst).hom ≫
        (λₗ y.fst).inv ⊵ᵣ a' =
      (((M.centeredRight.iso a y.fst).hom ≫ (λₗ y.fst).inv ⊵ᵣ a) ≫ 𝟙 _ ⊵ᵣ a) ≫
        (r a' ⊙ₗ y.fst) ⊴ᵣ f := by
    refine Eq.trans ?_ (congrArg (· ≫ _) ((congrArg (_ ≫ ·)
      (MonoidalRightAction.id_actionHomLeft _ _)).trans (Category.comp_id _)).symm)
    refine (reassoc_of% (M.centeredRight.naturality_left f y.fst)) _ |>.trans ?_
    exact (congrArg (_ ≫ ·) (MonoidalRightAction.action_exchange _ _)).trans
      (Category.assoc _ _ _).symm
  refine ((congrArg (BalancedPair.homMk a' · _) hf).trans
    (BalancedPair.homMk_natural _ _ _)).trans (congrArg (BalancedPair.homMk a _) ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    (MonoidalLeftAction.actionHomRight_id a' _)).trans (Category.id_comp _))).trans ?_
  exact (MonoidalLeftAction.action_exchange (C₂.central.left.map f).f (λₗ y.snd).hom).symm

variable [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]

/-- The middle morphism commutes with morphisms of pairs. -/
theorem sourceMiddle_natural (a : A₂.carrier)
    {y z : BalancedPair k A₂.carrier M.carrier N.carrier} (f : y ⟶ z) :
    (sourcePairData M N).map
        (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) f ≫
        sourceMiddle M N a z =
      sourceMiddle M N a y ≫ (sourcePairData M N).map
        ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier) f := by
  induction f using BalancedPair.induction with
  | zero => simp
  | add f f' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c u v r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp,
      BalancedPair.ComponentwiseData.map_homMk, sourceMiddle]
    congr 1
    let l : C₁.carrier × C₂.carrier := ((C₁.central.right.obj a).1, 𝟙_ C₂.carrier)
    let r : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, (C₂.central.left.obj a).1)
    refine (BalancedPair.homMk_comp_homMk (x := BalancedPair.ComponentwiseData.act l y)
      (y := BalancedPair.ComponentwiseData.act l z)
      (z := BalancedPair.ComponentwiseData.act r z) _ _ _ _ _ _).trans (Eq.trans ?_
        (BalancedPair.homMk_comp_homMk (x := BalancedPair.ComponentwiseData.act l y)
          (y := BalancedPair.ComponentwiseData.act r y)
          (z := BalancedPair.ComponentwiseData.act r z) _ _ _ _ _ _).symm)
    have hf : ((M.centeredRight.iso a y.fst).hom ≫
          (MonoidalLeftAction.actionUnitIso y.fst).inv ⊵ᵣ a) ≫
          (r ⊴ₗ u ≫ ((sourcePairData M N).fstIso r z.fst c).hom) ⊵ᵣ a ≫
            (αᵣ (r ⊙ₗ z.fst) c a).inv =
        ((l ⊴ₗ u ≫ ((sourcePairData M N).fstIso l z.fst c).hom) ≫
          ((M.centeredRight.iso a z.fst).hom ≫
            (MonoidalLeftAction.actionUnitIso z.fst).inv ⊵ᵣ a) ⊵ᵣ c ≫
              (αᵣ (r ⊙ₗ z.fst) a c).inv) ≫ (r ⊙ₗ z.fst) ⊴ᵣ (β_ c a).inv := by
      refine paste_fst (u := u) (w := (λₗ z.fst).inv) (χ := (centralRightCross D₁.central.right
          z.fst a (D₁.central.right.obj c).1).hom)
        (χ' := (centralRightCross D₁.central.right (r ⊙ₗ z.fst) a (D₁.central.right.obj c).1).hom)
        ?_ ?_ ?_ ?_
      · rw [Iso.inv_comp_eq]
        have h := (sourcePairData M N).fstIso_unit_left z.fst c
        have h' : ((sourcePairData M N).fstIso r z.fst c).hom =
            (λₗ (z.fst ⊙ᵣ c)).hom ≫ (λₗ z.fst).inv ⊵ᵣ c :=
          ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
            (MonoidalRightAction.hom_inv_actionHomLeft (λₗ z.fst) c).symm)).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))
        refine (congrArg (_ ≫ ·) h').trans ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (MonoidalLeftAction.actionUnitIso_hom_naturality u).symm).trans (Category.assoc _ _ _))
      · refine Eq.trans ?_ (M.centeredRight.naturality_right a u)
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (M.centeredRight.iso_right_action a z.fst (D₁.central.right.obj c).1).symm
      · exact centralRightCross_naturality_left D₁.central.right _ a _
      · exact centralRightCross_actionAssocIso (r ⊙ₗ z.fst) a c
    refine Eq.trans ?_ (congrArg (BalancedPair.homMk (c ⊗ a) · _) hf.symm)
    refine Eq.trans ?_ (BalancedPair.homMk_natural _ _ _).symm
    refine congrArg (BalancedPair.homMk (a ⊗ c) _) ?_
    refine Eq.trans ?_ (paste_snd (a := a) (c := c) (L := (λₗ y.snd).hom) (v := v)
      (S := ((sourcePairData M N).sndIso c l y.snd).hom)
      (T := l ⊴ₗ v ≫ (λₗ z.snd).hom)
      (σ := (centralLeftCross C₂.central.left c (C₂.central.left.obj a).1 y.snd).hom)
      (σ' := (centralLeftCross C₂.central.left c (C₂.central.left.obj a).1 (l ⊙ₗ y.snd)).hom)
      (β := (β_ c a).symm) ?_ ?_ ?_)
    · refine congrArg (_ ≫ ·) ?_
      refine ((congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_comp _ _ _)).trans
        (Category.assoc _ _ _)).trans ?_
      exact congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm
    · refine (congrArg (_ ≫ ·) (MonoidalLeftAction.actionUnitIso_hom_naturality v).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) ?_)
      exact (sourcePairData M N).sndIso_unit_left c y.snd
    · exact centralLeftCross_naturality_right C₂.central.left c _ _
    · exact actionAssocIso_centralLeftCross c a _

/-- The middle morphism crosses translations by the half-braidings. -/
theorem sourceMiddle_crossing (b : A₂.carrier) (p : C₁.carrier × C₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (sourcePairData M N).action k
    (αₗ ((((C₁.central.right.obj b).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier)) p y).hom ≫
        sourceMiddle M N b (p ⊙ₗ y) ≫
          (αₗ ((𝟙_ C₁.carrier, (C₂.central.left.obj b).1) : C₁.carrier × C₂.carrier) p y).inv =
      (((C₁.central.right.obj b).2.β p.1).hom ×ₘ ((𝟙_ (DrinfeldCenter C₂.carrier)).2.β p.2).hom :
          (((C₁.central.right.obj b).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) ⊗ p ⟶
            p ⊗ ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier)) ⊵ₗ y ≫
        (αₗ p _ y).hom ≫ (sourcePairData M N).map p (sourceMiddle M N b y) ≫ (αₗ p _ y).inv ≫
          (((𝟙_ (DrinfeldCenter C₁.carrier)).2.β p.1).inv ×ₘ
              ((C₂.central.left.obj b).2.β p.2).inv :
            p ⊗ ((𝟙_ C₁.carrier, (C₂.central.left.obj b).1) : C₁.carrier × C₂.carrier) ⟶
              (𝟙_ C₁.carrier, (C₂.central.left.obj b).1) ⊗ p) ⊵ₗ y := by
  refine (BalancedPair.pair_homMk_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) (t := ⟨_, _⟩)
    b _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (fun t ↦ _ ≫ _ ≫ t ≫ _)
    ((sourcePairData M N).map_homMk p b _ _)).symm
  refine Eq.trans ?_ (BalancedPair.pair_pair_homMk_pair_pair (x₁ := ⟨_, _⟩) (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) (t := ⟨_, _⟩) (t' := ⟨_, _⟩) b _ _ _ _ _ _ _ _ _ _).symm
  congr 1
  · exact crossing_fst (M.centeredRight.iso_left_action b p.1 y.fst)
      ((sourcePairData M N).fstIso_naturality_middle p (λₗ y.fst).inv b)
  · exact crossing_snd (β := (C₂.central.left.obj b).2.β p.2) rfl
      (centralLeftCross_naturality_right C₂.central.left b p.2 (λₗ y.snd).hom)

/-- The middle morphism is multiplicative. -/
theorem sourceMiddle_tensor (a b : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (sourcePairData M N).action k
    (αₗ (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier)
          ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier) y).inv ≫
        ((μ C₁.central.right a b).f ×ₘ (λ_ (𝟙_ C₂.carrier)).hom :
          (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) ⊗
              ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier) ⟶
            ((C₁.central.right.obj (a ⊗ b)).1, 𝟙_ C₂.carrier)) ⊵ₗ y ≫
          sourceMiddle M N (a ⊗ b) y =
      (sourcePairData M N).map
          (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier)
          (sourceMiddle M N b y) ≫
        sourceMiddle M N a (((𝟙_ C₁.carrier, (C₂.central.left.obj b).1) :
            C₁.carrier × C₂.carrier) ⊙ₗ y) ≫
          (αₗ ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier)
              (𝟙_ C₁.carrier, (C₂.central.left.obj b).1) y).inv ≫
            ((λ_ (𝟙_ C₁.carrier)).hom ×ₘ (μ C₂.central.left a b).f :
              ((𝟙_ C₁.carrier, (C₂.central.left.obj a).1) : C₁.carrier × C₂.carrier) ⊗
                  (𝟙_ C₁.carrier, (C₂.central.left.obj b).1) ⟶
                (𝟙_ C₁.carrier, (C₂.central.left.obj (a ⊗ b)).1)) ⊵ₗ y := by
  refine ((congrArg (fun t ↦ _ ≫ t) (BalancedPair.pair_comp_homMk (x := ⟨_, _⟩) (y := ⟨_, _⟩)
    (z := ⟨_, _⟩) _ _ (a ⊗ b) _ _)).trans (BalancedPair.pair_comp_homMk (x := ⟨_, _⟩)
      (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ (a ⊗ b) _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) ((sourcePairData M N).map_homMk _ b _ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
    (BalancedPair.homMk_comp_homMk (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) b _ _ a _ _)
    (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).symm
  refine Eq.trans ?_ (BalancedPair.homMk_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩)
    (a ⊗ b) _ _ _ _).symm
  congr 1
  · refine (Category.assoc _ _ _).symm.trans (tensor_fst (δx := (δ C₁.central.right a b).f)
      (congrArg Center.Hom.f (Functor.Monoidal.μ_δ C₁.central.right a b))
      ((M.centeredRight.iso_tensor a b y.fst).trans ?_)
      ((sourcePairData M N).fstIso_naturality_middle
        (((C₁.central.right.obj a).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) (λₗ y.fst).inv b)
      (M.centeredRight.naturality_right a (λₗ y.fst).inv))
    have e : (αᵣ y.fst a b).inv = (αᵣ y.fst (D₁.central.right.obj a).1
        (D₁.central.right.obj b).1).inv ≫ y.fst ⊴ᵣ (μ D₁.central.right a b).f :=
      congrArg (fun t ↦ _ ≫ y.fst ⊴ᵣ t) (Category.id_comp _)
    exact congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ t) e.symm
  · refine (Category.assoc _ _ _).symm.trans ?_
    have e : (αₗ a b y.snd).inv = (αₗ (C₂.central.left.obj a).1 (C₂.central.left.obj b).1
        y.snd).inv ≫ (μ C₂.central.left a b).f ⊵ₗ y.snd :=
      congrArg (fun t ↦ _ ≫ t ⊵ₗ y.snd) (Category.id_comp _)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) e)
    refine (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm).trans ?_
    exact tensor_snd ((sourcePairData M N).sndIso_unit_left b _)

variable [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
    (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]

/-- The commutation of translations by a pair in the sources and one in the targets. -/
noncomputable def pairCommHom (p : C₁.carrier × C₂.carrier)
    (q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ) (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    BalancedPair.ComponentwiseData.act q (BalancedPair.ComponentwiseData.act p y) ⟶
      BalancedPair.ComponentwiseData.act p (BalancedPair.ComponentwiseData.act q y) :=
  BalancedPair.pair (BimoduleCategory.middle k p.1 y.fst q.unmop.1).hom
    (BimoduleCategory.middle k p.2 y.snd q.unmop.2).hom

omit [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k] in
/-- The middle morphism commutes with translations by pairs in the targets. -/
theorem sourceMiddle_comm (b : A₂.carrier) (q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    (targetPairData M N).map q (sourceMiddle M N b y) ≫
        pairCommHom M N ((𝟙_ C₁.carrier, (C₂.central.left.obj b).1) : C₁.carrier × C₂.carrier) q y =
      pairCommHom M N (((C₁.central.right.obj b).1, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) q y ≫
        sourceMiddle M N b (BalancedPair.ComponentwiseData.act q y) := by
  refine (congrArg (· ≫ _) ((targetPairData M N).map_homMk q b _ _)).trans
    ((BalancedPair.homMk_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) b _ _ _ _).trans
      (Eq.trans ?_ (BalancedPair.pair_comp_homMk (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _
        b _ _).symm))
  congr 1
  · exact comm_fst (M.centeredRight.iso_right_action b y.fst q.unmop.1)
      (centralRightCross_naturality_left D₁.central.right (λₗ y.fst).inv b q.unmop.1)
      (BimoduleCategory.triangle_left y.fst q.unmop.1)
  · exact comm_snd
      (BimoduleCategory.middle_naturality (C₂.central.left.obj b).1 (λₗ y.snd).hom q.unmop.2)
      (BimoduleCategory.triangle_left y.snd q.unmop.2)

end CenteredBimodule

end Canon
