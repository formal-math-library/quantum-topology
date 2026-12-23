import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.PairMiddle

/-!
# Middle morphisms of componentwise right actions

On balanced pairs over the middle braided category, the two images of that category in pairs of
targets act through morphisms built from the balancing and a centred structure. They are natural,
multiplicative, cross translations by the half-braidings and commute with those by pairs of sources.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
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

private theorem paste_fst [MonoidalRightAction A X] {Y y z z₁ Y₁ : X} {a c : A} {W : y ⟶ Y}
    {U : Y ⟶ z₁ ⊙ᵣ c} {w : z ⟶ z₁} {u : y ⟶ z ⊙ᵣ c} {P : y ⊙ᵣ a ⟶ Y₁} {e : Y₁ ⟶ (z₁ ⊙ᵣ a) ⊙ᵣ c}
    {χ' : (z₁ ⊙ᵣ c) ⊙ᵣ a ⟶ (z₁ ⊙ᵣ a) ⊙ᵣ c} {β : c ⊗ a ⟶ a ⊗ c}
    (h₁ : W ≫ U = u ≫ w ⊵ᵣ c) (h₂ : P ≫ e = ((u ≫ w ⊵ᵣ c) ⊵ᵣ a) ≫ χ')
    (h₄ : χ' ≫ (αᵣ z₁ a c).inv = (αᵣ z₁ c a).inv ≫ z₁ ⊴ᵣ β) :
    P ≫ e ≫ (αᵣ z₁ a c).inv =
      (W ⊵ᵣ a ≫ U ⊵ᵣ a ≫ (αᵣ z₁ c a).inv) ≫ z₁ ⊴ᵣ β := by
  rw [reassoc_of% h₂, h₄, ← MonoidalRightAction.comp_actionHomLeft_assoc, h₁, Category.assoc]

private theorem paste_snd [MonoidalLeftAction A X] {q n n' e₀ e₁ : X} {a c : A}
    {L : q ⟶ n} {v : c ⊙ₗ n ⟶ n'} {S : c ⊙ₗ q ⟶ e₀} {T : e₀ ⟶ n'}
    {e : a ⊙ₗ n' ⟶ e₁} {σ : a ⊙ₗ (c ⊙ₗ q) ⟶ c ⊙ₗ (a ⊙ₗ q)}
    {σ₁ : a ⊙ₗ (c ⊙ₗ n) ⟶ c ⊙ₗ (a ⊙ₗ n)} {rest : c ⊙ₗ (a ⊙ₗ n) ⟶ e₁}
    {β : a ⊗ c ≅ c ⊗ a}
    (h₁ : S ≫ T = c ⊴ₗ L ≫ v) (h₂ : a ⊴ₗ (c ⊴ₗ L) ≫ σ₁ = σ ≫ c ⊴ₗ (a ⊴ₗ L))
    (h₃ : (αₗ a c q).hom ≫ σ = β.hom ⊵ₗ q ≫ (αₗ c a q).hom) (h₄ : a ⊴ₗ v ≫ e = σ₁ ≫ rest) :
    (αₗ c a q).hom ≫ c ⊴ₗ (a ⊴ₗ L) ≫ rest =
      β.inv ⊵ₗ q ≫ (αₗ a c q).hom ≫ (a ⊴ₗ S ≫ a ⊴ₗ T) ≫ e := by
  rw [← MonoidalLeftAction.actionHomRight_comp, h₁, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, h₄, reassoc_of% h₂, reassoc_of% h₃,
    MonoidalLeftAction.inv_hom_actionHomLeft_assoc]

end Paste

section Tensor

variable {A : Type*} [Category A] [MonoidalCategory A] {D : Type*} [Category D]
  [MonoidalCategory D] {M : Type*} [Category M] [MonoidalRightAction D M]

private theorem unit_unit (m : M) :
    (αᵣ m (𝟙_ D) (𝟙_ D)).inv ≫ m ⊴ᵣ (λ_ (𝟙_ D)).hom ≫
        (MonoidalRightAction.actionUnitIso m).hom =
      (MonoidalRightAction.actionUnitIso (m ⊙ᵣ 𝟙_ D)).hom ≫
        (MonoidalRightAction.actionUnitIso m).hom := by
  simp [MonoidalRightAction.actionHom_leftUnitor,
    MonoidalRightAction.actionUnitIso_hom_naturality]

private theorem tensor_fst [MonoidalRightAction A M] {a b : A} {m : M}
    {χ : ((m ⊙ᵣ 𝟙_ D) ⊙ᵣ a) ⊙ᵣ 𝟙_ D ⟶ ((m ⊙ᵣ 𝟙_ D) ⊙ᵣ 𝟙_ D) ⊙ᵣ a}
    (hχ : χ ≫ (MonoidalRightAction.actionUnitIso (m ⊙ᵣ 𝟙_ D)).hom ⊵ᵣ a =
      (MonoidalRightAction.actionUnitIso ((m ⊙ᵣ 𝟙_ D) ⊙ᵣ a)).hom) :
    (αᵣ m a b).inv ≫ (MonoidalRightAction.actionUnitIso (C := D) m).inv ⊵ᵣ (a ⊗ b) =
      ((MonoidalRightAction.actionUnitIso (C := D) (m ⊙ᵣ a)).inv ⊵ᵣ b ≫
        (((MonoidalRightAction.actionUnitIso (C := D) m).inv ⊵ᵣ a) ⊵ᵣ 𝟙_ D ≫ χ) ⊵ᵣ b ≫
          (αᵣ ((m ⊙ᵣ 𝟙_ D) ⊙ᵣ 𝟙_ D) a b).inv) ≫
        ((αᵣ m (𝟙_ D) (𝟙_ D)).inv ≫ m ⊴ᵣ (λ_ (𝟙_ D)).hom) ⊵ᵣ (a ⊗ b) := by
  have h : (MonoidalRightAction.actionUnitIso (C := D) m).inv ≫
      (MonoidalRightAction.actionUnitIso (C := D) (m ⊙ᵣ 𝟙_ D)).inv ≫
        (αᵣ m (𝟙_ D) (𝟙_ D)).inv ≫ m ⊴ᵣ (λ_ (𝟙_ D)).hom =
      (MonoidalRightAction.actionUnitIso m).inv := by
    rw [← cancel_mono (MonoidalRightAction.actionUnitIso m).hom]
    simp
  have h' : (MonoidalRightAction.actionUnitIso (C := D) (m ⊙ᵣ a)).inv ≫
      ((MonoidalRightAction.actionUnitIso (C := D) m).inv ⊵ᵣ a) ⊵ᵣ 𝟙_ D ≫ χ =
      ((MonoidalRightAction.actionUnitIso (C := D) m).inv ≫
        (MonoidalRightAction.actionUnitIso (C := D) (m ⊙ᵣ 𝟙_ D)).inv) ⊵ᵣ a := by
    rw [MonoidalRightAction.comp_actionHomLeft, Iso.inv_comp_eq,
      ← cancel_mono ((MonoidalRightAction.actionUnitIso (m ⊙ᵣ 𝟙_ D)).hom ⊵ᵣ a)]
    simp [hχ]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, h']
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc]
  simp only [← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft, h]

private theorem tensor_snd [MonoidalLeftAction A M] {a b : A} {ga gb gab : D} {n : M}
    {μg : ga ⊗ gb ⟶ gab} {ea : a ⊙ₗ n ⟶ n ⊙ᵣ ga} {eb : b ⊙ₗ n ⟶ n ⊙ᵣ gb}
    {eb' : b ⊙ₗ (n ⊙ᵣ 𝟙_ D) ⟶ (n ⊙ᵣ 𝟙_ D) ⊙ᵣ gb} {eab : (a ⊗ b) ⊙ₗ n ⟶ n ⊙ᵣ gab}
    {i : a ⊙ₗ ((n ⊙ᵣ 𝟙_ D) ⊙ᵣ gb) ⟶ (a ⊙ₗ (n ⊙ᵣ 𝟙_ D)) ⊙ᵣ gb}
    {i' : a ⊙ₗ (n ⊙ᵣ gb) ⟶ (a ⊙ₗ n) ⊙ᵣ gb}
    (he : eab = (αₗ a b n).hom ≫ a ⊴ₗ eb ≫ i' ≫ ea ⊵ᵣ gb ≫ (αᵣ n ga gb).inv ≫ n ⊴ᵣ μg)
    (hi : a ⊴ₗ ((MonoidalRightAction.actionUnitIso n).hom ⊵ᵣ gb) ≫ i' =
      i ≫ (a ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom) ⊵ᵣ gb)
    (heb : b ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom ≫ eb =
      eb' ≫ (MonoidalRightAction.actionUnitIso n).hom ⊵ᵣ gb) :
    (a ⊗ b) ⊴ₗ ((αᵣ n (𝟙_ D) (𝟙_ D)).inv ≫ n ⊴ᵣ (λ_ (𝟙_ D)).hom) ≫
        (a ⊗ b) ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom ≫ eab =
      ((αₗ a b ((n ⊙ᵣ 𝟙_ D) ⊙ᵣ 𝟙_ D)).hom ≫
        a ⊴ₗ (b ⊴ₗ (MonoidalRightAction.actionUnitIso (n ⊙ᵣ 𝟙_ D)).hom ≫ eb') ≫
          i ≫ (a ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom ≫ ea) ⊵ᵣ gb) ≫
        (αᵣ n ga gb).inv ≫ n ⊴ᵣ μg := by
  subst he
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← reassoc_of% hi, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, Category.assoc, unit_unit,
    ← heb, ← MonoidalLeftAction.actionHomRight_comp_assoc b]
  simp [MonoidalLeftAction.tensor_actionHomRight]

end Tensor

section Crossing

variable {A : Type*} [Category A] [MonoidalCategory A] {D : Type*} [Category D]
  [MonoidalCategory D] {M : Type*} [Category M] [MonoidalRightAction D M]

private theorem unit_shuffle (m : M) (q : D) :
    (MonoidalRightAction.actionUnitIso m).inv ⊵ᵣ q ≫ (αᵣ m (𝟙_ D) q).inv =
      (MonoidalRightAction.actionUnitIso (m ⊙ᵣ q)).inv ≫ (αᵣ m q (𝟙_ D)).inv ≫
        m ⊴ᵣ ((ρ_ q).hom ≫ (λ_ q).inv) := by
  have h₁ : m ⊴ᵣ (λ_ q).hom = (αᵣ m (𝟙_ D) q).hom ≫
      (MonoidalRightAction.actionUnitIso m).hom ⊵ᵣ q := MonoidalRightAction.actionHom_leftUnitor q m
  have h₂ : m ⊴ᵣ (ρ_ q).hom = (αᵣ m q (𝟙_ D)).hom ≫
      (MonoidalRightAction.actionUnitIso (m ⊙ᵣ q)).hom :=
    MonoidalRightAction.actionHom_rightUnitor q m
  rw [← cancel_mono (m ⊴ᵣ (λ_ q).hom)]
  simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
    Category.comp_id]
  rw [h₁, h₂]
  simp

private theorem crossing_fst {x q : D} {m : M} {β : x ⊗ q ⟶ q ⊗ x}
    {χ' : ((m ⊙ᵣ 𝟙_ D) ⊙ᵣ x) ⊙ᵣ q ⟶ ((m ⊙ᵣ 𝟙_ D) ⊙ᵣ q) ⊙ᵣ x}
    (hn : ((MonoidalRightAction.actionUnitIso m).inv ⊵ᵣ x) ⊵ᵣ q ≫ χ' =
      ((αᵣ m x q).inv ≫ m ⊴ᵣ β ≫ (αᵣ m q x).hom) ≫
        ((MonoidalRightAction.actionUnitIso m).inv ⊵ᵣ q) ⊵ᵣ x) :
    (αᵣ m x q).hom ≫ (((MonoidalRightAction.actionUnitIso m).inv ⊵ᵣ x) ⊵ᵣ q ≫ χ') ≫
        (αᵣ m (𝟙_ D) q).inv ⊵ᵣ x =
      (m ⊴ᵣ β ≫ (αᵣ m q x).hom) ≫ (MonoidalRightAction.actionUnitIso (m ⊙ᵣ q)).inv ⊵ᵣ x ≫
        ((αᵣ m q (𝟙_ D)).inv ≫ m ⊴ᵣ ((ρ_ q).hom ≫ (λ_ q).inv)) ⊵ᵣ x := by
  simp only [Category.assoc] at hn ⊢
  rw [reassoc_of% hn, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
    ← MonoidalRightAction.comp_actionHomLeft, unit_shuffle]

private theorem crossing_snd [MonoidalLeftAction A M] {b : A} {gb q : D} {n : M}
    {β : gb ⊗ q ≅ q ⊗ gb} {e : b ⊙ₗ n ⟶ n ⊙ᵣ gb} {e' : b ⊙ₗ (n ⊙ᵣ q) ⟶ (n ⊙ᵣ q) ⊙ᵣ gb}
    {i : b ⊙ₗ (n ⊙ᵣ q) ⟶ (b ⊙ₗ n) ⊙ᵣ q}
    {i' : b ⊙ₗ ((n ⊙ᵣ 𝟙_ D) ⊙ᵣ q) ⟶ (b ⊙ₗ (n ⊙ᵣ 𝟙_ D)) ⊙ᵣ q}
    (he : e' = i ≫ e ⊵ᵣ q ≫ (αᵣ n gb q).inv ≫ n ⊴ᵣ β.hom ≫ (αᵣ n q gb).hom)
    (hi : b ⊴ₗ ((MonoidalRightAction.actionUnitIso n).hom ⊵ᵣ q) ≫ i =
      i' ≫ (b ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom) ⊵ᵣ q) :
    b ⊴ₗ (αᵣ n (𝟙_ D) q).hom ≫
        (i' ≫ (b ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom ≫ e) ⊵ᵣ q) ≫ (αᵣ n gb q).inv =
      b ⊴ₗ (n ⊴ᵣ ((λ_ q).hom ≫ (ρ_ q).inv) ≫ (αᵣ n q (𝟙_ D)).hom) ≫
        (b ⊴ₗ (MonoidalRightAction.actionUnitIso (n ⊙ᵣ q)).hom ≫ e') ≫
          (αᵣ n q gb).inv ≫ n ⊴ᵣ β.inv := by
  subst he
  have h₁ : n ⊴ᵣ (λ_ q).hom = (αᵣ n (𝟙_ D) q).hom ≫
      (MonoidalRightAction.actionUnitIso n).hom ⊵ᵣ q := MonoidalRightAction.actionHom_leftUnitor q n
  have h₂ : n ⊴ᵣ (ρ_ q).hom = (αᵣ n q (𝟙_ D)).hom ≫
      (MonoidalRightAction.actionUnitIso (n ⊙ᵣ q)).hom :=
    MonoidalRightAction.actionHom_rightUnitor q n
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id_assoc,
    MonoidalRightAction.actionHomRight_hom_inv, Category.comp_id]
  rw [← reassoc_of% hi, ← MonoidalLeftAction.actionHomRight_comp_assoc, ← h₁,
    ← MonoidalLeftAction.actionHomRight_comp_assoc]
  congr 2
  rw [Category.assoc, ← h₂, ← MonoidalRightAction.actionHomRight_comp]
  simp

end Crossing

section Comm

variable {A : Type*} [Category A] [MonoidalCategory A] {C : Type*} [Category C]
  [MonoidalCategory C] {D : Type*} [Category D] [MonoidalCategory D] {M : Type*} [Category M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M]

private theorem comm_fst {x : C} {d : D} {m : M}
    {i : (x ⊙ₗ m) ⊙ᵣ d ≅ x ⊙ₗ (m ⊙ᵣ d)}
    {i₀ : (x ⊙ₗ (m ⊙ᵣ 𝟙_ D)) ⊙ᵣ d ≅ x ⊙ₗ ((m ⊙ᵣ 𝟙_ D) ⊙ᵣ d)}
    {i₁ : (x ⊙ₗ m) ⊙ᵣ 𝟙_ D ≅ x ⊙ₗ (m ⊙ᵣ 𝟙_ D)}
    (hi : (x ⊴ₗ (MonoidalRightAction.actionUnitIso m).inv) ⊵ᵣ d ≫ i₀.hom =
      i.hom ≫ x ⊴ₗ ((MonoidalRightAction.actionUnitIso m).inv ⊵ᵣ d))
    (h₁ : i₁.hom ≫ x ⊴ₗ (MonoidalRightAction.actionUnitIso m).hom =
      (MonoidalRightAction.actionUnitIso (x ⊙ₗ m)).hom) :
    i.hom ≫ x ⊴ₗ ((MonoidalRightAction.actionUnitIso m).inv ⊵ᵣ d) ≫ i₀.inv =
      (MonoidalRightAction.actionUnitIso (x ⊙ₗ m)).inv ⊵ᵣ d ≫ i₁.hom ⊵ᵣ d := by
  have h : (MonoidalRightAction.actionUnitIso (x ⊙ₗ m)).inv ≫ i₁.hom =
      x ⊴ₗ (MonoidalRightAction.actionUnitIso m).inv := by
    rw [Iso.inv_comp_eq, ← h₁, Category.assoc, MonoidalLeftAction.actionHomRight_hom_inv,
      Category.comp_id]
  rw [← reassoc_of% hi, Iso.hom_inv_id, Category.comp_id, ← MonoidalRightAction.comp_actionHomLeft,
    h]

private theorem comm_snd [MonoidalLeftAction A M] {b : A} {x : C} {gb : D} {n : M}
    {e : b ⊙ₗ n ⟶ n ⊙ᵣ gb} {e' : b ⊙ₗ (x ⊙ₗ n) ⟶ (x ⊙ₗ n) ⊙ᵣ gb}
    {σ : b ⊙ₗ (x ⊙ₗ n) ⟶ x ⊙ₗ (b ⊙ₗ n)}
    {σ' : b ⊙ₗ (x ⊙ₗ (n ⊙ᵣ 𝟙_ D)) ⟶ x ⊙ₗ (b ⊙ₗ (n ⊙ᵣ 𝟙_ D))}
    {i : (x ⊙ₗ n) ⊙ᵣ gb ≅ x ⊙ₗ (n ⊙ᵣ gb)} {i₁ : (x ⊙ₗ n) ⊙ᵣ 𝟙_ D ≅ x ⊙ₗ (n ⊙ᵣ 𝟙_ D)}
    (he : e' = σ ≫ x ⊴ₗ e ≫ i.inv)
    (hσ : b ⊴ₗ (x ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom) ≫ σ =
      σ' ≫ x ⊴ₗ (b ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom))
    (h₁ : i₁.hom ≫ x ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom =
      (MonoidalRightAction.actionUnitIso (x ⊙ₗ n)).hom) :
    b ⊴ₗ i₁.hom ≫ σ' ≫ x ⊴ₗ (b ⊴ₗ (MonoidalRightAction.actionUnitIso n).hom ≫ e) =
      (b ⊴ₗ (MonoidalRightAction.actionUnitIso (x ⊙ₗ n)).hom ≫ e') ≫ i.hom := by
  subst he
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    MonoidalLeftAction.actionHomRight_comp]
  rw [← h₁, MonoidalLeftAction.actionHomRight_comp, Category.assoc, reassoc_of% hσ]

end Comm

namespace CenteredBimodule

variable (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂)

/-- The middle morphism of pairs in the targets: the balancing, then the centred structure of
`N`. -/
noncomputable def targetMiddle (a : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    BalancedPair.ComponentwiseData.act
        (mop (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier)) y ⟶
      BalancedPair.ComponentwiseData.act
        (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) : D₁.carrier × D₂.carrier)) y :=
  BalancedPair.homMk a ((MonoidalRightAction.actionUnitIso y.fst).inv ⊵ᵣ a)
    ((C₂.central.left.obj a).1 ⊴ₗ (MonoidalRightAction.actionUnitIso y.snd).hom ≫
      (N.centeredLeft.iso a y.snd).hom)

variable [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]

/-- The middle morphism is natural in the object of the middle category. -/
theorem targetMiddle_naturality_left {a a' : A₂.carrier} (f : a ⟶ a')
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    BalancedPair.pair (x := BalancedPair.ComponentwiseData.act
          (mop (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier)) y)
        (y := BalancedPair.ComponentwiseData.act
          (mop (((D₁.central.right.obj a').1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier)) y)
        (y.fst ⊴ᵣ (D₁.central.right.map f).f :
          y.fst ⊙ᵣ (D₁.central.right.obj a).1 ⟶ y.fst ⊙ᵣ (D₁.central.right.obj a').1) (𝟙 _) ≫
        targetMiddle M N a' y =
      targetMiddle M N a y ≫ BalancedPair.pair (x := BalancedPair.ComponentwiseData.act
          (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) : D₁.carrier × D₂.carrier)) y)
        (y := BalancedPair.ComponentwiseData.act
          (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj a').1) : D₁.carrier × D₂.carrier)) y)
        (𝟙 _) (y.snd ⊴ᵣ (D₂.central.left.map f).f :
          y.snd ⊙ᵣ (D₂.central.left.obj a).1 ⟶ y.snd ⊙ᵣ (D₂.central.left.obj a').1) := by
  let l (a : A₂.carrier) : (D₁.carrier × D₂.carrier)ᴹᵒᵖ :=
    mop ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)
  let r (a : A₂.carrier) : (D₁.carrier × D₂.carrier)ᴹᵒᵖ :=
    mop (𝟙_ D₁.carrier, (D₂.central.left.obj a).1)
  refine (BalancedPair.pair_comp_homMk (x := BalancedPair.ComponentwiseData.act (l a) y)
    (y := BalancedPair.ComponentwiseData.act (l a') y)
    (z := BalancedPair.ComponentwiseData.act (r a') y) _ _ _ _ _).trans (Eq.trans ?_
      (BalancedPair.homMk_comp_pair (x := BalancedPair.ComponentwiseData.act (l a) y)
        (y := BalancedPair.ComponentwiseData.act (r a) y)
        (z := BalancedPair.ComponentwiseData.act (r a') y) _ _ _ _ _).symm)
  have hf : y.fst ⊴ᵣ (D₁.central.right.map f).f ≫
        (MonoidalRightAction.actionUnitIso y.fst).inv ⊵ᵣ a' =
      ((MonoidalRightAction.actionUnitIso y.fst).inv ⊵ᵣ a ≫ 𝟙 _ ⊵ᵣ a) ≫
        (y.fst ⊙ᵣ 𝟙_ D₁.carrier) ⊴ᵣ f :=
    (MonoidalRightAction.action_exchange _ _).trans (congrArg (· ≫ _) ((congrArg (_ ≫ ·)
      (MonoidalRightAction.id_actionHomLeft _ _)).trans (Category.comp_id _)).symm)
  refine ((congrArg (BalancedPair.homMk a' · _) hf).trans
    (BalancedPair.homMk_natural _ _ _)).trans (congrArg (BalancedPair.homMk a _) ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    (MonoidalLeftAction.actionHomRight_id a' _)).trans (Category.id_comp _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (MonoidalLeftAction.action_exchange (C₂.central.left.map f).f
    (MonoidalRightAction.actionUnitIso y.snd).hom).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (N.centeredLeft.naturality_left f
    y.snd)).trans (Category.assoc _ _ _).symm)

variable [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
    (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]

/-- The middle morphism commutes with morphisms of pairs. -/
theorem targetMiddle_natural (a : A₂.carrier)
    {y z : BalancedPair k A₂.carrier M.carrier N.carrier} (f : y ⟶ z) :
    (targetPairData M N).map
        (mop (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier)) f ≫
        targetMiddle M N a z =
      targetMiddle M N a y ≫ (targetPairData M N).map
        (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) : D₁.carrier × D₂.carrier)) f := by
  induction f using BalancedPair.induction with
  | zero => simp
  | add f f' h h' => simp [Preadditive.comp_add, Preadditive.add_comp, h, h']
  | mk c u v r =>
    simp only [map_smul, Linear.comp_smul, Linear.smul_comp,
      BalancedPair.ComponentwiseData.map_homMk, targetMiddle]
    congr 1
    let l : (D₁.carrier × D₂.carrier)ᴹᵒᵖ := mop ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)
    let r : (D₁.carrier × D₂.carrier)ᴹᵒᵖ := mop (𝟙_ D₁.carrier, (D₂.central.left.obj a).1)
    refine (BalancedPair.homMk_comp_homMk (x := BalancedPair.ComponentwiseData.act l y)
      (y := BalancedPair.ComponentwiseData.act l z)
      (z := BalancedPair.ComponentwiseData.act r z) _ _ _ _ _ _).trans (Eq.trans ?_
        (BalancedPair.homMk_comp_homMk (x := BalancedPair.ComponentwiseData.act l y)
          (y := BalancedPair.ComponentwiseData.act r y)
          (z := BalancedPair.ComponentwiseData.act r z) _ _ _ _ _ _).symm)
    have hf : (l ⊴ₗ u ≫ ((targetPairData M N).fstIso l z.fst c).hom) ≫
          ((MonoidalRightAction.actionUnitIso z.fst).inv ⊵ᵣ a) ⊵ᵣ c ≫
            (αᵣ (r ⊙ₗ z.fst) a c).inv =
        ((MonoidalRightAction.actionUnitIso y.fst).inv ⊵ᵣ a ≫
          (r ⊴ₗ u ≫ ((targetPairData M N).fstIso r z.fst c).hom) ⊵ᵣ a ≫
            (αᵣ (r ⊙ₗ z.fst) c a).inv) ≫ (r ⊙ₗ z.fst) ⊴ᵣ (β_ a c).inv := by
      refine paste_fst (u := u) (w := (MonoidalRightAction.actionUnitIso z.fst).inv)
        (χ' := (centralRightCross D₁.central.right (r ⊙ₗ z.fst) c
          (D₁.central.right.obj a).1).hom) ?_ ?_ ?_
      · rw [Iso.inv_comp_eq]
        have h := (targetPairData M N).fstIso_unit_left z.fst c
        have h' : ((targetPairData M N).fstIso r z.fst c).hom =
            (ρᵣ (z.fst ⊙ᵣ (D₁.central.right.obj c).1)).hom ≫ (ρᵣ z.fst).inv ⊵ᵣ c :=
          ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
            (MonoidalRightAction.hom_inv_actionHomLeft (ρᵣ z.fst) c).symm)).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))
        refine (congrArg (_ ≫ ·) h').trans ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (MonoidalRightAction.actionUnitIso_hom_naturality u).symm).trans (Category.assoc _ _ _))
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (centralRightCross_naturality_left D₁.central.right
          (ρᵣ z.fst).inv c (D₁.central.right.obj a).1).symm).trans ?_
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (MonoidalRightAction.comp_actionHomLeft _ _ _).symm)
      · exact centralRightCross_actionAssocIso (r ⊙ₗ z.fst) c a
    refine (congrArg (BalancedPair.homMk (a ⊗ c) · _) hf).trans
      ((BalancedPair.homMk_natural _ _ _).trans (congrArg (BalancedPair.homMk (c ⊗ a) _) ?_))
    refine Eq.trans (congrArg (fun t ↦ _ ≫ _ ≫ t) (Category.assoc _ _ _).symm) ?_
    have hs : a ⊴ₗ (((targetPairData M N).sndIso c l y.snd).hom ≫ l ⊴ₗ v) ≫
          a ⊴ₗ (ρᵣ z.snd).hom =
        a ⊴ₗ ((targetPairData M N).sndIso c l y.snd).hom ≫ a ⊴ₗ (l ⊴ₗ v ≫ (ρᵣ z.snd).hom) :=
      ((congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_comp _ _ _)).trans
        (Category.assoc _ _ _)).trans
          (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm)
    refine (congrArg (fun t ↦ (β_ a c).inv ⊵ₗ (l ⊙ₗ y.snd) ≫ (αₗ a c (l ⊙ₗ y.snd)).hom ≫
      t ≫ (N.centeredLeft.iso a z.snd).hom) hs).trans ?_
    refine (paste_snd (a := a) (c := c) (L := (ρᵣ y.snd).hom) (v := v)
      (S := ((targetPairData M N).sndIso c l y.snd).hom)
      (T := l ⊴ₗ v ≫ (ρᵣ z.snd).hom)
      (σ := (centralLeftCross C₂.central.left a (C₂.central.left.obj c).1 (l ⊙ₗ y.snd)).hom)
      (σ₁ := (centralLeftCross C₂.central.left a (C₂.central.left.obj c).1 y.snd).hom)
      (rest := c ⊴ₗ (N.centeredLeft.iso a y.snd).hom ≫
        ((targetPairData M N).sndIso c r y.snd).hom ≫ r ⊴ₗ v)
      (β := β_ a c) ?_ ?_ ?_ ?_).symm.trans ?_
    · refine (congrArg (_ ≫ ·) (MonoidalRightAction.actionUnitIso_hom_naturality v).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) ?_)
      exact (targetPairData M N).sndIso_unit_left c y.snd
    · exact centralLeftCross_naturality_right C₂.central.left a _ _
    · exact actionAssocIso_centralLeftCross a c _
    · refine (N.centeredLeft.naturality_right a v).trans ?_
      refine (congrArg (· ≫ _) (N.centeredLeft.iso_left_action a (C₂.central.left.obj c).1
        y.snd)).trans ?_
      simp only [centralLeftCross_hom]
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (_ ≫ ·) (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans ?_)
      exact (Category.assoc _ _ _).symm
    · refine congrArg (_ ≫ ·) ?_
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm)

/-- The middle morphism is multiplicative. -/
theorem targetMiddle_tensor (a b : A₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (targetPairData M N).action k
    (αₗ (mop (((D₁.central.right.obj b).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier))
          (mop ((D₁.central.right.obj a).1, 𝟙_ D₂.carrier)) y).inv ≫
        ((μ D₁.central.right a b).f ×ₘ (λ_ (𝟙_ D₂.carrier)).hom :
          (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier) ⊗
              ((D₁.central.right.obj b).1, 𝟙_ D₂.carrier) ⟶
            ((D₁.central.right.obj (a ⊗ b)).1, 𝟙_ D₂.carrier)).mop ⊵ₗ y ≫
          targetMiddle M N (a ⊗ b) y =
      targetMiddle M N b (mop (((D₁.central.right.obj a).1, 𝟙_ D₂.carrier) :
          D₁.carrier × D₂.carrier) ⊙ₗ y) ≫
        (targetPairData M N).map
            (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj b).1) : D₁.carrier × D₂.carrier))
            (targetMiddle M N a y) ≫
          (αₗ (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj b).1) : D₁.carrier × D₂.carrier))
              (mop (𝟙_ D₁.carrier, (D₂.central.left.obj a).1)) y).inv ≫
            ((λ_ (𝟙_ D₁.carrier)).hom ×ₘ (μ D₂.central.left a b).f :
              ((𝟙_ D₁.carrier, (D₂.central.left.obj a).1) : D₁.carrier × D₂.carrier) ⊗
                  (𝟙_ D₁.carrier, (D₂.central.left.obj b).1) ⟶
                (𝟙_ D₁.carrier, (D₂.central.left.obj (a ⊗ b)).1)).mop ⊵ₗ y := by
  refine ((congrArg (fun t ↦ _ ≫ t) (BalancedPair.pair_comp_homMk (x := ⟨_, _⟩) (y := ⟨_, _⟩)
    (z := ⟨_, _⟩) _ _ (a ⊗ b) _ _)).trans (BalancedPair.pair_comp_homMk (x := ⟨_, _⟩)
      (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ (a ⊗ b) _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t ↦ _ ≫ t ≫ _)
    ((targetPairData M N).map_homMk _ a _ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
    (BalancedPair.homMk_comp_homMk (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) b _ _ a _ _)
    (BalancedPair.pair_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ _ _)).symm
  refine Eq.trans ?_ (BalancedPair.homMk_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩)
    (a ⊗ b) _ _ _ _).symm
  congr 1
  · refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
      (tensor_fst (A := A₂.carrier) (a := a) (b := b) (m := y.fst)
      (centralRightCross_unit D₁.central.right (y.fst ⊙ᵣ 𝟙_ D₁.carrier) a)))
    have e : (αᵣ y.fst a b).inv = (αᵣ y.fst (D₁.central.right.obj a).1
        (D₁.central.right.obj b).1).inv ≫ y.fst ⊴ᵣ (μ D₁.central.right a b).f :=
      congrArg (fun t ↦ _ ≫ y.fst ⊴ᵣ t) (Category.id_comp _)
    exact congrArg (· ≫ _) e.symm
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm).trans ?_
    refine tensor_snd ((N.centeredLeft.iso_tensor a b y.snd).trans ?_)
      ((targetPairData M N).sndIso_naturality_right a
        (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj b).1) : D₁.carrier × D₂.carrier))
        (ρᵣ y.snd).hom)
      (N.centeredLeft.naturality_right b (ρᵣ y.snd).hom)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact congrArg (· ⊵ₗ y.snd ≫ _) (Category.comp_id _).symm

/-- The middle morphism crosses translations by the half-braidings. -/
theorem targetMiddle_crossing (b : A₂.carrier) (p : D₁.carrier × D₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    letI := (targetPairData M N).action k
    (αₗ (mop p) (mop (((D₁.central.right.obj b).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier))
          y).hom ≫
        (targetPairData M N).map (mop p) (targetMiddle M N b y) ≫
          (αₗ (mop p) (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj b).1) : D₁.carrier × D₂.carrier))
            y).inv =
      (((D₁.central.right.obj b).2.β p.1).hom ×ₘ ((𝟙_ (DrinfeldCenter D₂.carrier)).2.β p.2).hom :
          (((D₁.central.right.obj b).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier) ⊗ p ⟶
            p ⊗ ((D₁.central.right.obj b).1, 𝟙_ D₂.carrier)).mop ⊵ₗ y ≫
        (αₗ (mop (((D₁.central.right.obj b).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier))
            (mop p) y).hom ≫
          targetMiddle M N b (mop p ⊙ₗ y) ≫
            (αₗ (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj b).1) : D₁.carrier × D₂.carrier))
              (mop p) y).inv ≫
              (((𝟙_ (DrinfeldCenter D₁.carrier)).2.β p.1).inv ×ₘ
                  ((D₂.central.left.obj b).2.β p.2).inv :
                p ⊗ ((𝟙_ D₁.carrier, (D₂.central.left.obj b).1) : D₁.carrier × D₂.carrier) ⟶
                  (𝟙_ D₁.carrier, (D₂.central.left.obj b).1) ⊗ p).mop ⊵ₗ y := by
  refine (congrArg (fun t ↦ _ ≫ t ≫ _) ((targetPairData M N).map_homMk (mop p) b _ _)).trans ?_
  refine (BalancedPair.pair_homMk_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) (t := ⟨_, _⟩)
    b _ _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (BalancedPair.pair_pair_homMk_pair_pair (x₁ := ⟨_, _⟩) (x := ⟨_, _⟩)
    (y := ⟨_, _⟩) (z := ⟨_, _⟩) (t := ⟨_, _⟩) (t' := ⟨_, _⟩) b _ _ _ _ _ _ _ _ _ _).symm
  congr 1
  · exact crossing_fst
      (centralRightCross_naturality_left D₁.central.right (ρᵣ y.fst).inv b p.1)
  · exact crossing_snd (β := (D₂.central.left.obj b).2.β p.2)
      (N.centeredLeft.iso_right_action b y.snd p.2)
      ((targetPairData M N).sndIso_naturality_right b (mop p) (ρᵣ y.snd).hom)

variable [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]

omit [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k] in
/-- The middle morphism commutes with translations by pairs in the sources. -/
theorem targetMiddle_comm (b : A₂.carrier) (p : C₁.carrier × C₂.carrier)
    (y : BalancedPair k A₂.carrier M.carrier N.carrier) :
    pairCommHom M N p
          (mop (((D₁.central.right.obj b).1, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier)) y ≫
        (sourcePairData M N).map p (targetMiddle M N b y) =
      targetMiddle M N b (BalancedPair.ComponentwiseData.act p y) ≫
        pairCommHom M N p
          (mop ((𝟙_ D₁.carrier, (D₂.central.left.obj b).1) : D₁.carrier × D₂.carrier)) y := by
  refine (congrArg (_ ≫ ·) ((sourcePairData M N).map_homMk p b _ _)).trans
    ((BalancedPair.pair_comp_homMk (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩) _ _ b _ _).trans
      (Eq.trans ?_ (BalancedPair.homMk_comp_pair (x := ⟨_, _⟩) (y := ⟨_, _⟩) (z := ⟨_, _⟩)
        b _ _ _ _).symm))
  congr 1
  · exact comm_fst (BimoduleCategory.middle_naturality p.1 (ρᵣ y.fst).inv _)
      (BimoduleCategory.triangle_right p.1 y.fst)
  · refine comm_snd ((N.centeredLeft.iso_left_action b p.2 y.snd).trans ?_)
      (centralLeftCross_naturality_right C₂.central.left b p.2 (ρᵣ y.snd).hom)
      (BimoduleCategory.triangle_right p.2 y.snd)
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end CenteredBimodule

end Canon
