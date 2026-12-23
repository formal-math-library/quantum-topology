/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalImages
import Canon.Lemmas.MainEquivalence.Reducible.ExteriorSteps

/-!
# Direct images of exterior products and forms

Let `F` and `G` be monoidal functors into one braided category, and `P` a right adjoint of `F` with
the projection formula.  A map `ψ` from the inverse image of `M` to the unit gives maps from the
inverse images of the direct images `P (M ⊗ G K)` to those of `K`.  The direct images of products of
`M` with values of `χ ⊠ v` and with exterior products `K₀ ⊠ Y` are the products of `P (M ⊗ G K)`
with `v` and `Y`, where `K` is the value of `χ`, times `K₀`.  A form on `χ ⊠ v` maps them to the
direct images of `K₀ ⊠ Y`.  The adjoint of this map is `ψ` on the first factor, then the contraction
with the form.

## Main definitions and results

* `MainEquivalence.boxIso`: inverse images of exterior products.
* `MainEquivalence.unitMap`: maps from the inverse images of products with `M`.
* `MainEquivalence.imageCounit`: inverse images of direct images.
* `MainEquivalence.contraction`: contraction with a form on an exterior product.
* `MainEquivalence.compositeIso`, `MainEquivalence.directImageArrow_comp`: direct images in a row.
* `MainEquivalence.imageIso_comp_directImageArrow`: direct images of exterior products and a form.
* `MainEquivalence.imageIso_comp_directImageArrow_comp`: the same for two inverse images in a row.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {C D T W : Type*} [Category* C] [MonoidalCategory C] [Category* D] [Category* T]
  [Category* W] [MonoidalCategory W]

section Boxes

variable {J : C ⥤ W} [J.Monoidal] {G : T ⥤ C} {F : D ⥤ C} {r : T ⥤ W} {q : D ⥤ W}

/-- **Inverse images of exterior products.** -/
def boxIso (θ : G ⋙ J ≅ r) (ω : F ⋙ J ≅ q) (K : T) (X : D) :
    J.obj (G.obj K ⊗ F.obj X) ≅ r.obj K ⊗ q.obj X :=
  (Functor.Monoidal.μIso J _ _).symm ≪≫ (θ.app K ⊗ᵢ ω.app X)

/-- Values of products with a fixed object are inverse images of exterior products. -/
theorem productValueIso_hom_app {E : Type*} [Category* E] (θ : G ⋙ J ≅ r) (ω : F ⋙ J ≅ q)
    (Q : W ⥤ E) (K : T) (X : D) :
    (productValueIso J ω (θ.app K) Q).hom.app X = Q.map (boxIso θ ω K X).hom := by
  simp [productValueIso, boxIso, tensorHom_def']

/-- Inverse images of products, for a monoidal isomorphism. -/
theorem inv_app_comp_δ [MonoidalCategory D] [F.Monoidal] [q.Monoidal] (ω : F ⋙ J ≅ q)
    [NatTrans.IsMonoidal ω.hom] (A B : D) : ω.inv.app (A ⊗ B) ≫ J.map (δ F A B) ≫ δ J _ _ =
      δ q A B ≫ (ω.inv.app A ⊗ₘ ω.inv.app B) := by
  have h := congr(J.map (δ F A B) ≫ δ J _ _ ≫ $(NatTrans.IsMonoidal.tensor (τ := ω.hom) A B) ≫
    δ q _ _ ≫ (ω.inv.app _ ⊗ₘ ω.inv.app _))
  rw [← cancel_epi (ω.hom.app (A ⊗ B))]
  simpa [comp_μ, ← J.map_comp_assoc] using h.symm

end Boxes

section Functions

variable (J : C ⥤ W) [J.Monoidal] {M : C} (ψ : J.obj M ⟶ 𝟙_ W)

/-- **The inverse image of a product with `M`**, after a map from that of `M` to the unit. -/
def unitMap (A : C) : J.obj (M ⊗ A) ⟶ J.obj A :=
  δ J M A ≫ ψ ▷ _ ≫ (λ_ _).hom

/-- These maps are natural. -/
theorem map_whiskerLeft_unitMap {A B : C} (f : A ⟶ B) :
    J.map (M ◁ f) ≫ unitMap J ψ B = unitMap J ψ A ≫ J.map f := by
  rw [unitMap, unitMap, ← δ_natural_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    Category.assoc, Category.assoc]

/-- These maps for products of three objects. -/
theorem map_associator_unitMap (A B : C) : J.map (α_ M A B).hom ≫ unitMap J ψ (A ⊗ B) ≫ δ J A B =
    δ J (M ⊗ A) B ≫ unitMap J ψ A ▷ _ := by
  have h := Functor.OplaxMonoidal.associativity J M A B
  rw [unitMap, unitMap, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, ← reassoc_of% h]
  monoidal

variable {J} {F : D ⥤ C} {G : T ⥤ C} {P : C ⥤ D} (aP : F ⊣ P) {q : D ⥤ W} (ω : F ⋙ J ≅ q)
  {r : T ⥤ W} (θ : G ⋙ J ≅ r)

/-- **Inverse images of the direct images** of products with `M`. -/
def imageCounit : (G ⋙ tensorLeft M ⋙ P) ⋙ q ⟶ r where
  app K := ω.inv.app _ ≫ J.map (aP.counit.app _) ≫ unitMap J ψ _ ≫ θ.hom.app K
  naturality K K' f := by
    have h₁ := ω.inv.naturality (P.map (M ◁ G.map f))
    have h₂ := θ.hom.naturality f
    have h₃ := map_whiskerLeft_unitMap J ψ (G.map f)
    dsimp at h₁ h₂ ⊢
    rw [reassoc_of% h₁, ← J.map_comp_assoc, aP.counit_naturality, J.map_comp_assoc,
      reassoc_of% h₃, h₂]
    simp

end Functions

section Composites

variable {B : Type*} [Category* B] {F : D ⥤ C} {I : C ⥤ B} {q₁ : D ⥤ B} (κ : F ⋙ I ≅ q₁)
  {s : B ⥤ W} {q : D ⥤ W} (κ' : q₁ ⋙ s ≅ q)

/-- **Inverse images in a row.** -/
def compositeIso : F ⋙ I ⋙ s ≅ q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight κ s ≪≫ κ'

omit [MonoidalCategory C] [MonoidalCategory W] in
/-- **Direct images in a row.** -/
theorem directImageArrow_comp {P : C ⥤ D} (aP : F ⊣ P) {Q : B ⥤ D} (aQ : q₁ ⊣ Q) {R : W ⥤ D}
    (aR : q ⊣ R) {y : C} {z : B} (β : I.obj y ⟶ z) {z' : W} (β' : s.obj z ⟶ z') :
    directImageArrow κ aP aQ β ≫ directImageArrow κ' aQ aR β' =
      directImageArrow (compositeIso κ κ') aP aR (s.map β ≫ β') := by
  have h₁ := κ'.inv.naturality (directImageArrow κ aP aQ β)
  have h₂ : q₁.map (directImageArrow κ aP aQ β) ≫ aQ.counit.app z =
      κ.inv.app _ ≫ I.map (aP.counit.app y) ≫ β :=
    (aQ.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  dsimp at h₁ h₂
  rw [directImageArrow.eq_def κ', ← Adjunction.homEquiv_naturality_left,
    directImageArrow.eq_def (compositeIso κ κ')]
  congr 1
  rw [reassoc_of% h₁, ← s.map_comp_assoc, h₂]
  simp [compositeIso]

variable [MonoidalCategory B] [I.Monoidal] [s.Monoidal]

instance [MonoidalCategory D] [F.Monoidal] [q₁.Monoidal] [q.Monoidal] [NatTrans.IsMonoidal κ.hom]
    [NatTrans.IsMonoidal κ'.hom] : NatTrans.IsMonoidal (compositeIso κ κ').hom := by
  simp only [compositeIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- Inverse images of exterior products for two inverse images in a row. -/
theorem map_boxIso_comp {G : T ⥤ C} {r₁ : T ⥤ B} (ρ : G ⋙ I ≅ r₁) {r : T ⥤ W} (ρ' : r₁ ⋙ s ≅ r)
    (K : T) (X : D) : s.map (boxIso ρ κ K X).hom ≫ (boxIso ρ' κ' K X).hom =
      (boxIso (compositeIso ρ ρ') (compositeIso κ κ') K X).hom := by
  simp only [boxIso, compositeIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Iso.app_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp, comp_δ, s.map_comp,
    Category.assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom]

/-- Maps to the unit for two inverse images in a row. -/
theorem map_unitMap {M A : C} (f : M ⟶ A) (γ : I.obj A ⟶ 𝟙_ B) (N : C) :
    (I ⋙ s).map (f ▷ N) ≫ s.map (unitMap I γ N) =
      δ (I ⋙ s) _ _ ≫ (s.map (I.map f ≫ γ) ≫ η s) ▷ _ ≫ (λ_ _).hom := by
  have h := Functor.OplaxMonoidal.left_unitality_hom s (I.obj N)
  rw [Functor.comp_map, ← s.map_comp, unitMap, ← δ_natural_left_assoc, ← comp_whiskerRight_assoc,
    comp_δ, s.map_comp, s.map_comp, ← h, comp_whiskerRight (s.map _), Category.assoc,
    Category.assoc]
  exact congrArg (s.map (δ I M N) ≫ ·) (δ_natural_left_assoc s (I.map f ≫ γ) (I.obj N) _).symm

end Composites

section Contraction

variable [BraidedCategory W] [MonoidalCategory D] [MonoidalCategory T] (r : T ⥤ W) [r.Monoidal]
  (q : D ⥤ W) [q.Monoidal]

/-- **Contraction with a form** on an exterior product. -/
def contraction {L K₀ K : T} (c : L ⊗ K₀ ⟶ K) [IsIso c] {V : D} (e : r.obj L ⊗ q.obj V ⟶ 𝟙_ W)
    (Y : D) : r.obj K ⊗ q.obj (V ⊗ Y) ⟶ r.obj K₀ ⊗ q.obj Y :=
  inv (exteriorMul r q c (𝟙 (V ⊗ Y))) ≫ e ▷ _ ≫ (λ_ _).hom

variable {r q} [BraidedCategory C] {F : D ⥤ C} [F.Monoidal] {G : T ⥤ C} [G.Monoidal] {J : C ⥤ W}
  [J.Braided]

/-- Inverse images of products of exterior products. -/
theorem map_exteriorMul_comp_boxIso (θ : G ⋙ J ≅ r) [NatTrans.IsMonoidal θ.hom] (ω : F ⋙ J ≅ q)
    [NatTrans.IsMonoidal ω.hom] {K₁ K₂ K₃ : T} (c : K₁ ⊗ K₂ ⟶ K₃) {X₁ X₂ X₃ : D}
    (π : X₁ ⊗ X₂ ⟶ X₃) : J.map (exteriorMul G F c π) ≫ (boxIso θ ω K₃ X₃).hom =
      δ J _ _ ≫ ((boxIso θ ω K₁ X₁).hom ⊗ₘ (boxIso θ ω K₂ X₂).hom) ≫ exteriorMul r q c π := by
  let ω₁ : F ⋙ J ≅ 𝟭 D ⋙ q := ω ≪≫ q.leftUnitor.symm
  let θ₁ : G ⋙ J ≅ 𝟭 T ⋙ r := θ ≪≫ r.leftUnitor.symm
  have : NatTrans.IsMonoidal ω₁.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (ω.hom ≫ q.leftUnitor.inv))
  have : NatTrans.IsMonoidal θ₁.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (θ.hom ≫ r.leftUnitor.inv))
  have h := μ_comp_exteriorIso ω₁ θ₁ c π
  have h' (K : T) (X : D) : exteriorIso ω₁ θ₁ K X = boxIso θ ω K X := by
    ext
    simp [exteriorIso, boxIso, ω₁, θ₁]
  have h₁ : μ (𝟭 T) K₁ K₂ ≫ (𝟭 T).map c = c := Category.id_comp c
  have h₂ : μ (𝟭 D) X₁ X₂ ≫ (𝟭 D).map π = π := Category.id_comp π
  rw [h₁, h₂, h', h', h', Category.assoc] at h
  exact (Functor.Monoidal.δ_μ_assoc J _ _ _).symm.trans (congrArg (δ J _ _ ≫ ·) h)

end Contraction

section Images

variable {A D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [BraidedCategory C] [BraidedCategory W] [MonoidalCategory D] [MonoidalCategory T] [Category* D']
  [Category* T'] {E : A ⥤ C} [E.Braided] {F : D ⥤ C} [F.Monoidal] {G : T ⥤ C} [G.Monoidal]
  {F' : D' ⥤ A} {G' : T' ⥤ A} {d : D' ⥤ D} {t : T' ⥤ T} (ω : F' ⋙ E ≅ d ⋙ F)
  (θ : G' ⋙ E ≅ t ⋙ G) {P : C ⥤ D} (aP : F ⊣ P) [∀ Y X, IsIso (aP.projectionMapRight Y X)]
  {r : T ⥤ W} [r.Monoidal] {q : D ⥤ W} [q.Monoidal] {R : W ⥤ D} (aR : q ⊣ R) {M : C} {K : T'}
  {X : D'} {K₀ K' : T} (c : t.obj K ⊗ K₀ ≅ K') (e : r.obj (t.obj K) ⊗ q.obj (d.obj X) ⟶ 𝟙_ W)
  (Y : D)

section OneImage

variable {J : C ⥤ W} [J.Braided] (θ' : G ⋙ J ≅ r) (ω' : F ⋙ J ≅ q) [NatTrans.IsMonoidal ω'.hom]
  (ψ : J.obj M ⟶ 𝟙_ W)

/-- Forms on inverse images of values of exterior products. -/
theorem map_valueIso_comp_contraction [NatTrans.IsMonoidal θ'.hom] :
    J.map (valueIso ω θ M X c Y).hom ≫ unitMap J ψ _ ≫ (boxIso θ' ω' _ _).hom ≫
        contraction r q c.hom e Y =
      δ J _ _ ≫ (unitMap J ψ _ ≫ J.map (exteriorIso ω θ K X).hom ≫ (boxIso θ' ω' _ _).hom ≫
        e) ▷ _ ≫ (λ_ _).hom ≫ (boxIso θ' ω' K₀ Y).hom := by
  have h₁ := map_exteriorMul_comp_boxIso θ' ω' c.hom (𝟙 (d.obj X ⊗ Y))
  have h₂ := map_associator_unitMap J ψ (E.obj (G'.obj K ⊗ F'.obj X)) (G.obj K₀ ⊗ F.obj Y)
  have h₃ : exteriorMul r q c.hom (𝟙 (d.obj X ⊗ Y)) ≫ contraction r q c.hom e Y =
      e ▷ _ ≫ (λ_ _).hom := IsIso.hom_inv_id_assoc _ _
  have h₄ := δ_natural_left J (exteriorIso ω θ K X).hom (G.obj K₀ ⊗ F.obj Y)
  simp only [valueIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, asIso_hom,
    J.map_comp, Category.assoc]
  rw [reassoc_of% map_whiskerLeft_unitMap J ψ, J.map_comp, Category.assoc, reassoc_of% h₁, h₃,
    ← reassoc_of% h₄, reassoc_of% h₂, tensorHom_def, Category.assoc, whisker_exchange_assoc,
    leftUnitor_naturality]
  simp only [comp_whiskerRight, Category.assoc]

omit [r.Monoidal] in
/-- Inverse images of the direct images of exterior products. -/
theorem map_imageIso_comp : ω'.inv.app _ ≫ J.map (F.map (imageIso ω θ M X c aP Y).hom ≫
      aP.counit.app _ ≫ (valueIso ω θ M X c Y).hom) ≫ unitMap J ψ _ ≫ (boxIso θ' ω' _ _).hom =
    δ q _ _ ≫ (imageCounit ψ aP ω' θ').app K' ▷ _ := by
  have h₁ : F.map (aP.projectionMapRight (M ⊗ G.obj K') (d.obj X ⊗ Y)) ≫ aP.counit.app _ =
      δ F _ _ ≫ aP.counit.app _ ▷ _ :=
    (aP.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h₂ : F.map (imageIso ω θ M X c aP Y).hom ≫ aP.counit.app _ ≫ (valueIso ω θ M X c Y).hom =
      δ F _ _ ≫ aP.counit.app _ ▷ _ ≫ (α_ _ _ _).hom := by
    simp [imageIso, productMap, reassoc_of% h₁]
  have h₃ := map_associator_unitMap J ψ (G.obj K') (F.obj (d.obj X ⊗ Y))
  have h₄ := δ_natural_left J (aP.counit.app (M ⊗ G.obj K')) (F.obj (d.obj X ⊗ Y))
  have h₅ := inv_app_comp_δ ω' (P.obj (M ⊗ G.obj K')) (d.obj X ⊗ Y)
  rw [h₂, J.map_comp, J.map_comp, boxIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom, Iso.app_hom,
    Category.assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj] at h₃ h₄ h₅ ⊢
  rw [reassoc_of% h₃, ← reassoc_of% h₄, reassoc_of% h₅]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id_app]
  simp [imageCounit]

/-- **Direct images of exterior products and a form**: the adjoint is a contraction. -/
theorem imageIso_comp_directImageArrow [NatTrans.IsMonoidal θ'.hom] {N : W}
    (φ : r.obj K₀ ⊗ q.obj Y ⟶ N) :
    (imageIso ω θ M X c aP Y).hom ≫ directImageArrow ω' aP aR (δ J _ _ ≫ (unitMap J ψ _ ≫
        J.map (exteriorIso ω θ K X).hom ≫ (boxIso θ' ω' _ _).hom ≫ e) ▷ _ ≫ (λ_ _).hom ≫
          (boxIso θ' ω' K₀ Y).hom ≫ φ) =
      aR.homEquiv _ _ (δ q _ _ ≫ (imageCounit ψ aP ω' θ').app K' ▷ _ ≫
        contraction r q c.hom e Y ≫ φ) := by
  have h₁ := congr($(map_imageIso_comp ω θ aP (X := X) c Y θ' ω' ψ) ≫
    contraction r q c.hom e Y ≫ φ)
  have h₂ := ω'.inv.naturality (imageIso ω θ M X c aP Y).hom
  dsimp only [Functor.comp_map] at h₂
  simp only [J.map_comp, Category.assoc] at h₁
  rw [reassoc_of% map_valueIso_comp_contraction ω θ c e Y θ' ω' ψ] at h₁
  rw [directImageArrow, ← Adjunction.homEquiv_naturality_left, reassoc_of% h₂]
  exact congrArg _ h₁

end OneImage

variable {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B] {I : C ⥤ B} [I.Braided]
  {s : B ⥤ W} [s.Braided] {r₁ : T ⥤ B} [r₁.Monoidal] (ρ : G ⋙ I ≅ r₁) (ρ' : r₁ ⋙ s ≅ r)
  {q₁ : D ⥤ B} [q₁.Monoidal] (κ : F ⋙ I ≅ q₁) (κ' : q₁ ⋙ s ≅ q) [NatTrans.IsMonoidal ρ.hom]
  [NatTrans.IsMonoidal ρ'.hom] [NatTrans.IsMonoidal κ.hom] [NatTrans.IsMonoidal κ'.hom] {Q : B ⥤ D}
  (aQ : q₁ ⊣ Q)

/-- **Direct images of exterior products and a form**, for two inverse images in a row: the map `f`
from the products of `M` with values of exterior products is, after `γ`, the product of `ψ` with the
form `e`. -/
theorem imageIso_comp_directImageArrow_comp {ψ : (I ⋙ s).obj M ⟶ 𝟙_ W} {A : C}
    {f : M ⊗ E.obj (G'.obj K ⊗ F'.obj X) ⟶ A} {γ : I.obj A ⟶ 𝟙_ B}
    (hf : s.map (I.map f ≫ γ) ≫ η s = unitMap (I ⋙ s) ψ _ ≫ (I ⋙ s).map (exteriorIso ω θ K X).hom ≫
      (boxIso (compositeIso ρ ρ') (compositeIso κ κ') _ _).hom ≫ e)
    {N : W} (φ : r.obj K₀ ⊗ q.obj Y ⟶ N) :
    (imageIso ω θ M X c aP Y).hom ≫ P.map (f ▷ _) ≫ directImageArrow κ aP aQ (unitMap I γ _) ≫
        Q.map (boxIso ρ κ K₀ Y).hom ≫ directImageArrow κ' aQ aR ((boxIso ρ' κ' K₀ Y).hom ≫ φ) =
      aR.homEquiv _ _ (δ q _ _ ≫ (imageCounit ψ aP (compositeIso κ κ')
        (compositeIso ρ ρ')).app K' ▷ _ ≫ contraction r q c.hom e Y ≫ φ) := by
  have h₁ := map_comp_directImageArrow κ' aQ aR (φ := (boxIso ρ κ K₀ Y).hom) (ψ := 𝟙 _)
    (β' := (boxIso ρ' κ' K₀ Y).hom ≫ φ) (Category.comp_id _).symm
  have h₂ := map_comp_directImageArrow (compositeIso κ κ') aP aR
    (φ := f ▷ (G.obj K₀ ⊗ F.obj Y)) (ψ := 𝟙 _) (β' := s.map (unitMap I γ _) ≫
      s.map (boxIso ρ κ K₀ Y).hom ≫ (boxIso ρ' κ' K₀ Y).hom ≫ φ) (Category.comp_id _).symm
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h₁ h₂
  have h₃ := congr($(map_unitMap f γ (G.obj K₀ ⊗ F.obj Y)) ≫
    (boxIso (compositeIso ρ ρ') (compositeIso κ κ') K₀ Y).hom ≫ φ)
  rw [hf, ← map_boxIso_comp] at h₃
  simp only [Category.assoc] at h₃
  rw [h₁, directImageArrow_comp, h₂, h₃, reassoc_of% map_boxIso_comp κ κ' ρ ρ']
  exact imageIso_comp_directImageArrow ω θ aP aR c e Y (compositeIso ρ ρ') (compositeIso κ κ') ψ φ

end Images

end MainEquivalence
