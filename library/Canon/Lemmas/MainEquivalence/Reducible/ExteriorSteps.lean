import Canon.Lemmas.DerivedGeometry.ProperPushforward.PairingBoxes
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Direct images of exterior products

Let `F` and `G` be monoidal functors with values in one braided category, and `P` a right adjoint of
`F` with the projection formula.  A map `u : M ⟶ M ⊗ G χ ⊗ F v` multiplies the objects `M ⊗ G K` by
`v`, so it acts on their direct images `P (M ⊗ G K)`.  The direct images of `M ⊗ E (χₙ ⊠ vₙ)`, times
exterior products, are the products of these direct images with `vₙ`, and the maps that `u` gives
agree.

## Main definitions and results

* `MainEquivalence.chainIso`: values of the powers of an invertible object.
* `MainEquivalence.exteriorMul`: products of exterior products.
* `MainEquivalence.exteriorIso`: values of exterior products.
* `MainEquivalence.imageStep`: multiplication by `u` on direct images.
* `MainEquivalence.imageIso`: direct images of values of exterior products.
* `MainEquivalence.imageIso_step`: the steps agree.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal ProperPushforward

noncomputable section

namespace MainEquivalence

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A step `u`, then a product `m`, in terms of `ψ` and `ψ'`. -/
theorem whiskerRight_step_comp {M A₁ A₂ A₃ N R R' B : C} (u : M ⟶ M ⊗ A₁) {m : A₁ ⊗ A₂ ⟶ A₃}
    {ψ : A₂ ⊗ N ⟶ R} {ψ' : A₃ ⊗ N ⟶ R'} {ε : A₁ ⟶ B} {x : B ⊗ R ⟶ R'}
    (h : ((α_ _ _ _).inv ≫ m ▷ N) ≫ ψ' = A₁ ◁ ψ ≫ ε ▷ R ≫ x) :
    (u ▷ A₂ ≫ (α_ _ _ _).hom ≫ M ◁ m) ▷ N ≫ (α_ _ _ _).hom ≫ M ◁ ψ' =
      ((α_ _ _ _).hom ≫ M ◁ ψ) ≫ (u ≫ M ◁ ε) ▷ R ≫ (α_ _ _ _).hom ≫ M ◁ x := by
  have h' : (u ▷ A₂ ≫ (α_ _ _ _).hom ≫ M ◁ m) ▷ N ≫ (α_ _ _ _).hom ≫ M ◁ ψ' =
      (α_ _ _ _).hom ≫ u ▷ (A₂ ⊗ N) ≫ (α_ _ _ _).hom ≫ M ◁ (((α_ _ _ _).inv ≫ m ▷ N) ≫ ψ') := by
    monoidal
  rw [h', h, comp_whiskerRight, Category.assoc, Category.assoc, whisker_exchange_assoc u ψ]
  monoidal

variable {D : Type*} [Category* D] [MonoidalCategory D] {F : D ⥤ C} [F.Monoidal]

/-- Products of values are associative. -/
theorem μ_map_associativity {K₁ K₂ K₃ K K' K'' : D} {c : K₁ ⊗ K₂ ⟶ K₃} {c₃ : K₃ ⊗ K ⟶ K''}
    {c₂ : K₂ ⊗ K ⟶ K'} {c₁ : K₁ ⊗ K' ⟶ K''} (h : c ▷ K ≫ c₃ = (α_ _ _ _).hom ≫ K₁ ◁ c₂ ≫ c₁) :
    (μ F _ _ ≫ F.map c) ▷ _ ≫ μ F _ _ ≫ F.map c₃ =
      (α_ _ _ _).hom ≫ _ ◁ (μ F _ _ ≫ F.map c₂) ≫ μ F _ _ ≫ F.map c₁ := by
  rw [comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp, h, F.map_comp, F.map_comp,
    Functor.LaxMonoidal.associativity_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    μ_natural_right_assoc]

variable {A D' : Type*} [Category* A] [MonoidalCategory A] [Category* D'] [MonoidalCategory D']
  {E : A ⥤ C} [E.Monoidal] {F' : D' ⥤ A} [F'.Monoidal] {d : D' ⥤ D} [d.Monoidal]

/-- Products in a square of monoidal functors. -/
theorem μ_map_square (ω : F' ⋙ E ≅ d ⋙ F) [NatTrans.IsMonoidal ω.hom] {X₁ X₂ X₃ : D'}
    (π : X₁ ⊗ X₂ ⟶ X₃) : μ E _ _ ≫ E.map (μ F' _ _ ≫ F'.map π) ≫ ω.hom.app X₃ =
      (ω.hom.app X₁ ⊗ₘ ω.hom.app X₂) ≫ μ F _ _ ≫ F.map (μ d _ _ ≫ d.map π) := by
  have h₁ := NatTrans.IsMonoidal.tensor (τ := ω.hom) X₁ X₂
  have h₂ := ω.hom.naturality π
  rw [comp_μ, comp_μ, Category.assoc] at h₁
  dsimp only [Functor.comp_map] at h₂
  rw [E.map_comp, Category.assoc, h₂, reassoc_of% h₁, Functor.map_comp]

end Monoidal

section Products

variable {B C D E : Type*} [Category* B] [Category* C] [MonoidalCategory C] [Category* D]
  [MonoidalCategory D] [Category* E] {F : B ⥤ C} (I : C ⥤ D) [I.Monoidal] {J : B ⥤ D}
  (κ : F ⋙ I ≅ J) {A : C} {A' : D} (e : I.obj A ≅ A')

/-- Values of products with a fixed object. -/
def productValueIso (Q : D ⥤ E) : (F ⋙ tensorLeft A) ⋙ I ⋙ Q ≅ J ⋙ tensorLeft A' ⋙ Q :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft F (Functor.Monoidal.commTensorLeft I A).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight κ _ ≪≫
      Functor.isoWhiskerLeft J ((tensoringLeft _).mapIso e)) Q

end Products

section Chains

variable {T T' : Type*} [Category* T] [MonoidalCategory T] [Category* T'] [MonoidalCategory T']
  (t : T' ⥤ T) [t.Monoidal] {χ : ℕ → T'} (p : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (e : 𝟙_ _ ≅ χ 0)
  {K : ℕ → T} (c : ∀ n, t.obj (χ 1) ⊗ K n ≅ K (n + 1))

/-- **Values of the powers** of an invertible object. -/
def chainIso : ∀ n, t.obj (χ n) ⊗ K 0 ≅ K n
  | 0 => whiskerRightIso (t.mapIso e.symm ≪≫ (Functor.Monoidal.εIso t).symm) _ ≪≫ λ_ _
  | n + 1 => whiskerRightIso (Functor.Monoidal.μIso t _ _ ≪≫ t.mapIso (p n)).symm _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (chainIso n) ≪≫ c n

theorem whiskerRight_chainIso (n : ℕ) : (μ t _ _ ≫ t.map (p n).hom) ▷ K 0 ≫
    (chainIso t p e c (n + 1)).hom = (α_ _ _ _).hom ≫ _ ◁ (chainIso t p e c n).hom ≫ (c n).hom := by
  have h : (μ t _ _ ≫ t.map (p n).hom) ▷ K 0 ≫ (whiskerRightIso
      (Functor.Monoidal.μIso t _ _ ≪≫ t.mapIso (p n)).symm (K 0)).hom = 𝟙 _ :=
    (whiskerRightIso (Functor.Monoidal.μIso t _ _ ≪≫ t.mapIso (p n)) (K 0)).hom_inv_id
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

end Chains

section Exterior

variable {C D T : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D]
  [MonoidalCategory D] [Category* T] [MonoidalCategory T] (G : T ⥤ C) [G.Monoidal] (F : D ⥤ C)
  [F.Monoidal]

instance (X₁ X₂ Y₁ Y₂ : C) : IsIso (tensorμ X₁ X₂ Y₁ Y₂) :=
  ⟨tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩

/-- **Products of exterior products.** -/
def exteriorMul {K₁ K₂ K₃ : T} (c : K₁ ⊗ K₂ ⟶ K₃) {X₁ X₂ X₃ : D} (π : X₁ ⊗ X₂ ⟶ X₃) :
    (G.obj K₁ ⊗ F.obj X₁) ⊗ G.obj K₂ ⊗ F.obj X₂ ⟶ G.obj K₃ ⊗ F.obj X₃ :=
  tensorμ _ _ _ _ ≫ ((μ G _ _ ≫ G.map c) ⊗ₘ (μ F _ _ ≫ F.map π))

instance {K₁ K₂ K₃ : T} (c : K₁ ⊗ K₂ ⟶ K₃) [IsIso c] {X₁ X₂ X₃ : D} (π : X₁ ⊗ X₂ ⟶ X₃) [IsIso π] :
    IsIso (exteriorMul G F c π) := by
  unfold exteriorMul
  infer_instance

/-- Products of exterior products are associative. -/
theorem exteriorMul_associativity {K₁ K₂ K₃ K K' K'' : T} {c : K₁ ⊗ K₂ ⟶ K₃} {c₃ : K₃ ⊗ K ⟶ K''}
    {c₂ : K₂ ⊗ K ⟶ K'} {c₁ : K₁ ⊗ K' ⟶ K''} (hc : c ▷ K ≫ c₃ = (α_ _ _ _).hom ≫ K₁ ◁ c₂ ≫ c₁)
    {X₁ X₂ X₃ X X' X'' : D} {π : X₁ ⊗ X₂ ⟶ X₃} {π₃ : X₃ ⊗ X ⟶ X''} {π₂ : X₂ ⊗ X ⟶ X'}
    {π₁ : X₁ ⊗ X' ⟶ X''} (hπ : π ▷ X ≫ π₃ = (α_ _ _ _).hom ≫ X₁ ◁ π₂ ≫ π₁) :
    exteriorMul G F c π ▷ _ ≫ exteriorMul G F c₃ π₃ =
      (α_ _ _ _).hom ≫ _ ◁ exteriorMul G F c₂ π₂ ≫ exteriorMul G F c₁ π₁ := by
  simp only [exteriorMul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, μ_map_associativity hc,
    μ_map_associativity hπ, ← tensorHom_comp_tensorHom, tensor_associativity_assoc,
    tensorμ_natural_right_assoc, tensorHom_comp_tensorHom]

/-- Products of exterior products are natural. -/
theorem exteriorMul_naturality {K₁ K₂ K₃ : T} (c : K₁ ⊗ K₂ ⟶ K₃) {X₁ X₂ X₃ X₂' X₃' : D}
    {π : X₁ ⊗ X₂ ⟶ X₃} {π' : X₁ ⊗ X₂' ⟶ X₃'} {φ : X₂ ⟶ X₂'} {ψ : X₃ ⟶ X₃'}
    (h : X₁ ◁ φ ≫ π' = π ≫ ψ) :
    _ ◁ _ ◁ F.map φ ≫ exteriorMul G F c π' = exteriorMul G F c π ≫ _ ◁ F.map ψ := by
  have h₁ := tensorμ_natural_right (G.obj K₁) (F.obj X₁) (𝟙 (G.obj K₂)) (F.map φ)
  rw [id_tensorHom, MonoidalCategory.whiskerLeft_id] at h₁
  rw [exteriorMul, exteriorMul, reassoc_of% h₁, tensorHom_comp_tensorHom, μ_natural_right_assoc,
    ← F.map_comp, h, Category.id_comp, F.map_comp, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]

/-- Products of exterior products are not zero. -/
theorem exteriorMul_ne_zero [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]
    [F.PreservesZeroMorphisms] [F.Faithful] {K₁ K₂ K₃ : T} (c : K₁ ⊗ K₂ ⟶ K₃) [IsIso c]
    [(tensorLeft (G.obj K₃)).PreservesZeroMorphisms] [(tensorLeft (G.obj K₃)).Faithful]
    {X₁ X₂ X₃ : D} {π : X₁ ⊗ X₂ ⟶ X₃} (hπ : π ≠ 0) : exteriorMul G F c π ≠ 0 := fun h => by
  have h' : exteriorMul G F c π = (tensorμ _ _ _ _ ≫ ((μ G _ _ ≫ G.map c) ⊗ₘ μ F _ _)) ≫
      _ ◁ F.map π := by
    rw [exteriorMul, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h', ← cancel_epi (inv (tensorμ _ _ _ _ ≫ ((μ G K₁ K₂ ≫ G.map c) ⊗ₘ μ F X₁ X₂))),
    IsIso.inv_hom_id_assoc, Limits.comp_zero] at h
  exact hπ (F.map_injective (((tensorLeft (G.obj K₃)).map_injective
    (h.trans ((tensorLeft (G.obj K₃)).map_zero _ _).symm)).trans (F.map_zero _ _).symm))

variable {F} {M : C} {χ : T} {v : D} (u : M ⟶ M ⊗ G.obj χ ⊗ F.obj v) {K K' : T} (c : χ ⊗ K ⟶ K')

/-- Multiplication by `u` on the products of `M` with values of `G`. -/
def productStep : M ⊗ G.obj K ⟶ (M ⊗ G.obj K') ⊗ F.obj v :=
  u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ ((α_ _ _ _).hom ≫ _ ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫
    (μ G χ K ≫ G.map c) ▷ _) ≫ (α_ _ _ _).inv

/-- Multiplication by `u` on exterior products. -/
theorem productStep_whiskerRight {X X' : D} (π : v ⊗ X ⟶ X') :
    productStep G u c ▷ F.obj X ≫ (α_ _ _ _).hom ≫ _ ◁ μ F v X ≫ _ ◁ F.map π ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ u ▷ (G.obj K ⊗ F.obj X) ≫ (α_ _ _ _).hom ≫ M ◁ exteriorMul G F c π := by
  have h : (μ G χ K ≫ G.map c ⊗ₘ μ F v X ≫ F.map π) =
      (μ G χ K ≫ G.map c) ▷ _ ≫ _ ◁ μ F v X ≫ _ ◁ F.map π := by
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  rw [exteriorMul, h, productStep, tensorμ]
  monoidal

variable {P : C ⥤ D} (adj : F ⊣ P)

/-- Products of direct images are direct images of exterior products. -/
def productMap (M : C) (K : T) (X : D) :
    P.obj (M ⊗ G.obj K) ⊗ X ⟶ P.obj (M ⊗ G.obj K ⊗ F.obj X) :=
  adj.projectionMapRight (M ⊗ G.obj K) X ≫ P.map (α_ _ _ _).hom

variable [∀ Y X, IsIso (adj.projectionMapRight Y X)]

instance (M : C) (K : T) (X : D) : IsIso (productMap G adj M K X) := by
  unfold productMap
  infer_instance

/-- **Multiplication by `u` on direct images.** -/
def imageStep : P.obj (M ⊗ G.obj K) ⟶ P.obj (M ⊗ G.obj K') ⊗ v :=
  P.map (productStep G u c) ≫ inv (adj.projectionMapRight _ v)

theorem imageStep_comp {X X' : D} (π : v ⊗ X ⟶ X') :
    (imageStep G u c adj ▷ X ≫ (α_ _ _ _).hom ≫ _ ◁ π) ≫ productMap G adj M K' X' =
      productMap G adj M K X ≫ P.map (u ▷ (G.obj K ⊗ F.obj X) ≫ (α_ _ _ _).hom ≫
        M ◁ exteriorMul G F c π) := by
  have h : imageStep G u c adj ▷ X ≫ adj.projectionMapRight _ v ▷ X =
      P.map (productStep G u c) ▷ X := by
    rw [← comp_whiskerRight, imageStep, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  simp only [productMap, Category.assoc]
  rw [reassoc_of% projectionMapRight_naturality_right adj _ π,
    ← reassoc_of% projectionMapRight_associator adj _ v X, reassoc_of% h,
    reassoc_of% projectionMapRight_naturality_left adj (productStep G u c) X]
  simp only [← Functor.map_comp, Category.assoc]
  rw [productStep_whiskerRight]

end Exterior

section Values

variable {A C D T D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D] [MonoidalCategory D]
  [Category* T] [MonoidalCategory T] [Category* D'] [Category* T'] {E : A ⥤ C} [E.Braided]
  {F : D ⥤ C} [F.Monoidal] {G : T ⥤ C} [G.Monoidal] {F' : D' ⥤ A} {G' : T' ⥤ A} {d : D' ⥤ D}
  {t : T' ⥤ T} (ω : F' ⋙ E ≅ d ⋙ F) (θ : G' ⋙ E ≅ t ⋙ G)

/-- **Values of exterior products.** -/
def exteriorIso (K : T') (X : D') :
    E.obj (G'.obj K ⊗ F'.obj X) ≅ G.obj (t.obj K) ⊗ F.obj (d.obj X) :=
  (Functor.Monoidal.μIso E _ _).symm ≪≫ (θ.app K ⊗ᵢ ω.app X)

section Step

variable [MonoidalCategory D'] [MonoidalCategory T'] [F'.Monoidal] [G'.Monoidal] [d.Monoidal]
  [t.Monoidal] [NatTrans.IsMonoidal ω.hom] [NatTrans.IsMonoidal θ.hom]

/-- Values of products of exterior products. -/
theorem μ_comp_exteriorIso {K₁ K₂ K₃ : T'} (c : K₁ ⊗ K₂ ⟶ K₃) {X₁ X₂ X₃ : D'} (π : X₁ ⊗ X₂ ⟶ X₃) :
    (μ E _ _ ≫ E.map (exteriorMul G' F' c π)) ≫ (exteriorIso ω θ K₃ X₃).hom =
      ((exteriorIso ω θ K₁ X₁).hom ⊗ₘ (exteriorIso ω θ K₂ X₂).hom) ≫
        exteriorMul G F (μ t _ _ ≫ t.map c) (μ d _ _ ≫ d.map π) := by
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ E (G'.obj K₁) (F'.obj X₁) (G'.obj K₂) (F'.obj X₂)
  have h' : μ E _ _ ≫ E.map (tensorμ (G'.obj K₁) (F'.obj X₁) (G'.obj K₂) (F'.obj X₂)) ≫ δ E _ _ =
      (δ E _ _ ⊗ₘ δ E _ _) ≫ tensorμ _ _ _ _ ≫ (μ E _ _ ⊗ₘ μ E _ _) := by
    have h := congr((δ E (G'.obj K₁) (F'.obj X₁) ⊗ₘ δ E (G'.obj K₂) (F'.obj X₂)) ≫ $h ≫ δ E _ _)
    simpa using h.symm
  simp only [exteriorIso, exteriorMul, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Iso.app_hom]
  rw [E.map_comp, Category.assoc, Category.assoc, ← δ_natural_assoc, reassoc_of% h',
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, μ_map_square ω, μ_map_square θ,
    ← tensorHom_comp_tensorHom, ← tensorμ_natural_assoc]
  exact tensorHom_comp_tensorHom_assoc _ _ _ _ _

/-- Values of products, times an exterior product. -/
theorem whiskerRight_exteriorMul {K₁ K₂ K₃ : T'} {c : K₁ ⊗ K₂ ⟶ K₃} {X₁ X₂ X₃ : D'}
    (π : X₁ ⊗ X₂ ⟶ X₃) {K K' K'' : T} {c₂ : t.obj K₂ ⊗ K ⟶ K'} {c₃ : t.obj K₃ ⊗ K ⟶ K''}
    {c₁ : t.obj K₁ ⊗ K' ⟶ K''}
    (hc : (μ t _ _ ≫ t.map c) ▷ K ≫ c₃ = (α_ _ _ _).hom ≫ _ ◁ c₂ ≫ c₁) (X : D) :
    ((α_ _ _ _).inv ≫ (μ E _ _ ≫ E.map (exteriorMul G' F' c π)) ▷ (G.obj K ⊗ F.obj X)) ≫
        (exteriorIso ω θ K₃ X₃).hom ▷ _ ≫ exteriorMul G F c₃ (𝟙 _) =
      _ ◁ ((exteriorIso ω θ K₂ X₂).hom ▷ _ ≫ exteriorMul G F c₂ (𝟙 _)) ≫
        (exteriorIso ω θ K₁ X₁).hom ▷ _ ≫
          exteriorMul G F c₁ ((α_ _ _ _).inv ≫ (μ d _ _ ≫ d.map π) ▷ X) := by
  have h := exteriorMul_associativity G F hc (π := μ d _ _ ≫ d.map π) (X := X) (π₃ := 𝟙 _)
    (π₂ := 𝟙 _) (π₁ := (α_ _ _ _).inv ≫ (μ d _ _ ≫ d.map π) ▷ X) (by simp)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc, Category.assoc,
    ← comp_whiskerRight_assoc, μ_comp_exteriorIso, comp_whiskerRight_assoc, h, tensorHom_def',
    comp_whiskerRight_assoc]
  monoidal

end Step

variable (M : C) {K : T'} (X : D') {K₀ K' : T} (c : t.obj K ⊗ K₀ ≅ K')

/-- Values of exterior products, times an exterior product. -/
def valueIso (Y : D) : (M ⊗ E.obj (G'.obj K ⊗ F'.obj X)) ⊗ G.obj K₀ ⊗ F.obj Y ≅
    M ⊗ G.obj K' ⊗ F.obj (d.obj X ⊗ Y) :=
  α_ _ _ _ ≪≫ whiskerLeftIso M (whiskerRightIso (exteriorIso ω θ K X) _ ≪≫
    asIso (exteriorMul G F c.hom (𝟙 (d.obj X ⊗ Y))))

theorem valueIso_naturality {Y Y' : D} (φ : Y ⟶ Y') : _ ◁ _ ◁ F.map φ ≫
    (valueIso ω θ M X c Y').hom = (valueIso ω θ M X c Y).hom ≫ _ ◁ _ ◁ F.map (_ ◁ φ) := by
  have h := exteriorMul_naturality G F c.hom (π := 𝟙 (d.obj X ⊗ Y)) (π' := 𝟙 (d.obj X ⊗ Y'))
    ((Category.comp_id (d.obj X ◁ φ)).trans (Category.id_comp _).symm)
  simp only [valueIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, asIso_hom,
    Category.assoc]
  rw [tensor_whiskerLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc, h,
    ← MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable {P : C ⥤ D} (adj : F ⊣ P) [∀ Y X, IsIso (adj.projectionMapRight Y X)]

/-- **Direct images of values of exterior products**, times an exterior product. -/
def imageIso (Y : D) : P.obj (M ⊗ G.obj K') ⊗ d.obj X ⊗ Y ≅
    P.obj ((M ⊗ E.obj (G'.obj K ⊗ F'.obj X)) ⊗ G.obj K₀ ⊗ F.obj Y) :=
  asIso (productMap G adj M K' (d.obj X ⊗ Y)) ≪≫ P.mapIso (valueIso ω θ M X c Y).symm

theorem imageIso_naturality {Y Y' : D} (φ : Y ⟶ Y') : _ ◁ _ ◁ φ ≫ (imageIso ω θ M X c adj Y').hom =
    (imageIso ω θ M X c adj Y).hom ≫ P.map (_ ◁ _ ◁ F.map φ) := by
  have h := valueIso_naturality ω θ M X c φ
  have h' : _ ◁ _ ◁ F.map (d.obj X ◁ φ) ≫ (valueIso ω θ M X c Y').inv =
      (valueIso ω θ M X c Y).inv ≫ _ ◁ _ ◁ F.map φ := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  simp only [imageIso, productMap, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% projectionMapRight_naturality_right adj]
  simp only [← Functor.map_comp]
  rw [← h', ← associator_naturality_right_assoc]

variable {M X c} [MonoidalCategory D'] [MonoidalCategory T'] [F'.Monoidal] [G'.Monoidal]
  [d.Monoidal] [t.Monoidal] [NatTrans.IsMonoidal ω.hom] [NatTrans.IsMonoidal θ.hom]

/-- **Multiplication by `u` on the direct images** of values of exterior products. -/
theorem imageIso_step {K₁ K₃ : T'} {p : K₁ ⊗ K ⟶ K₃} {X₁ X₃ : D'} (π : X₁ ⊗ X ⟶ X₃) {K'' : T}
    {c₃ : t.obj K₃ ⊗ K₀ ≅ K''} {c₁ : t.obj K₁ ⊗ K' ⟶ K''}
    (hc : (μ t _ _ ≫ t.map p) ▷ K₀ ≫ c₃.hom = (α_ _ _ _).hom ≫ _ ◁ c.hom ≫ c₁)
    (u : M ⟶ M ⊗ E.obj (G'.obj K₁ ⊗ F'.obj X₁)) (Y : D) :
    (imageStep G (u ≫ M ◁ (exteriorIso ω θ K₁ X₁).hom) c₁ adj ▷ (d.obj X ⊗ Y) ≫ (α_ _ _ _).hom ≫
        _ ◁ ((α_ _ _ _).inv ≫ (μ d _ _ ≫ d.map π) ▷ Y)) ≫ (imageIso ω θ M X₃ c₃ adj Y).hom =
      (imageIso ω θ M X c adj Y).hom ≫
        P.map ((u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ (μ E _ _ ≫ E.map (exteriorMul G' F' p π))) ▷ _) := by
  have h := whiskerRight_step_comp u (whiskerRight_exteriorMul ω θ π hc Y)
  have h' := imageStep_comp G (u ≫ M ◁ (exteriorIso ω θ K₁ X₁).hom) c₁ adj
    ((α_ _ _ _).inv ≫ (μ d _ _ ≫ d.map π) ▷ Y)
  simp only [imageIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, h', Category.assoc, Category.assoc, ← P.map_comp, ← P.map_comp]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact h.symm

end Values

end MainEquivalence
