import Canon.Lemmas.MainEquivalence.Reducible.ExteriorVectors

/-!
# Mates of arrows along a copairing

Let `F` be a monoidal functor, and let `𝟙 ⟶ R ⊗ V` be a copairing.  An arrow `F R ⟶ M ⊗ K` has a
mate, a vector with values in `M ⊗ K ⊗ F V`.  Monoidal functors send mates to mates.  If `F` has a
right adjoint `P` with a projection formula, and products with the arrow are bijective, then so are
products with the vector with values in `P (M ⊗ K) ⊗ V` that its mate gives.

## Main definitions

* `MainEquivalence.mateVector`: the mate.

## Main results

* `MainEquivalence.map_mateVector`: values of mates.
* `MainEquivalence.map_vector_whiskerRight`: values of vectors in terms of functions.
* `MainEquivalence.bijective_imageVector_mateVector`: products with mates.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal ProperPushforward

noncomputable section

namespace MainEquivalence

section

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  (F : D ⥤ C) [F.Monoidal] {M K : C} {R V : D}

/-- **The mate of an arrow** `F R ⟶ M ⊗ K` along a copairing of `R` and `V`. -/
def mateVector (c : 𝟙_ D ⟶ R ⊗ V) (w : F.obj R ⟶ M ⊗ K) : 𝟙_ C ⟶ M ⊗ K ⊗ F.obj V :=
  ε F ≫ F.map c ≫ δ F R V ≫ w ▷ F.obj V ≫ (α_ _ _ _).hom

/-- Mates are natural. -/
theorem mateVector_comp (c : 𝟙_ D ⟶ R ⊗ V) (w : F.obj R ⟶ M ⊗ K) {M' K' : C} (m : M ⟶ M')
    (a : K ⟶ K') : mateVector F c (w ≫ (m ⊗ₘ a)) = mateVector F c w ≫ (m ⊗ₘ a ▷ F.obj V) := by
  simp [mateVector, tensorHom_def]

end

section Image

variable {C D T : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  [Category* T] (G : T ⥤ C) {F : D ⥤ C} [F.Monoidal] {P : C ⥤ D} (adj : F ⊣ P)
  [∀ Y X, IsIso (adj.projectionMapRight Y X)] {M : C}

omit [∀ Y X, IsIso (adj.projectionMapRight Y X)] in
/-- Products of direct images are natural. -/
theorem productMap_naturality (K : T) {X Y : D} (f : X ⟶ Y) :
    P.obj (M ⊗ G.obj K) ◁ f ≫ productMap G adj M K Y =
      productMap G adj M K X ≫ P.map (M ◁ G.obj K ◁ F.map f) := by
  rw [productMap, productMap, ← Category.assoc, projectionMapRight_naturality_right, Category.assoc,
    Category.assoc, ← P.map_comp, ← P.map_comp]
  simp

/-- **Products with the mate of an arrow** are bijective if products with the arrow are. -/
theorem bijective_imageVector_mateVector {K : T} {V R E : D} {c : 𝟙_ D ⟶ R ⊗ V}
    (hc : Function.Bijective fun f : V ⟶ E => c ≫ R ◁ f) {w : F.obj R ⟶ M ⊗ G.obj K}
    (h : Function.Bijective fun g : 𝟙_ D ⟶ R ⊗ E => F.map g ≫ δ F R E ≫ w ▷ F.obj E) :
    Function.Bijective fun f : V ⟶ E =>
      imageVector G adj (mateVector F c w) ≫ P.obj (M ⊗ G.obj K) ◁ f := by
  refine ((asIso (productMap G adj M K E)).homToEquiv.comp_bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp (((adj.homEquiv _ _).bijective.comp
    ((α_ M (G.obj K) (F.obj E)).homToEquiv.bijective.comp h)).comp hc)
  have h₁ : F.map (c ≫ R ◁ f) ≫ δ F R E ≫ w ▷ F.obj E =
      F.map c ≫ δ F R V ≫ w ▷ F.obj V ≫ _ ◁ F.map f := by
    rw [Functor.map_comp, Category.assoc, ← δ_natural_right_assoc, whisker_exchange]
  simp only [Function.comp_apply, Iso.homToEquiv_apply, asIso_hom, Category.assoc, h₁,
    productMap_naturality]
  rw [← Category.assoc (imageVector _ _ _), imageVector_comp_productMap,
    ← adj.homEquiv_naturality_right]
  simp [mateVector]

end Image

section Values

variable {A C D T D' T' : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  [Category* C] [MonoidalCategory C] [BraidedCategory C] [Category* D] [MonoidalCategory D]
  [Category* T] [Category* D'] [MonoidalCategory D'] [Category* T'] {E : A ⥤ C} [E.Braided]
  {F : D ⥤ C} [F.Monoidal] {G : T ⥤ C} {F' : D' ⥤ A} [F'.Monoidal]
  {G' : T' ⥤ A} {d : D' ⥤ D} [d.Monoidal] {t : T' ⥤ T} (ω : F' ⋙ E ≅ d ⋙ F)
  [NatTrans.IsMonoidal ω.hom] (θ : G' ⋙ E ≅ t ⋙ G)

/-- Copairings under isomorphic monoidal functors. -/
theorem map_copairing_comp {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (ω : F ≅ G)
    [NatTrans.IsMonoidal ω.hom] {R V : C} (c : 𝟙_ C ⟶ R ⊗ V) :
    (ε F ≫ F.map c ≫ δ F R V) ≫ _ ◁ ω.hom.app V =
      (ε G ≫ G.map c ≫ δ G R V) ≫ ω.inv.app R ▷ _ := by
  have h := NatTrans.IsMonoidal.tensor (τ := ω.hom) R V
  have h' : δ F R V ≫ (ω.hom.app R ⊗ₘ ω.hom.app V) = ω.hom.app (R ⊗ V) ≫ δ G R V := by
    rw [← cancel_mono (μ G R V), Category.assoc, Category.assoc, ← h, Functor.Monoidal.δ_μ_assoc,
      Functor.Monoidal.δ_μ, Category.comp_id]
  have h₁ : δ F R V ≫ _ ◁ ω.hom.app V = ω.hom.app (R ⊗ V) ≫ δ G R V ≫ ω.inv.app R ▷ _ := by
    rw [← reassoc_of% h', tensorHom_def', Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id_app, id_whiskerRight, Category.comp_id]
  simp only [Category.assoc]
  rw [h₁, ω.hom.naturality_assoc, ← NatTrans.IsMonoidal.unit (τ := ω.hom), Category.assoc]

/-- **Values of mates** are mates of values. -/
theorem map_mateVector {R V : D'} (c : 𝟙_ D' ⟶ R ⊗ V) {M : A} {K : T'}
    (w : F'.obj R ⟶ M ⊗ G'.obj K) :
    (ε E ≫ E.map (mateVector F' c w) ≫ δ E _ _) ≫ E.obj M ◁ (exteriorIso ω θ K V).hom =
      mateVector F (ε d ≫ d.map c ≫ δ d R V)
        (ω.inv.app R ≫ E.map w ≫ δ E _ _ ≫ _ ◁ θ.hom.app K) := by
  have h₁ : E.map (w ▷ F'.obj V) ≫ E.map (α_ _ _ _).hom ≫ δ E _ _ ≫ _ ◁ δ E _ _ =
      δ E _ _ ≫ (E.map w ≫ δ E _ _) ▷ _ ≫ (α_ _ _ _).hom := by
    rw [← Functor.OplaxMonoidal.associativity, ← δ_natural_left_assoc, comp_whiskerRight_assoc]
  have h₂ := map_copairing_comp ω c
  have h₃ {A₁ A₂ A₃ A₄ B₁ B₂ : C} (x : A₁ ⟶ A₂ ⊗ A₃) (a : A₃ ⟶ A₄) (b : B₁ ⟶ B₂) :
      x ▷ B₁ ≫ (α_ _ _ _).hom ≫ A₂ ◁ (a ⊗ₘ b) =
        A₁ ◁ b ≫ (x ≫ A₂ ◁ a) ▷ B₂ ≫ (α_ _ _ _).hom := by
    rw [whisker_exchange_assoc]
    simp [tensorHom_def]
  simp only [mateVector, exteriorIso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    tensorIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc, comp_ε, comp_δ, Functor.comp_map,
    MonoidalCategory.whiskerLeft_comp] at h₂ ⊢
  rw [reassoc_of% h₁, h₃, reassoc_of% h₂]
  simp

end Values

section Functions

variable {C C₁ D D₁ : Type*} [Category* C] [MonoidalCategory C] [Category* C₁]
  [MonoidalCategory C₁] [Category* D] [MonoidalCategory D] [Category* D₁] [MonoidalCategory D₁]
  {P : C ⥤ C₁} [P.Monoidal] {Q : D ⥤ D₁} [Q.Monoidal] {E : C ⥤ D} [E.Monoidal] {E₁ : C₁ ⥤ D₁}
  [E₁.Monoidal] (e : P ⋙ E₁ ≅ E ⋙ Q) [NatTrans.IsMonoidal e.hom]

/-- **Values of vectors in terms of functions.** -/
theorem map_vector_whiskerRight {A O : C} {w : P.obj A ⟶ 𝟙_ C₁} {j : 𝟙_ C ⟶ A ⊗ O} {κ : 𝟙_ C₁ ⟶ P.obj O}
    (hj : P.map j ≫ δ P A O ≫ w ▷ _ ≫ (λ_ _).hom = η P ≫ κ) {M : D} {α : Q.obj M ⟶ 𝟙_ D₁}
    {s : E.obj A ⟶ M} (hs : Q.map s ≫ α = e.inv.app A ≫ E₁.map w ≫ η E₁) :
    Q.map ((ε E ≫ E.map j ≫ δ E A O) ≫ s ▷ _) ≫ δ Q _ _ ≫ α ▷ _ ≫ (λ_ _).hom =
      η Q ≫ ε E₁ ≫ E₁.map κ ≫ e.hom.app O := by
  have h₁ := map_copairing_comp e j
  have h₂ : E₁.map (δ P A O) ≫ δ E₁ _ _ ≫ (E₁.map w ≫ η E₁) ▷ _ ≫ (λ_ _).hom =
      E₁.map (δ P A O ≫ w ▷ _ ≫ (λ_ _).hom) := by
    rw [comp_whiskerRight_assoc, δ_natural_left_assoc, left_unitality_hom, ← E₁.map_comp,
      ← E₁.map_comp]
  have h₃ : E₁.map (P.map j) ≫ E₁.map (δ P A O ≫ w ▷ _ ≫ (λ_ _).hom) =
      E₁.map (η P) ≫ E₁.map κ := by
    rw [← E₁.map_comp, hj, E₁.map_comp]
  simp only [comp_ε, comp_δ, Functor.comp_map, Category.assoc] at h₁
  have h₄ : δ Q (E.obj A) (E.obj O) ≫ Q.map s ▷ _ = Q.map (s ▷ E.obj O) ≫ δ Q _ _ :=
    δ_natural_left Q s _
  have h₅ : Q.map (ε E) = η Q ≫ ε Q ≫ Q.map (ε E) := by simp
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₄, ← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc, h₅]
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% h₂,
    reassoc_of% h₃, ← E₁.map_comp_assoc]
  simp

end Functions

end MainEquivalence
