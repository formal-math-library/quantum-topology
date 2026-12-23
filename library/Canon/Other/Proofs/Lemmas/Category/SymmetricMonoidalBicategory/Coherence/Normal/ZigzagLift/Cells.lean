import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.Outside
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Passage.Cusp

/-!
# Cells of a zigzag with a letter in front

The passages of the layers of a zigzag compose to slides, and a straightened path is straightened
behind the passage of an exchange.

## Main results

* `evUnderPassage_eq`: a removed pair passed behind a factor is the slide tensored on the left.
* `zigzagPass_conj`, `straighten_conj`: the two rearrangements.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

/-- Tensoring on the left respects the associator, on inverses. -/
theorem comp₃TensorLeft_assoc_inv (y : M) {p q r t : M} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t) :
    (comp₃TensorLeft y f g h).inv ≫ (α_ _ _ _).inv ≫ (compTensorLeft y f g).hom ▷ _ =
      tensorHom₂ (𝟙 (𝟙 y)) (α_ f g h).inv ≫ (compTensorLeft y (f ≫ g) h).inv := by
  have : IsIso (tensorHom₂ (𝟙 (𝟙 y)) (α_ f g h).hom) :=
    inferInstanceAs (IsIso (tensorIso (Iso.refl _) (α_ f g h)).hom)
  rw [show (comp₃TensorLeft y f g h).inv =
      (compTensorLeft y f (g ≫ h)).inv ≫ _ ◁ (compTensorLeft y g h).inv from rfl,
    ← cancel_mono (compTensorLeft y (f ≫ g) h).hom,
    ← cancel_mono (tensorHom₂ (𝟙 (𝟙 y)) (α_ f g h).hom)]
  simp only [Category.assoc]
  rw [compTensorLeft_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id, ← HomFunctor.tensorHom₂_comp, Iso.inv_hom_id,
    Category.comp_id, HomFunctor.tensorHom₂_id]

/-- A removed pair passed behind another factor, by the slide tensored on the left. -/
theorem evUnderPassage_eq {a b : M} (e : tensorObj a b ⟶ unit) (x y z : M) :
    evUnderPassage e x y z =
      BicatSquare.changeEnds (Iso.refl _) (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _)
        (BicatSquare.paste (swapHeadNat (𝟙 x) (𝟙 y) (evHead e z))
          (whiskerLeftIso _ (tensorId y (tensorObj x z)) ≪≫ ρ_ _ ≪≫
            (tensorIso (Iso.refl (𝟙 y)) (evHeadSlide e x z).symm ≪≫
              (comp₃TensorLeft y (swapHead x a (tensorObj b z)) (tensorHom (𝟙 a) (swapHead x b z))
                (evHead e (tensorObj x z))).symm) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso (compTensorLeft y (swapHead x a (tensorObj b z))
              (tensorHom (𝟙 a) (swapHead x b z))) _)) := by
  simp only [evUnderPassage, BicatSquare.passUnder]
  rw [evPassage_eq]
  congr 2
  ext
  have k₁ := compTensorLeft_comp_id y (tensorHom (𝟙 x) (evHead e z))
  have e₁ : tensorHom (𝟙 y) (tensorHom (𝟙 x) (evHead e z)) ◁
        (tensorId y (tensorObj x z)).hom ≫ (ρ_ _).hom =
      (compTensorLeft y (tensorHom (𝟙 x) (evHead e z)) (𝟙 _)).hom ≫
        tensorHom₂ (𝟙 (𝟙 y)) (ρ_ _).hom := by
    rw [← k₁, ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
      Category.id_comp]
  have e₂ := comp₃TensorLeft_assoc_inv y (swapHead x a (tensorObj b z))
    (tensorHom (𝟙 a) (swapHead x b z)) (evHead e (tensorObj x z))
  change _ = tensorHom (𝟙 y) (tensorHom (𝟙 x) (evHead e z)) ◁ (tensorId y _).hom ≫ (ρ_ _).hom ≫
    (tensorHom₂ (𝟙 (𝟙 y)) (evHeadSlide e x z).inv ≫ (comp₃TensorLeft y _ _ _).inv) ≫
      (α_ _ _ _).inv ≫ (compTensorLeft y _ _).hom ▷ _
  rw [Category.assoc, reassoc_of% e₁, e₂]
  simp only [BicatSquare.id, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  simp
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp
  erw [← tensor.map₂_comp_assoc]
  simp

/-- Composed squares with their common end changed. -/
theorem comp_changeEnds {B : Type*} [Bicategory B] {a₀ a₁ a₂ b₀ b₁ b₂ : B} {u u' : a₀ ⟶ b₀}
    {v v' : a₁ ⟶ b₁} {w w' : a₂ ⟶ b₂} {f : a₀ ⟶ a₁} {g : b₀ ⟶ b₁} {f' : a₁ ⟶ a₂} {g' : b₁ ⟶ b₂}
    (P : u ≅ u') (Q : v ≅ v') (R : w ≅ w') (σ : BicatSquare u v f g) (τ : BicatSquare v w f' g') :
    BicatSquare.comp (BicatSquare.changeEnds P Q σ) (BicatSquare.changeEnds Q R τ) =
      BicatSquare.changeEnds P R (BicatSquare.comp σ τ) := by
  ext
  simp

/-- A slide behind a factor, with its ends changed. -/
theorem evPass_conj {B : Type*} [Bicategory B] {A₂ A₃ A' A₄ A₅ A₆ : B} {E : A₂ ⟶ A₃}
    {s : A₃ ⟶ A'} {s₂ : A₂ ⟶ A₄} {E₂ : A₄ ⟶ A'} {r₁ : A₄ ⟶ A₅} {r₂ : A₅ ⟶ A₆} {V : A₆ ⟶ A'}
    {tI : A' ⟶ A'} {Tb : A₄ ⟶ A₆} (i : tI ≅ 𝟙 A') (Z : r₁ ≫ r₂ ≅ Tb)
    (n : BicatSquare s₂ s E E₂) (η : E₂ ≅ r₁ ≫ r₂ ≫ V) :
    BicatSquare.changeEnds (Iso.refl _) (whiskerLeftIso s i ≪≫ ρ_ s)
        (BicatSquare.paste n (whiskerLeftIso E₂ i ≪≫ ρ_ E₂ ≪≫ η ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Z V : BicatSquare Tb tI E₂ V)) =
      BicatSquare.changeEnds (α_ _ _ _ ≪≫ whiskerLeftIso s₂ Z) (Iso.refl _)
        (n ≪≫ whiskerLeftIso s₂ η ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ _ _ _) V ≪≫ whiskerRightIso (α_ _ _ _).symm V :
          BicatSquare ((s₂ ≫ r₁) ≫ r₂) s E V) := by
  have hn : E ◁ s ◁ i.inv ≫ (α_ E s tI).inv ≫ n.hom ▷ tI ≫ (α_ s₂ E₂ tI).hom ≫
      s₂ ◁ E₂ ◁ i.hom = (α_ E s (𝟙 A')).inv ≫ n.hom ▷ 𝟙 A' ≫ (α_ s₂ E₂ (𝟙 A')).hom := by
    calc
      _ = (α_ E s (𝟙 A')).inv ≫ ((E ≫ s) ◁ i.inv ≫ n.hom ▷ tI) ≫ (s₂ ≫ E₂) ◁ i.hom ≫
            (α_ s₂ E₂ (𝟙 A')).hom := by bicategory
      _ = _ := by
        rw [whisker_exchange, Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
          whiskerLeft_id, Category.id_comp]
  ext
  simp [reassoc_of% hn]

/-- The composite of the squares of a passage, as a composite of slides. -/
theorem zigzagPass_conj {B : Type*} [Bicategory B] {A A' A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ : B}
    {C : A ⟶ A₁} {W : A₁ ⟶ A₂} {E : A₂ ⟶ A₃} {s : A₃ ⟶ A'} {s₂ : A₂ ⟶ A₄} {E₂ : A₄ ⟶ A'}
    {r₁ : A₄ ⟶ A₅} {r₂ : A₅ ⟶ A₆} {V : A₆ ⟶ A'} {S₀ : A₁ ⟶ A₇} {S₁ : A₇ ⟶ A₈} {W' : A₈ ⟶ A₅}
    {t : A₈ ⟶ A₉} {W'' : A₉ ⟶ A₆} {s₀ : A ⟶ A'} {Cx : A ⟶ A₈} {Cy : A' ⟶ A₉}
    {WE : A₁ ⟶ A₃} {CWE : A ⟶ A₃} {tI : A' ⟶ A'} {Ta : A₇ ⟶ A₉} {Tb : A₄ ⟶ A₆}
    (D₂ : W ≫ E ≅ WE) (D₁ : C ≫ WE ≅ CWE) (i : tI ≅ 𝟙 A') (Z : S₁ ≫ t ≅ Ta) (Z' : r₁ ≫ r₂ ≅ Tb)
    (n : BicatSquare s₂ s E E₂) (η : E₂ ≅ r₁ ≫ r₂ ≫ V) (β : S₀ ≫ S₁ ≫ W' ≅ W ≫ s₂ ≫ r₁)
    (σ : BicatSquare t r₂ W' W'') (γ : C ≫ S₀ ≫ S₁ ≅ Cx) (ν : BicatSquare Cx Cy s₀ t) :
    whiskerRightIso (whiskerLeftIso C D₂ ≪≫ D₁) s ≪≫
    (BicatSquare.changeSides D₁ (Iso.refl _)
      (BicatSquare.comp
        (BicatSquare.changeEnds (Iso.refl _) (α_ _ _ _ ≪≫ whiskerLeftIso S₀ Z)
          (Iso.symm (BicatSquare.changeSides (λ_ s₀) (Iso.refl _)
            (BicatSquare.comp ((γ ≪≫ (λ_ _).symm).symm :
              BicatSquare C Cx (𝟙 A) (S₀ ≫ S₁)) ν)) :
            BicatSquare s₀ ((S₀ ≫ S₁) ≫ t) C Cy))
        (BicatSquare.changeSides D₂ (Iso.refl _)
          (BicatSquare.comp
            (BicatSquare.changeEnds (α_ _ _ _ ≪≫ whiskerLeftIso S₀ Z)
              (α_ _ _ _ ≪≫ whiskerLeftIso s₂ Z')
              (BicatSquare.paste ((α_ _ _ _ ≪≫ β).symm :
                BicatSquare (S₀ ≫ S₁) (s₂ ≫ r₁) W W') σ))
            (BicatSquare.changeEnds (Iso.refl _) (whiskerLeftIso s i ≪≫ ρ_ s)
              (BicatSquare.paste n
                (whiskerLeftIso E₂ i ≪≫ ρ_ E₂ ≪≫ η ≪≫ (α_ _ _ _).symm ≪≫
                  whiskerRightIso Z' V : BicatSquare Tb tI E₂ V))))))) =
      Iso.refl _ ≪⊗≫ whiskerLeftIso C (whiskerLeftIso W n) ≪⊗≫
        whiskerLeftIso C (whiskerLeftIso W (whiskerLeftIso s₂ η)) ≪⊗≫
        whiskerLeftIso C (whiskerRightIso β.symm (r₂ ≫ V)) ≪⊗≫
        whiskerLeftIso C (whiskerLeftIso S₀ (whiskerLeftIso S₁ (whiskerRightIso σ V))) ≪⊗≫
        whiskerRightIso γ (t ≫ W'' ≫ V) ≪⊗≫ whiskerRightIso ν.symm (W'' ≫ V) ≪⊗≫ Iso.refl _ := by
  rw [evPass_conj, comp_changeEnds, BicatSquare.comp_changeSides_right, comp_changeEnds]
  ext
  simp
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  simp
  bicategory

/-- A straightened path is straightened behind the passage of an exchange. -/
theorem straighten_conj {B : Type*} [Bicategory B] {A A' : B} {w u : A ⟶ A} {s : A ⟶ A'}
    {s' : A' ⟶ A} {u' : A' ⟶ A'} (κ : w ≅ u) (θ : u ≅ 𝟙 A) (θ' : u' ≅ 𝟙 A') (i : s ≫ s' ≅ 𝟙 A)
    (P : u ≫ s ≅ s ≫ u')
    (h : θ.hom ▷ s ≫ (λ_ s).hom ≫ (ρ_ s).inv = P.hom ≫ s ◁ θ'.hom) :
    κ ≪≫ θ = Iso.refl _ ≪⊗≫ whiskerLeftIso w i.symm ≪⊗≫
      whiskerRightIso (whiskerRightIso κ s ≪≫ P) s' ≪⊗≫
      whiskerRightIso (whiskerLeftIso s θ') s' ≪⊗≫ i ≪⊗≫ Iso.refl _ := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  calc
    _ = 𝟙 _ ⊗≫ κ.hom ⊗≫ θ.hom ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((κ.hom ≫ θ.hom) ▷ 𝟙 A ≫ 𝟙 A ◁ i.inv) ⊗≫ i.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ w ◁ i.inv ⊗≫ κ.hom ▷ (s ≫ s') ⊗≫
          (θ.hom ▷ s ≫ (λ_ s).hom ≫ (ρ_ s).inv) ▷ s' ⊗≫ i.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h]; bicategory

/-- A letter in front of three layers. -/
theorem Layers.evalLift_triple {G : List O → List O → Type*}
    {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} (x : O) {L L₁ L₂ L₃ : List O}
    (f : Layer G L L₁) (g : Layer G L₁ L₂) (h : Layer G L₂ L₃) :
    (Layers.cons f (.cons g (.single h))).evalLift obj hom x =
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
        comp₃TensorLeft (obj x) (f.eval obj hom) (g.eval obj hom) (h.eval obj hom) ≪≫
        tensorIso (Iso.refl _) (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))).symm := by
  change whiskerLeftIso _ ((Layers.cons g (.single h)).evalLift obj hom x) ≪≫ _ = _
  rw [Layers.evalLift_pair]
  ext
  have k := HomFunctor.compTensorLeft_natural_right (obj x) (f.eval obj hom)
    (whiskerLeftIso (g.eval obj hom) (ρ_ (h.eval obj hom))).inv
  simp at k ⊢
  erw [← k]

end Canon.SymmetricMonoidalBicategoryData
