import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LastVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.PentagonSquares

/-!
# The middle unit of readings

The right unit of a first factor, a rebracketing and the left unit of a second factor make the
middle unit 2-cell between their readings, by the equation (SM2.i) and naturality of the middle
unit in its second variable.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u

/-- Three squares with identity sides over a composite of three that is an identity compose to one
natural to the square with identity sides. -/
theorem BicatSquare.isNatural_of_unit_pieces {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ o₂ n m₁ k₀ k₁ k₂ k : B} {u₁ : o₀ ⟶ o₁} {u₂ : o₁ ⟶ o₂} {u₃ : o₂ ⟶ o₀}
    {w₂ : o₁ ⟶ o₀} {W V : o₀ ⟶ o₀} {A₀ : o₀ ⟶ k₀} {B₁ : o₁ ⟶ k₁} {A₁ : o₂ ⟶ k₂}
    {K₀ : k₀ ⟶ k} {K₁ : k₁ ⟶ m₁} {X₁ : m₁ ⟶ n} {f₁ : k₀ ⟶ k₁} {g₁ : k ⟶ m₁}
    {Z : k₂ ⟶ k} {f₃ : k₂ ⟶ k₀} {K : k ⟶ n}
    {C₂ : u₂ ≫ u₃ ≅ w₂} {C₁ : u₁ ≫ w₂ ≅ W} {E : V ≅ 𝟙 o₀} {T : W ⟶ V}
    {F₁ : u₁ ≫ B₁ ⟶ A₀ ≫ f₁} {I : f₁ ≫ K₁ ⟶ K₀ ≫ g₁} {R₁ : g₁ ≫ X₁ ⟶ K}
    {F₃ : u₃ ≫ A₀ ⟶ A₁ ≫ f₃} {X : f₃ ≫ K₀ ⟶ Z}
    {R₂ : u₂ ≫ A₁ ≫ Z ≫ K ≅ B₁ ≫ K₁ ≫ X₁}
    {S₁ : BicatSquare (A₀ ≫ K₀ ≫ K) (B₁ ≫ K₁ ≫ X₁) u₁ (𝟙 n)}
    {S₃ : BicatSquare (A₁ ≫ Z ≫ K) (A₀ ≫ K₀ ≫ K) u₃ (𝟙 n)}
    (h₁ : S₁.hom ≫ (ρ_ _).hom = 𝟙 _ ⊗≫ F₁ ▷ (K₁ ≫ X₁) ⊗≫ A₀ ◁ I ▷ X₁ ⊗≫ A₀ ◁ K₀ ◁ R₁ ⊗≫ 𝟙 _)
    (h₃ : S₃.hom ≫ (ρ_ _).hom = 𝟙 _ ⊗≫ F₃ ▷ (K₀ ≫ K) ⊗≫ A₁ ◁ X ▷ K ⊗≫ 𝟙 _)
    (h : 𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₀ ≫ K₀ ≫ K) ⊗≫ u₁ ◁ u₂ ◁ F₃ ▷ (K₀ ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ X ▷ K ⊗≫ u₁ ◁ R₂.hom ⊗≫ F₁ ▷ (K₁ ≫ X₁) ⊗≫ A₀ ◁ I ▷ X₁ ⊗≫
        A₀ ◁ K₀ ◁ R₁ ⊗≫ 𝟙 (A₀ ≫ K₀ ≫ K) =
      𝟙 _ ⊗≫ ((whiskerLeftIso u₁ C₂ ≪≫ C₁).hom ≫ T ≫ E.hom) ▷ (A₀ ≫ K₀ ≫ K) ⊗≫ 𝟙 _) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides C₁ (λ_ (𝟙 n)) (BicatSquare.comp S₁
        (BicatSquare.changeSides C₂ (λ_ (𝟙 n)) (BicatSquare.comp (R₂ ≪≫ (ρ_ _).symm) S₃))))
      (BicatSquare.changeSides E.symm (Iso.refl _) (BicatSquare.idSides (A₀ ≫ K₀ ≫ K))) T
      (𝟙 (𝟙 n)) := by
  dsimp [BicatSquare.IsNatural, whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ (T ≫ E.hom) ▷ (A₀ ≫ K₀ ≫ K) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (C₁.inv ≫ u₁ ◁ C₂.inv) ▷ (A₀ ≫ K₀ ≫ K) ⊗≫
        (𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ A₀ ≫ K₀ ≫ K) ⊗≫
          ((u₁ ◁ C₂.hom ≫ C₁.hom) ≫ T ≫ E.hom) ▷ (A₀ ≫ K₀ ≫ K) ⊗≫ 𝟙 (A₀ ≫ K₀ ≫ K)) ⊗≫ 𝟙 _ := by
      conv_lhs => rw [show T ≫ E.hom = (C₁.inv ≫ u₁ ◁ C₂.inv) ≫
        ((u₁ ◁ C₂.hom ≫ C₁.hom) ≫ T ≫ E.hom) by simp]
      simp only [comp_whiskerRight, Category.assoc]
      bicategory
    _ = 𝟙 _ ⊗≫ (C₁.inv ≫ u₁ ◁ C₂.inv) ▷ (A₀ ≫ K₀ ≫ K) ⊗≫
        (u₁ ◁ u₂ ◁ (S₃.hom ≫ (ρ_ _).hom) ⊗≫ u₁ ◁ R₂.hom ⊗≫
          (S₁.hom ≫ (ρ_ _).hom)) ⊗≫ 𝟙 _ := by
      rw [← h, h₁, h₃]
      bicategory
    _ = _ := by bicategory

/-- Five cells of a middle unit of readings paste to the middle unit, by the equation of the middle
unit and its naturality. -/
theorem middleUnit_pasting {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ o₂ a₁ c₁ c₂ d₁ d₂ q r n : B} {u₁ : o₀ ⟶ o₁} {u₂ : o₁ ⟶ o₂} {u₃ : o₂ ⟶ o₀}
    {t : o₀ ⟶ q} {Q : q ⟶ r} {K : r ⟶ n} {A₁ : o₂ ⟶ a₁} {e : a₁ ⟶ q} {A : a₁ ⟶ c₁} {x : c₁ ⟶ q}
    {g₂ : c₁ ⟶ c₂} {g₃ : c₂ ⟶ r} {Z : a₁ ⟶ r} {B₁ : o₁ ⟶ d₁} {A₂ : d₁ ⟶ c₁} {w : q ⟶ d₁}
    {B₂ : d₁ ⟶ d₂} {A₃ : d₂ ⟶ c₂} {w₂ : r ⟶ d₂}
    (N₂ : u₃ ≫ t ⟶ A₁ ≫ e) (η₀ : e ⟶ A ≫ x) (θ : x ≫ Q ⟶ g₂ ≫ g₃) (D : Z ≅ A ≫ g₂ ≫ g₃)
    (X : e ≫ Q ⟶ Z) (K₀ : u₂ ≫ A₁ ≫ A ⟶ B₁ ≫ A₂) (K₁ : A₂ ≫ g₂ ⟶ B₂ ≫ A₃)
    (F₄ : u₁ ≫ B₁ ⟶ t ≫ w) (I : w ≫ B₂ ⟶ Q ≫ w₂) (μ : w ≫ A₂ ≫ x ⟶ 𝟙 q)
    (μ' : w₂ ≫ A₃ ≫ g₃ ⟶ 𝟙 r) (T : u₁ ≫ u₂ ≫ u₃ ⟶ 𝟙 o₀)
    (hX : X = 𝟙 (e ≫ Q) ⊗≫ η₀ ▷ Q ⊗≫ A ◁ θ ⊗≫ D.inv)
    (five : 𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ t) ⊗≫ u₁ ◁ u₂ ◁ N₂ ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ⊗≫ u₁ ◁ K₀ ▷ x ⊗≫
        F₄ ▷ (A₂ ≫ x) ⊗≫ t ◁ μ ⊗≫ 𝟙 t = 𝟙 _ ⊗≫ T ▷ t ⊗≫ 𝟙 t)
    (nat : 𝟙 (w ≫ A₂ ≫ x ≫ Q) ⊗≫ w ◁ A₂ ◁ θ ⊗≫ w ◁ K₁ ▷ g₃ ⊗≫ I ▷ (A₃ ≫ g₃) ⊗≫ Q ◁ μ' ⊗≫
        𝟙 Q = 𝟙 _ ⊗≫ μ ▷ Q ⊗≫ 𝟙 _) :
    𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ t ≫ Q ≫ K) ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (Q ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ X ▷ K ⊗≫
        u₁ ◁ (𝟙 (u₂ ≫ A₁ ≫ Z ≫ K) ⊗≫ u₂ ◁ A₁ ◁ D.hom ▷ K ⊗≫ K₀ ▷ (g₂ ≫ g₃ ≫ K) ⊗≫
          B₁ ◁ K₁ ▷ (g₃ ≫ K) ⊗≫ 𝟙 (B₁ ≫ B₂ ≫ A₃ ≫ g₃ ≫ K)) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ g₃ ≫ K) ⊗≫ t ◁ I ▷ (A₃ ≫ g₃ ≫ K) ⊗≫
        t ◁ Q ◁ (𝟙 (w₂ ≫ A₃ ≫ g₃ ≫ K) ⊗≫ μ' ▷ K ⊗≫ 𝟙 K) ⊗≫ 𝟙 (t ≫ Q ≫ K) =
      𝟙 _ ⊗≫ T ▷ (t ≫ Q ≫ K) ⊗≫ 𝟙 _ := by
  subst hX
  calc
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (Q ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ▷ (Q ≫ K) ⊗≫
        u₁ ◁ u₂ ◁ A₁ ◁ A ◁ θ ▷ K ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ (D.inv ≫ D.hom) ▷ K ⊗≫
        u₁ ◁ K₀ ▷ (g₂ ≫ g₃ ≫ K) ⊗≫ u₁ ◁ B₁ ◁ K₁ ▷ (g₃ ≫ K) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ g₃ ≫ K) ⊗≫ t ◁ I ▷ (A₃ ≫ g₃ ≫ K) ⊗≫ t ◁ Q ◁ μ' ▷ K ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (Q ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ▷ (Q ≫ K) ⊗≫
        u₁ ◁ ((u₂ ≫ A₁ ≫ A) ◁ θ ▷ K ≫ K₀ ▷ ((g₂ ≫ g₃) ≫ K)) ⊗≫
        u₁ ◁ B₁ ◁ K₁ ▷ (g₃ ≫ K) ⊗≫
        F₄ ▷ (B₂ ≫ A₃ ≫ g₃ ≫ K) ⊗≫ t ◁ I ▷ (A₃ ≫ g₃ ≫ K) ⊗≫ t ◁ Q ◁ μ' ▷ K ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (Q ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ▷ (Q ≫ K) ⊗≫
        u₁ ◁ K₀ ▷ (x ≫ Q ≫ K) ⊗≫
        ((u₁ ≫ B₁) ◁ (A₂ ◁ θ ▷ K ⊗≫ K₁ ▷ (g₃ ≫ K) ⊗≫ 𝟙 (B₂ ≫ A₃ ≫ g₃ ≫ K)) ≫
          F₄ ▷ (B₂ ≫ A₃ ≫ g₃ ≫ K)) ⊗≫
        t ◁ I ▷ (A₃ ≫ g₃ ≫ K) ⊗≫ t ◁ Q ◁ μ' ▷ K ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N₂ ▷ (Q ≫ K) ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ▷ (Q ≫ K) ⊗≫
        u₁ ◁ K₀ ▷ (x ≫ Q ≫ K) ⊗≫ F₄ ▷ (A₂ ≫ x ≫ Q ≫ K) ⊗≫
        t ◁ (𝟙 (w ≫ A₂ ≫ x ≫ Q) ⊗≫ w ◁ A₂ ◁ θ ⊗≫ w ◁ K₁ ▷ g₃ ⊗≫ I ▷ (A₃ ≫ g₃) ⊗≫
          Q ◁ μ' ⊗≫ 𝟙 Q) ▷ K ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((u₁ ≫ u₂ ≫ u₃) ≫ t) ⊗≫ u₁ ◁ u₂ ◁ N₂ ⊗≫ u₁ ◁ u₂ ◁ A₁ ◁ η₀ ⊗≫
          u₁ ◁ K₀ ▷ x ⊗≫ F₄ ▷ (A₂ ≫ x) ⊗≫ t ◁ μ ⊗≫ 𝟙 t) ▷ (Q ≫ K) ⊗≫ 𝟙 _ := by
      rw [nat]; bicategory
    _ = _ := by rw [five]; bicategory

/-- The image of a cell followed by another behind it is made of their images. -/
theorem map_comp_cell {B : Type u} [Bicategory.{w, v} B] {C : Type*} [Bicategory C] (F : B ⥤ᵖ C)
    {a b c d k : B} {e : a ⟶ c} {Q : c ⟶ d} {A : a ⟶ b} {x : b ⟶ c} {g₂ : b ⟶ k} {g₃ : k ⟶ d}
    (η : e ⟶ A ≫ x) (θ : x ≫ Q ⟶ g₂ ≫ g₃) :
    (F.mapComp e Q).inv ≫ F.map₂ (η ▷ Q ≫ (α_ A x Q).hom ≫ A ◁ θ) =
      𝟙 (F.map e ≫ F.map Q) ⊗≫ (F.map₂ η ≫ (F.mapComp A x).hom) ▷ F.map Q ⊗≫
        F.map A ◁ ((F.mapComp x Q).inv ≫ F.map₂ θ ≫ (F.mapComp g₂ g₃).hom) ⊗≫
        (map₃Iso F A g₂ g₃).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (F.map₂ η ≫ (F.mapComp A x).hom) ▷ F.map Q ⊗≫
        F.map A ◁ ((F.mapComp x Q).inv ≫ F.map₂ θ ≫
          ((F.mapComp g₂ g₃).hom ≫ (F.mapComp g₂ g₃).inv)) ⊗≫
        (F.mapComp A (g₂ ≫ g₃)).inv := by
      rw [Iso.hom_inv_id, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp,
        Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]
      simp [Pseudofunctor.map₂_associator]
      bicategory
    _ = _ := by
      simp only [map₃Iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      bicategory

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory HomFunctor

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b c c' : M}

/-- The middle unit is natural in its second variable, with comparisons of identities taken
out. -/
theorem middleUnit_natural_last (a : M) (k : c ⟶ c') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (interchange (rightUnitor a).hom k).symm
        (BicatSquare.paste (associatorNatThird a unit k)
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (leftUnitorNat k))))
      (BicatSquare.id (tensorHom (𝟙 a) k)) (middleUnit a c) (middleUnit a c') := by
  let C := tensorIso (tensorId a (unit : M)) (Iso.refl k)
  have h := isModification.middleUnit_natural (𝟙 a) k
  have e₂ : BicatSquare.changeSides C (Iso.refl _) (associatorNat (𝟙 a) (𝟙 unit) k) =
      (associatorNatThird a unit k :
        BicatSquare (associator a unit c).hom (associator a unit c').hom _ _) :=
    (associatorNatThird_eq a unit k).symm
  have e₃ : BicatSquare.changeSides (Iso.refl _) C
      (BicatSquare.tensor (rightUnitorNat (𝟙 a)) (BicatSquare.id k)) =
      (interchange (rightUnitor a).hom k).symm := by
    rw [← BicatSquare.tensor_idSides_id, isTransformation.rightUnitorNat_id',
      ← BicatSquare.changeSides_refl (BicatSquare.id k), ← tensorIso_refl (𝟙 a) k,
      ← BicatSquare.tensor_changeSides]
    simp only [BicatSquare.changeSides_changeSides, Iso.symm_self_id,
      BicatSquare.changeSides_refl, Iso.refl_trans]
  have e₄ := BicatSquare.paste_changeSides C (Iso.refl _) (Iso.refl _)
    (associatorNat (𝟙 a) (𝟙 unit) k) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (leftUnitorNat k))
  rw [e₂, BicatSquare.changeSides_refl] at e₄
  rw [← BicatSquare.changeSides_refl (BicatSquare.paste
      (BicatSquare.tensor (rightUnitorNat (𝟙 a)) (BicatSquare.id k)) _),
    ← BicatSquare.paste_changeSides (Iso.refl _) C (Iso.refl _), e₃, ← e₄] at h
  exact h

/-- Naturality of the middle unit in its second variable as an equation of pastings. -/
theorem middleUnit_natural_last' (a : M) (k : c ⟶ c') :
    𝟙 (tensorHom (rightUnitor a).hom (𝟙 c) ≫ (associator a unit c).hom ≫
          tensorHom (𝟙 a) (leftUnitor c).hom ≫ tensorHom (𝟙 a) k) ⊗≫
      tensorHom (rightUnitor a).hom (𝟙 c) ◁ (associator a unit c).hom ◁
        ((compTensorLeft a (leftUnitor c).hom k).hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) (leftUnitorNat k).inv ≫
          (compTensorLeft a (tensorHom (𝟙 unit) k) (leftUnitor c').hom).inv) ⊗≫
      tensorHom (rightUnitor a).hom (𝟙 c) ◁ (associatorNatThird a unit k).inv ▷
        tensorHom (𝟙 a) (leftUnitor c').hom ⊗≫
      (interchange (rightUnitor a).hom k).hom ▷
        ((associator a unit c').hom ≫ tensorHom (𝟙 a) (leftUnitor c').hom) ⊗≫
      tensorHom (𝟙 a) k ◁ (middleUnit a c').hom ⊗≫ 𝟙 (tensorHom (𝟙 a) k) =
    𝟙 _ ⊗≫ (middleUnit a c).hom ▷ tensorHom (𝟙 a) k ⊗≫ 𝟙 _ := by
  have hX : (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (leftUnitorNat k)).inv =
      (compTensorLeft a (leftUnitor c).hom k).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (leftUnitorNat k).inv ≫
        (compTensorLeft a (tensorHom (𝟙 unit) k) (leftUnitor c').hom).inv := by
    simp
    erw [← reassoc_of% (tensorHom₂_comp (B := M)), ← reassoc_of% (tensorHom₂_comp (B := M))]
    simp
  have h := middleUnit_natural_last a k
  simp only [BicatSquare.IsCompatible] at h
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [← hX]
  generalize associatorNatThird a unit k = N₁ at h ⊢
  generalize interchange (rightUnitor a).hom k = I at h ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (leftUnitorNat k) = X at h ⊢
  calc _ = 𝟙 _ ⊗≫ ((BicatSquare.paste I.symm (BicatSquare.paste N₁ X)).inv ≫
        tensorHom (𝟙 a) k ◁ (middleUnit a c').hom) ⊗≫ 𝟙 _ := by
        dsimp [whiskerLeftIso, whiskerRightIso]
        bicategory
    _ = _ := by
        rw [h]
        dsimp [whiskerLeftIso, whiskerRightIso]
        bicategory

/-- A right unit, a rebracketing and a left unit of readings make the middle unit. -/
theorem middleUnit_readings {L M₁ N : M} (a b : M) (Kb : tensorObj b L ⟶ M₁)
    (Ka : tensorObj a M₁ ⟶ N) :
    𝟙 ((tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ≫
          tensorHom (associator a unit b).hom (𝟙 L) ≫
          tensorHom (tensorHom (𝟙 a) (leftUnitor b).hom) (𝟙 L)) ≫
        (associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) ⊗≫
      tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ◁
        tensorHom (associator a unit b).hom (𝟙 L) ◁
        (associatorNatSecond a (leftUnitor b).hom L).hom ▷ (tensorHom (𝟙 a) Kb ≫ Ka) ⊗≫
      tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ◁
        tensorHom (associator a unit b).hom (𝟙 L) ◁ (associator a (tensorObj unit b) L).hom ◁
          ((compTensorLeft a (tensorHom (leftUnitor b).hom (𝟙 L)) Kb).hom ≫
            tensorHom₂ (𝟙 (𝟙 a)) (leftUnitIso Kb).hom) ▷ Ka ⊗≫
      tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ◁
        (rebracketIso Kb (leftUnitor M₁).hom Ka).hom ⊗≫
      (associatorNatFirst (rightUnitor a).hom b L).hom ▷
        (tensorHom (𝟙 (tensorObj a unit)) Kb ≫ (associator a unit M₁).hom ≫
          tensorHom (𝟙 a) (leftUnitor M₁).hom ≫ Ka) ⊗≫
      (associator a b L).hom ◁ (interchange (rightUnitor a).hom Kb).hom ▷
        ((associator a unit M₁).hom ≫ tensorHom (𝟙 a) (leftUnitor M₁).hom ≫ Ka) ⊗≫
      (associator a b L).hom ◁ tensorHom (𝟙 a) Kb ◁ (rightUnitIso Ka).hom ⊗≫
      𝟙 ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) =
    𝟙 _ ⊗≫ ((comp₃TensorRight (tensorHom (rightUnitor a).hom (𝟙 b)) (associator a unit b).hom
          (tensorHom (𝟙 a) (leftUnitor b).hom) L).hom ≫
        tensorHom₂ (middleUnit a b).hom (𝟙 (𝟙 L)) ≫ (tensorId (tensorObj a b) L).hom) ▷
        ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) ⊗≫ 𝟙 _ := by
  let E := compTensorLeft a (associator unit b L).hom (leftUnitor (tensorObj b L)).hom ≪≫
    tensorIso (Iso.refl (𝟙 a)) (leftUnit b L).symm
  have sm := SymmetricMonoidalBicategory.sm2i a b L
  simp only [SM2i] at sm
  have five : 𝟙 ((tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ≫
          tensorHom (associator a unit b).hom (𝟙 L) ≫
          tensorHom (tensorHom (𝟙 a) (leftUnitor b).hom) (𝟙 L)) ≫ (associator a b L).hom) ⊗≫
      tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ◁
        tensorHom (associator a unit b).hom (𝟙 L) ◁
          (associatorNatSecond a (leftUnitor b).hom L).hom ⊗≫
      tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ◁
        tensorHom (associator a unit b).hom (𝟙 L) ◁ (associator a (tensorObj unit b) L).hom ◁
          E.inv ⊗≫
      tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L) ◁ (pentagonator a unit b L).hom ▷
        tensorHom (𝟙 a) (leftUnitor (tensorObj b L)).hom ⊗≫
      (associatorNatFirst (rightUnitor a).hom b L).hom ▷
        ((associator a unit (tensorObj b L)).hom ≫
          tensorHom (𝟙 a) (leftUnitor (tensorObj b L)).hom) ⊗≫
      (associator a b L).hom ◁ (middleUnit a (tensorObj b L)).hom ⊗≫ 𝟙 (associator a b L).hom =
    𝟙 _ ⊗≫ ((comp₃TensorRight (tensorHom (rightUnitor a).hom (𝟙 b)) (associator a unit b).hom
          (tensorHom (𝟙 a) (leftUnitor b).hom) L).hom ≫
        tensorHom₂ (middleUnit a b).hom (𝟙 (𝟙 L)) ≫ (tensorId (tensorObj a b) L).hom) ▷
        (associator a b L).hom ⊗≫ 𝟙 _ := by
    have hE : (compTensorLeft a (associator unit b L).hom (leftUnitor (tensorObj b L)).hom).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (leftUnit b L).inv = E.hom := rfl
    rw [hE] at sm
    clear_value E
    generalize associatorNatSecond a (leftUnitor b).hom L = N at sm ⊢
    generalize associatorNatFirst (rightUnitor a).hom b L = F at sm ⊢
    generalize (comp₃TensorRight (tensorHom (rightUnitor a).hom (𝟙 b)) (associator a unit b).hom
          (tensorHom (𝟙 a) (leftUnitor b).hom) L).hom ≫
        tensorHom₂ (middleUnit a b).hom (𝟙 (𝟙 L)) ≫ (tensorId (tensorObj a b) L).hom = T at sm ⊢
    let u₁ := tensorHom (tensorHom (rightUnitor a).hom (𝟙 b)) (𝟙 L)
    let u₂ := tensorHom (associator a unit b).hom (𝟙 L)
    calc
      _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N.hom ⊗≫ u₁ ◁ u₂ ◁ (associator a (tensorObj unit b) L).hom ◁ E.inv ⊗≫
          (𝟙 (u₁ ≫ u₂ ≫ (associator a (tensorObj unit b) L).hom ≫
              tensorHom (𝟙 a) (associator unit b L).hom ≫
              tensorHom (𝟙 a) (leftUnitor (tensorObj b L)).hom) ⊗≫
            u₁ ◁ (pentagonator a unit b L).hom ▷
              tensorHom (𝟙 a) (leftUnitor (tensorObj b L)).hom ⊗≫
            F.hom ▷ ((associator a unit (tensorObj b L)).hom ≫
              tensorHom (𝟙 a) (leftUnitor (tensorObj b L)).hom) ⊗≫
            (associator a b L).hom ◁ (middleUnit a (tensorObj b L)).hom ⊗≫
            𝟙 (associator a b L).hom) ⊗≫ 𝟙 _ := by
        simp only [u₁, u₂]; bicategory
      _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ N.hom ⊗≫
          u₁ ◁ u₂ ◁ (associator a (tensorObj unit b) L).hom ◁ (E.inv ≫ E.hom) ⊗≫
          u₁ ◁ u₂ ◁ N.inv ⊗≫ T ▷ (associator a b L).hom ⊗≫ 𝟙 _ := by
        rw [sm]; simp only [u₁, u₂]; bicategory
      _ = 𝟙 _ ⊗≫ u₁ ◁ u₂ ◁ (N.hom ≫ N.inv) ⊗≫ T ▷ (associator a b L).hom ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; simp only [u₁, u₂]; bicategory
  have hX : (compTensorLeft a (tensorHom (leftUnitor b).hom (𝟙 L)) Kb).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) (leftUnitIso Kb).hom =
      𝟙 (tensorHom (𝟙 a) (tensorHom (leftUnitor b).hom (𝟙 L)) ≫ tensorHom (𝟙 a) Kb) ⊗≫
        E.inv ▷ tensorHom (𝟙 a) Kb ⊗≫ tensorHom (𝟙 a) (associator unit b L).hom ◁
          ((compTensorLeft a (leftUnitor (tensorObj b L)).hom Kb).hom ≫
            tensorHom₂ (𝟙 (𝟙 a)) (leftUnitorNat Kb).inv ≫
            (compTensorLeft a (tensorHom (𝟙 unit) Kb) (leftUnitor M₁).hom).inv) ⊗≫
        (comp₃TensorLeft a (associator unit b L).hom (tensorHom (𝟙 unit) Kb)
          (leftUnitor M₁).hom).hom := by
    have h₁ := map_comp_cell (SymmetricMonoidalHomomorphism.leftTensoring a)
      (leftUnit b L).hom (Q := Kb) (leftUnitorNat Kb).inv
    have hF : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
        (SymmetricMonoidalHomomorphism.leftTensoring a).mapComp f g =
          (compTensorLeft a f g).symm := fun f g => by
      rw [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
      rfl
    simp only [← comp₃TensorLeft_eq_map₃Iso] at h₁
    simp only [hF, Iso.symm_hom, Iso.symm_inv] at h₁
    have h₂ : (leftUnitIso Kb).hom = (leftUnit b L).hom ▷ Kb ≫ (α_ _ _ _).hom ≫
        (associator unit b L).hom ◁ (leftUnitorNat Kb).inv := by
      simp [leftUnitIso]
    rw [h₂]
    exact h₁
  have hR : (rightUnitIso Ka).hom =
      𝟙 _ ⊗≫ (middleUnit a M₁).hom ▷ Ka ⊗≫ 𝟙 Ka := by
    simp only [rightUnitIso]
    generalize middleUnit a M₁ = μ
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory
  rw [hR, rebracketIso_hom]
  exact middleUnit_pasting (D := (comp₃TensorLeft a _ _ _).symm) (K := Ka) (hX := hX)
    (five := five) (nat := middleUnit_natural_last' a Kb)

/-- The middle unit of readings as squares. -/
theorem isNatural_middleUnit_readings {L M₁ N : M} (a b : M) (Kb : tensorObj b L ⟶ M₁)
    (Ka : tensorObj a M₁ ⟶ N) :
    BicatSquare.IsNatural
      (BicatSquare.changeSides (compTensorRight _ _ L) (λ_ (𝟙 N))
        (BicatSquare.comp
          (BicatSquare.paste (associatorNat (rightUnitor a).hom (𝟙 b) (𝟙 L))
            (BicatSquare.paste
              (BicatSquare.tensor (BicatSquare.id (rightUnitor a).hom)
                (BicatSquare.changeSides (tensorId b L).symm (Iso.refl _)
                  (BicatSquare.idSides Kb)))
              (rightUnitIso Ka ≪≫ (ρ_ _).symm)))
          (BicatSquare.changeSides (compTensorRight _ _ L) (λ_ (𝟙 N))
            (BicatSquare.comp
              (rebracketIso Kb (leftUnitor M₁).hom Ka ≪≫ (ρ_ _).symm)
              (BicatSquare.paste (associatorNat (𝟙 a) (leftUnitor b).hom (𝟙 L))
                (BicatSquare.paste
                  (BicatSquare.tensor (u := 𝟙 a) (v := 𝟙 a) (f := 𝟙 a) (g := 𝟙 a)
                    (BicatSquare.id (𝟙 a)) (f' := tensorHom (leftUnitor b).hom (𝟙 L))
                    (g' := 𝟙 M₁) (leftUnitIso Kb ≪≫ (ρ_ _).symm))
                  (BicatSquare.changeSides (tensorId a M₁).symm (Iso.refl _)
                    (BicatSquare.idSides Ka))))))))
      (BicatSquare.changeSides (tensorId (tensorObj a b) L).symm (Iso.refl _)
        (BicatSquare.idSides ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka)))
      (tensorHom₂ (middleUnit a b).hom (𝟙 (𝟙 L))) (𝟙 (𝟙 N)) :=
  BicatSquare.isNatural_of_unit_pieces (pentagon_first_square _ Kb _)
    (pentagon_third_square _ Ka _) (middleUnit_readings a b Kb Ka)

end SymmetricMonoidalBicategoryData

end Canon
