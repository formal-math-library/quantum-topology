import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LastVariable
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LeftUnitPentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.PentagonSquares

/-!
# The left unit of readings

The left unit of a first factor makes, with a rebracketing and the left unit of both factors, the
left unit 2-cell between their readings, by the equation (SM2.iii) and naturality of the left unit
in its second variable.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe w v u

/-- A square with identity sides and two others over a composite compose to squares natural along
a 2-cell when their pieces agree along it. -/
theorem BicatSquare.isNatural_of_triangle_pieces {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ p₁ n k₀ k₁ k m₁ : B} {u₁ : o₀ ⟶ o₁} {v₁ : o₀ ⟶ p₁} {v₂ : p₁ ⟶ o₁} {V : o₀ ⟶ o₁}
    {A₀ : o₀ ⟶ k₀} {B₁ : o₁ ⟶ k₁} {K₀ : k₀ ⟶ k} {K₁ : k₁ ⟶ m₁} {X₁ : m₁ ⟶ n} {Y₀ : k ⟶ n}
    {f₁ : k₀ ⟶ k₁} {g₁ : k ⟶ m₁} {r₄ : p₁ ⟶ n} {C₃ : v₁ ≫ v₂ ≅ V} {T : u₁ ⟶ V}
    {F₁ : u₁ ≫ B₁ ⟶ A₀ ≫ f₁} {I : f₁ ≫ K₁ ⟶ K₀ ≫ g₁} {R₁ : g₁ ≫ X₁ ⟶ Y₀}
    {R₄ : v₁ ≫ r₄ ≅ A₀ ≫ K₀ ≫ Y₀} {R₅ : v₂ ≫ B₁ ≫ K₁ ≫ X₁ ≅ r₄}
    {S₁ : BicatSquare (A₀ ≫ K₀ ≫ Y₀) (B₁ ≫ K₁ ≫ X₁) u₁ (𝟙 n)}
    (h₁ : S₁.hom ≫ (ρ_ _).hom = 𝟙 _ ⊗≫ F₁ ▷ (K₁ ≫ X₁) ⊗≫ A₀ ◁ I ▷ X₁ ⊗≫ A₀ ◁ K₀ ◁ R₁ ⊗≫ 𝟙 _)
    (h : 𝟙 (u₁ ≫ B₁ ≫ K₁ ≫ X₁) ⊗≫ F₁ ▷ (K₁ ≫ X₁) ⊗≫ A₀ ◁ I ▷ X₁ ⊗≫ A₀ ◁ K₀ ◁ R₁ ⊗≫
        𝟙 (A₀ ≫ K₀ ≫ Y₀) =
      𝟙 _ ⊗≫ (T ≫ C₃.inv) ▷ (B₁ ≫ K₁ ≫ X₁) ⊗≫ v₁ ◁ R₅.hom ⊗≫ R₄.hom ⊗≫ 𝟙 _) :
    BicatSquare.IsNatural S₁
      (BicatSquare.changeSides C₃ (λ_ (𝟙 n))
        (BicatSquare.comp (R₄ ≪≫ (ρ_ _).symm) (R₅ ≪≫ (ρ_ _).symm))) T (𝟙 (𝟙 n)) := by
  dsimp [BicatSquare.IsNatural, whiskerLeftIso, whiskerRightIso] at h ⊢
  refine Eq.symm ?_
  calc
    _ = 𝟙 _ ⊗≫ (S₁.hom ≫ (ρ_ _).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (u₁ ≫ B₁ ≫ K₁ ≫ X₁) ⊗≫ (T ≫ C₃.inv) ▷ (B₁ ≫ K₁ ≫ X₁) ⊗≫ v₁ ◁ R₅.hom ⊗≫
        R₄.hom ⊗≫ 𝟙 (A₀ ≫ K₀ ≫ Y₀)) ⊗≫ 𝟙 _ := by
      rw [h₁, ← h]
    _ = _ := by bicategory

/-- The cells of a left unit of readings paste, by the equation of the left unit and its
naturality. -/
theorem leftUnit_pasting {B : Type u} [Bicategory.{w, v} B]
    {o₀ o₁ o₂ q a₁ c₁ c₂ r n z d₁ d₂ : B} {u : o₀ ⟶ o₁} {v₁ : o₀ ⟶ o₂} {v₂ : o₂ ⟶ o₁}
    {α : o₁ ⟶ q} {Q : q ⟶ r} {K : r ⟶ n} {A₁ : o₂ ⟶ a₁} {e : a₁ ⟶ o₁} {A : a₁ ⟶ c₁}
    {x : c₁ ⟶ q} {g₂ : c₁ ⟶ c₂} {x' : c₂ ⟶ r} {g₃ : c₂ ⟶ z} {y : z ⟶ n} {B₁ : o₀ ⟶ d₁}
    {A₂ : d₁ ⟶ c₁} {B₂ : d₁ ⟶ d₂} {A₃ : d₂ ⟶ c₂} {w : d₁ ⟶ q} {w₂ : d₂ ⟶ r}
    (T : u ⟶ v₁ ≫ v₂) (L₅ : v₂ ⟶ A₁ ≫ e) (n₁ : e ≫ α ⟶ A ≫ x) (n₂ : x ≫ Q ⟶ g₂ ≫ x')
    (n₃ : x' ≫ K ⟶ g₃ ≫ y) (P : v₁ ≫ A₁ ≫ A ⟶ B₁ ≫ A₂) (AT : A₂ ≫ g₂ ⟶ B₂ ≫ A₃)
    (F : u ≫ α ⟶ B₁ ≫ w) (I : w ≫ Q ⟶ B₂ ≫ w₂) (M₁ : w ⟶ A₂ ≫ x) (M₂ : w₂ ⟶ A₃ ≫ x')
    (sm : 𝟙 (u ≫ α) ⊗≫ F ⊗≫ B₁ ◁ M₁ ⊗≫ 𝟙 (B₁ ≫ A₂ ≫ x) =
      𝟙 _ ⊗≫ T ▷ α ⊗≫ v₁ ◁ L₅ ▷ α ⊗≫ v₁ ◁ A₁ ◁ n₁ ⊗≫ P ▷ x ⊗≫ 𝟙 _)
    (nat : 𝟙 (w ≫ Q) ⊗≫ I ⊗≫ B₂ ◁ M₂ ⊗≫ 𝟙 (B₂ ≫ A₃ ≫ x') =
      𝟙 _ ⊗≫ M₁ ▷ Q ⊗≫ A₂ ◁ n₂ ⊗≫ AT ▷ x' ⊗≫ 𝟙 _)
    {Z : a₁ ⟶ z} (X : e ≫ α ≫ Q ≫ K ⟶ Z ≫ y) (D : Z ⟶ A ≫ g₂ ≫ g₃)
    (hX : X ≫ D ▷ y = 𝟙 _ ⊗≫ n₁ ▷ (Q ≫ K) ⊗≫ A ◁ n₂ ▷ K ⊗≫ A ◁ g₂ ◁ n₃ ⊗≫ 𝟙 _) :
    𝟙 (u ≫ α ≫ Q ≫ K) ⊗≫ F ▷ (Q ≫ K) ⊗≫ B₁ ◁ I ▷ K ⊗≫
        B₁ ◁ B₂ ◁ (M₂ ▷ K ⊗≫ A₃ ◁ n₃) ⊗≫ 𝟙 (B₁ ≫ B₂ ≫ A₃ ≫ g₃ ≫ y) =
      𝟙 _ ⊗≫ T ▷ (α ≫ Q ≫ K) ⊗≫
        v₁ ◁ (L₅ ▷ (α ≫ Q ≫ K) ≫ (α_ A₁ e (α ≫ Q ≫ K)).hom ≫ A₁ ◁ X) ⊗≫
        (𝟙 (v₁ ≫ A₁ ≫ Z ≫ y) ⊗≫ v₁ ◁ A₁ ◁ D ▷ y ⊗≫ P ▷ (g₂ ≫ g₃ ≫ y) ⊗≫
          B₁ ◁ AT ▷ (g₃ ≫ y) ⊗≫ 𝟙 (B₁ ≫ B₂ ≫ A₃ ≫ g₃ ≫ y)) ⊗≫ 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ F ▷ (Q ≫ K) ⊗≫
        B₁ ◁ (𝟙 (w ≫ Q) ⊗≫ I ⊗≫ B₂ ◁ M₂ ⊗≫ 𝟙 (B₂ ≫ A₃ ≫ x')) ▷ K ⊗≫
        B₁ ◁ B₂ ◁ A₃ ◁ n₃ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (u ≫ α) ⊗≫ F ⊗≫ B₁ ◁ M₁ ⊗≫ 𝟙 (B₁ ≫ A₂ ≫ x)) ▷ (Q ≫ K) ⊗≫
        B₁ ◁ A₂ ◁ n₂ ▷ K ⊗≫ (B₁ ◁ AT ▷ (x' ≫ K) ⊗≫ (B₁ ≫ B₂ ≫ A₃) ◁ n₃) ⊗≫ 𝟙 _ := by
      rw [nat]; bicategory
    _ = 𝟙 _ ⊗≫ T ▷ (α ≫ Q ≫ K) ⊗≫ v₁ ◁ L₅ ▷ (α ≫ Q ≫ K) ⊗≫ v₁ ◁ A₁ ◁ n₁ ▷ (Q ≫ K) ⊗≫
        (P ▷ (x ≫ Q) ≫ (B₁ ≫ A₂) ◁ n₂) ▷ K ⊗≫
        B₁ ◁ ((A₂ ≫ g₂) ◁ n₃ ≫ AT ▷ (g₃ ≫ y)) ⊗≫ 𝟙 _ := by
      rw [sm, whisker_exchange AT n₃]; bicategory
    _ = 𝟙 _ ⊗≫ T ▷ (α ≫ Q ≫ K) ⊗≫ v₁ ◁ L₅ ▷ (α ≫ Q ≫ K) ⊗≫ v₁ ◁ A₁ ◁ n₁ ▷ (Q ≫ K) ⊗≫
        v₁ ◁ A₁ ◁ A ◁ n₂ ▷ K ⊗≫ (P ▷ (g₂ ≫ x' ≫ K) ≫ (B₁ ≫ A₂) ◁ g₂ ◁ n₃) ⊗≫
        B₁ ◁ AT ▷ (g₃ ≫ y) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange P n₂]; bicategory
    _ = 𝟙 _ ⊗≫ T ▷ (α ≫ Q ≫ K) ⊗≫ v₁ ◁ L₅ ▷ (α ≫ Q ≫ K) ⊗≫
        v₁ ◁ A₁ ◁ (𝟙 (e ≫ α ≫ Q ≫ K) ⊗≫ n₁ ▷ (Q ≫ K) ⊗≫ A ◁ n₂ ▷ K ⊗≫ A ◁ g₂ ◁ n₃ ⊗≫
          𝟙 ((A ≫ g₂ ≫ g₃) ≫ y)) ⊗≫
        P ▷ (g₂ ≫ g₃ ≫ y) ⊗≫ B₁ ◁ AT ▷ (g₃ ≫ y) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← hX]; bicategory

namespace SymmetricMonoidalBicategoryData

open SymmetricMonoidalBicategory HomFunctor

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b c c' c'' c₃ : M}

/-- The left unit is natural in its second variable, with comparisons of identities taken out. -/
theorem leftUnit_natural_last (a : M) (k : c ⟶ c') :
    𝟙 (tensorHom (leftUnitor a).hom (𝟙 c) ≫ tensorHom (𝟙 a) k) ⊗≫
        (interchange (leftUnitor a).hom k).hom ⊗≫
        tensorHom (𝟙 (tensorObj unit a)) k ◁ (leftUnit a c').hom ⊗≫
        𝟙 (tensorHom (𝟙 (tensorObj unit a)) k ≫ (associator unit a c').hom ≫
          (leftUnitor (tensorObj a c')).hom) =
      𝟙 _ ⊗≫ (leftUnit a c).hom ▷ tensorHom (𝟙 a) k ⊗≫
        (associator unit a c).hom ◁ (leftUnitorNat (tensorHom (𝟙 a) k)).inv ⊗≫
        (associatorNatThird unit a k).inv ▷ (leftUnitor (tensorObj a c')).hom ⊗≫ 𝟙 _ := by
  let C := tensorIso (tensorId (unit : M) a) (Iso.refl k)
  have h := isModification.leftUnit_natural (𝟙 a) k
  have e₂ : BicatSquare.changeSides C (Iso.refl _) (associatorNat (𝟙 unit) (𝟙 a) k) =
      (associatorNatThird unit a k :
        BicatSquare (associator unit a c).hom (associator unit a c').hom _ _) :=
    (associatorNatThird_eq unit a k).symm
  have e₃ : BicatSquare.changeSides C (Iso.refl _)
      (BicatSquare.tensor (leftUnitorNat (𝟙 a)) (BicatSquare.id k)) =
      (interchange (leftUnitor a).hom k).symm := by
    rw [← BicatSquare.tensor_idSides_id, isTransformation.leftUnitorNat_id',
      ← BicatSquare.changeSides_refl (BicatSquare.id k), ← tensorIso_refl (𝟙 a) k,
      ← BicatSquare.tensor_changeSides]
    simp only [BicatSquare.changeSides_changeSides, Iso.symm_self_id,
      BicatSquare.changeSides_refl, Iso.refl_trans]
  have e₄ := BicatSquare.paste_changeSides C (Iso.refl _) (Iso.refl _)
    (associatorNat (𝟙 unit) (𝟙 a) k) (leftUnitorNat (tensorHom (𝟙 a) k))
  rw [e₂, BicatSquare.changeSides_refl] at e₄
  have h' := h.changeSides C (Iso.refl _)
  rw [e₃, ← e₄] at h'
  simp only [BicatSquare.IsCompatible] at h'
  generalize interchange (leftUnitor a).hom k = I at h' ⊢
  generalize associatorNatThird unit a k = N at h' ⊢
  generalize leftUnitorNat (tensorHom (𝟙 a) k) = X at h' ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h' ⊢
  refine Eq.symm ?_
  calc
    _ = 𝟙 _ ⊗≫ (I.hom ≫ I.inv ≫ (leftUnit a c).hom ▷ tensorHom (𝟙 a) k) ⊗≫
        (associator unit a c).hom ◁ X.inv ⊗≫
        N.inv ▷ (leftUnitor (tensorObj a c')).hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id_assoc]
    _ = 𝟙 _ ⊗≫ I.hom ⊗≫ tensorHom (𝟙 (tensorObj unit a)) k ◁ (leftUnit a c').hom ⊗≫
        N.hom ▷ (leftUnitor (tensorObj a c')).hom ⊗≫
        (associator unit a c).hom ◁ (X.hom ≫ X.inv) ⊗≫
        N.inv ▷ (leftUnitor (tensorObj a c')).hom ⊗≫ 𝟙 _ := by
      rw [← h']; bicategory
    _ = 𝟙 _ ⊗≫ I.hom ⊗≫ tensorHom (𝟙 (tensorObj unit a)) k ◁ (leftUnit a c').hom ⊗≫
        (N.hom ≫ N.inv) ▷ (leftUnitor (tensorObj a c')).hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The inverse left unitor square respects composites. -/
theorem leftUnitorNat_inv_comp (g : c ⟶ c') (h : c' ⟶ c'') :
    (leftUnitorNat (g ≫ h)).inv ≫ (compTensorLeft unit g h).inv ▷ (leftUnitor c'').hom =
      𝟙 _ ⊗≫ (leftUnitorNat g).inv ▷ h ⊗≫ tensorHom (𝟙 unit) g ◁ (leftUnitorNat h).inv ⊗≫ 𝟙 _ := by
  rw [isTransformation.leftUnitorNat_comp']
  generalize compTensorLeft unit g h = C
  generalize leftUnitorNat g = X
  generalize leftUnitorNat h = Y
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp only [Bicategory.whiskerLeft_id, Category.id_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ X.inv ▷ h ⊗≫ tensorHom (𝟙 unit) g ◁ Y.inv ⊗≫
        (C.hom ≫ C.inv) ▷ (leftUnitor c'').hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The inverse left unitor square respects composites of three. -/
theorem leftUnitorNat_inv_comp₃ (f : c ⟶ c') (g : c' ⟶ c'') (h : c'' ⟶ c₃) :
    (leftUnitorNat (f ≫ g ≫ h)).inv ≫ (comp₃TensorLeft unit f g h).inv ▷ (leftUnitor c₃).hom =
      𝟙 _ ⊗≫ (leftUnitorNat f).inv ▷ (g ≫ h) ⊗≫
        tensorHom (𝟙 unit) f ◁ (leftUnitorNat g).inv ▷ h ⊗≫
        tensorHom (𝟙 unit) f ◁ tensorHom (𝟙 unit) g ◁ (leftUnitorNat h).inv ⊗≫ 𝟙 _ := by
  have e₁ := leftUnitorNat_inv_comp f (g ≫ h)
  have e₂ := leftUnitorNat_inv_comp g h
  rw [show (comp₃TensorLeft unit f g h).inv = (compTensorLeft unit f (g ≫ h)).inv ≫
      tensorHom (𝟙 unit) f ◁ (compTensorLeft unit g h).inv from rfl, comp_whiskerRight]
  generalize compTensorLeft unit g h = C₂ at *
  generalize compTensorLeft unit f (g ≫ h) = C₁ at *
  calc
    _ = 𝟙 _ ⊗≫ ((leftUnitorNat (f ≫ g ≫ h)).inv ≫
        C₁.inv ▷ (leftUnitor c₃).hom) ⊗≫
        tensorHom (𝟙 unit) f ◁ C₂.inv ▷ (leftUnitor c₃).hom ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (leftUnitorNat f).inv ▷ (g ≫ h) ⊗≫ tensorHom (𝟙 unit) f ◁
        ((leftUnitorNat (g ≫ h)).inv ≫ C₂.inv ▷ (leftUnitor c₃).hom) ⊗≫ 𝟙 _ := by
      rw [e₁]; bicategory
    _ = _ := by rw [e₂]; bicategory

/-- A left unit over two factors makes the left unit 2-cell with that of the first factor. -/
theorem leftUnit_readings {L M₁ N : M} (a b : M) (Kb : tensorObj b L ⟶ M₁)
    (Ka : tensorObj a M₁ ⟶ N) :
    𝟙 (tensorHom (tensorHom (leftUnitor a).hom (𝟙 b)) (𝟙 L) ≫ (associator a b L).hom ≫
          tensorHom (𝟙 a) Kb ≫ Ka) ⊗≫
      (associatorNatFirst (leftUnitor a).hom b L).hom ▷ (tensorHom (𝟙 a) Kb ≫ Ka) ⊗≫
      (associator (tensorObj unit a) b L).hom ◁ (interchange (leftUnitor a).hom Kb).hom ▷ Ka ⊗≫
      (associator (tensorObj unit a) b L).hom ◁ tensorHom (𝟙 (tensorObj unit a)) Kb ◁
        (leftUnitIso Ka).hom ⊗≫
      𝟙 ((associator (tensorObj unit a) b L).hom ≫ tensorHom (𝟙 (tensorObj unit a)) Kb ≫
        (associator unit a M₁).hom ≫ tensorHom (𝟙 unit) Ka ≫ (leftUnitor N).hom) =
    𝟙 _ ⊗≫ (tensorHom₂ (leftUnit a b).hom (𝟙 (𝟙 L)) ≫
        (compTensorRight (associator unit a b).hom (leftUnitor (tensorObj a b)).hom L).inv) ▷
        ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) ⊗≫
      tensorHom (associator unit a b).hom (𝟙 L) ◁
        (leftUnitIso ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka)).hom ⊗≫
      (rebracketIso Kb Ka (leftUnitor N).hom).hom ⊗≫ 𝟙 _ := by
  have sm := isOver_pentagonator_leftUnit a b L
  simp only [BicatOver.IsOver, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom] at sm
  have e₃ := leftUnitorNat_inv_comp₃ (associator a b L).hom (tensorHom (𝟙 a) Kb) Ka
  have hA : (leftUnitIso Ka).hom = 𝟙 _ ⊗≫ ((leftUnit a M₁).hom ▷ Ka ⊗≫
      (associator unit a M₁).hom ◁ (leftUnitorNat Ka).inv) ⊗≫ 𝟙 _ := by
    simp [leftUnitIso, bicategoricalComp]
  rw [hA, rebracketIso_hom, show (leftUnitIso ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫
      Ka)).hom = (leftUnit (tensorObj a b) L).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        (associator unit (tensorObj a b) L).hom ◁ (leftUnitorNat _).inv from rfl]
  refine Eq.trans ?_ (leftUnit_pasting
    (T := tensorHom₂ (leftUnit a b).hom (𝟙 (𝟙 L)) ≫
      (compTensorRight (associator unit a b).hom (leftUnitor (tensorObj a b)).hom L).inv)
    (L₅ := (leftUnit (tensorObj a b) L).hom)
    (n₁ := (leftUnitorNat (associator a b L).hom).inv)
    (n₂ := (leftUnitorNat (tensorHom (𝟙 a) Kb)).inv)
    (n₃ := (leftUnitorNat Ka).inv) (P := (pentagonator unit a b L).hom)
    (AT := (associatorNatThird unit a Kb).inv)
    (F := (associatorNatFirst (leftUnitor a).hom b L).hom)
    (I := (interchange (leftUnitor a).hom Kb).hom)
    (M₁ := (leftUnit a (tensorObj b L)).hom) (M₂ := (leftUnit a M₁).hom) ?_
    (leftUnit_natural_last a Kb) (hX := e₃.trans ?_))
  · generalize associatorNatFirst (leftUnitor a).hom b L = F
    generalize interchange (leftUnitor a).hom Kb = I
    generalize leftUnit a M₁ = U
    generalize leftUnitorNat Ka = X
    bicategory
  · generalize hT : tensorHom₂ (leftUnit a b).hom (𝟙 (𝟙 L)) ≫
      (compTensorRight (associator unit a b).hom (leftUnitor (tensorObj a b)).hom L).inv = T
    have hT' : T ≫ ((tensor.mapComp ((associator unit a b).hom ×ₘ 𝟙 L)
          ((leftUnitor (tensorObj a b)).hom ×ₘ 𝟙 L)).inv ≫
              (tensorIso (leftUnitOver a b) (λ_ (𝟙 L))).hom) = 𝟙 _ := by
      rw [← hT]
      simp
      erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
      simp
      exact tensor.map₂_id _
    clear hT e₃ hA
    generalize associatorNatFirst (leftUnitor a).hom b L = F at sm ⊢
    generalize leftUnit a (tensorObj b L) = U at sm ⊢
    generalize leftUnit (tensorObj a b) L = V at sm ⊢
    generalize leftUnitorNat (associator a b L).hom = X at sm ⊢
    generalize pentagonator unit a b L = P at sm ⊢
    generalize (tensor.mapComp ((associator unit a b).hom ×ₘ 𝟙 L)
      ((leftUnitor (tensorObj a b)).hom ×ₘ 𝟙 L)).inv ≫
        (tensorIso (leftUnitOver a b) (λ_ (𝟙 L))).hom = S at sm hT' ⊢
    refine Eq.symm ?_
    calc
      _ = 𝟙 _ ⊗≫ T ▷ (associator a b L).hom ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁ V.hom ▷ (associator a b L).hom ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁
            (associator unit (tensorObj a b) L).hom ◁ X.inv ⊗≫
          P.hom ▷ (leftUnitor (tensorObj a (tensorObj b L))).hom ⊗≫
          (associator (tensorObj unit a) b L).hom ◁ (U.inv ≫ U.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ T ▷ (associator a b L).hom ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁ V.hom ▷ (associator a b L).hom ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁
            (associator unit (tensorObj a b) L).hom ◁ X.inv ⊗≫
          (P.hom ▷ (leftUnitor (tensorObj a (tensorObj b L))).hom ≫ (α_ _ _ _).hom ≫
            (associator (tensorObj unit a) b L).hom ◁ U.inv ≫ F.inv) ⊗≫ F.hom ⊗≫
          (associator (tensorObj unit a) b L).hom ◁ U.hom ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ T ▷ (associator a b L).hom ⊗≫
              tensorHom (associator unit a b).hom (𝟙 L) ◁ V.hom ▷ (associator a b L).hom ⊗≫
              tensorHom (associator unit a b).hom (𝟙 L) ◁
                (associator unit (tensorObj a b) L).hom ◁ X.inv ⊗≫
              P.hom ▷ (leftUnitor (tensorObj a (tensorObj b L))).hom ⊗≫
              (associator (tensorObj unit a) b L).hom ◁ U.inv ⊗≫ (F.inv ≫ F.hom) ⊗≫
              (associator (tensorObj unit a) b L).hom ◁ U.hom ⊗≫ 𝟙 _ := by
            rw [Iso.inv_hom_id F]; bicategory
          _ = _ := by bicategory
      _ = 𝟙 _ ⊗≫ T ▷ (associator a b L).hom ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁ V.hom ▷ (associator a b L).hom ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁
            (associator unit (tensorObj a b) L).hom ◁ (X.inv ≫ X.hom) ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁ V.inv ▷ (associator a b L).hom ⊗≫
          S ▷ (associator a b L).hom ⊗≫ F.hom ⊗≫
          (associator (tensorObj unit a) b L).hom ◁ U.hom ⊗≫ 𝟙 _ := by
        rw [sm]; bicategory
      _ = 𝟙 _ ⊗≫ T ▷ (associator a b L).hom ⊗≫
          tensorHom (associator unit a b).hom (𝟙 L) ◁ (V.hom ≫ V.inv) ▷ (associator a b L).hom ⊗≫
          S ▷ (associator a b L).hom ⊗≫ F.hom ⊗≫
          (associator (tensorObj unit a) b L).hom ◁ U.hom ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (T ≫ S) ▷ (associator a b L).hom ⊗≫ F.hom ⊗≫
          (associator (tensorObj unit a) b L).hom ◁ U.hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [hT']; bicategory
  · generalize (leftUnitorNat (associator a b L).hom).inv = X₁
    generalize (leftUnitorNat (tensorHom (𝟙 a) Kb)).inv = X₂
    generalize (leftUnitorNat Ka).inv = X₃
    bicategory

/-- The left unit of readings as squares. -/
theorem isNatural_leftUnit_readings {L M₁ N : M} (a b : M) (Kb : tensorObj b L ⟶ M₁)
    (Ka : tensorObj a M₁ ⟶ N) :
    BicatSquare.IsNatural
      (BicatSquare.paste (associatorNat (leftUnitor a).hom (𝟙 b) (𝟙 L))
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (leftUnitor a).hom)
            (BicatSquare.changeSides (tensorId b L).symm (Iso.refl _) (BicatSquare.idSides Kb)))
          (leftUnitIso Ka ≪≫ (ρ_ _).symm)))
      (BicatSquare.changeSides (compTensorRight _ _ L) (λ_ (𝟙 N))
        (BicatSquare.comp (rebracketIso Kb Ka (leftUnitor N).hom ≪≫ (ρ_ _).symm)
          (leftUnitIso ((associator a b L).hom ≫ tensorHom (𝟙 a) Kb ≫ Ka) ≪≫ (ρ_ _).symm)))
      (tensorHom₂ (leftUnit a b).hom (𝟙 (𝟙 L))) (𝟙 (𝟙 N)) :=
  BicatSquare.isNatural_of_triangle_pieces (pentagon_first_square _ Kb _)
    (leftUnit_readings a b Kb Ka)

end SymmetricMonoidalBicategoryData

end Canon
