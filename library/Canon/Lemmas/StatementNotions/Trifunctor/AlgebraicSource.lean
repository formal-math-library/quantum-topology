/-
The axiom (HTA1) of a trifunctor, for a source in algebraic form.
-/
import Canon.Lemmas.Supplements.Bicategory.CompositeCells
import Canon.Lemmas.StatementNotions.Trifunctor.Pastings

/-!
# The axiom (HTA1) of a trifunctor, for a source in algebraic form

The source of a trifunctor is in Segal form, where a string of arrows has one composite. A monoidal
homomorphism has a source `S` in algebraic form, with an associator and a pentagonator of its own.
Four objects `X`, `Y`, `Z`, `W` of `S` are a string of arrows with the composites `X ⊗ Y`, `Y ⊗ Z`,
`Z ⊗ W`, `X ⊗ (Y ⊗ Z)`, `Y ⊗ (Z ⊗ W)` and `X ⊗ (Y ⊗ (Z ⊗ W))`. The associators of `S` compare the
other bracketings with these, and its pentagonator is a part of the cell of the face `0234`.

* `StatementNotions.AlgebraicSource.hta1_iff`: for every monoidal bicategory `S`, the axiom (HTA1) of
  a monoidal homomorphism is that of a trifunctor, at these strings.
-/

universe w₁ v₁ u₁ w v u u₀

open CategoryTheory Bicategory TensorComparison Supplements.CompositeCells
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.AlgebraicSource

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]

theorem map₂_whiskerLeft_comp (F : A ⥤ᵖ B) {a b c : A} {x : a ⟶ b} {y y' : b ⟶ c} {z : a ⟶ c}
    (θ : y ⟶ y') (η : x ≫ y' ⟶ z) :
    F.map x ◁ F.map₂ θ ≫ (F.mapComp x y').inv ≫ F.map₂ η =
      (F.mapComp x y).inv ≫ F.map₂ (x ◁ θ ≫ η) := by
  rw [F.map₂_comp, F.map₂_whisker_left]
  simp

section Tensor

variable (T : TensorAssociator B) {a b c d b' c' e : B} {x₁ : a ⟶ b} {x₂ : b ⟶ d} {x₃ : d ⟶ c}
  {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c} (ω : y₁ ≫ y₂ ≫ y₃ ≅ x₁ ≫ x₂ ≫ x₃)

theorem tensorIso33_right :
    (T.tensorIso33 ω.symm (Iso.refl (𝟙 e ≫ 𝟙 e ≫ 𝟙 e))).hom =
      T.tensorHom x₁ (𝟙 e) ◁ (compTensorId T x₂ x₃ e).inv ≫
        (T.tensorIso3 ω (whiskerLeftIso (𝟙 e) (λ_ (𝟙 e)))).inv := by
  let θ : (x₂ ×ₘ 𝟙 e) ≫ (x₃ ×ₘ 𝟙 e) ⟶ (x₂ ≫ x₃ ×ₘ 𝟙 e) := (𝟙 (x₂ ≫ x₃) ×ₘ (λ_ (𝟙 e)).hom)
  let η : (x₁ ×ₘ 𝟙 e) ≫ (x₂ ≫ x₃ ×ₘ 𝟙 e) ⟶ (y₁ ×ₘ 𝟙 e) ≫ (y₂ ×ₘ 𝟙 e) ≫ (y₃ ×ₘ 𝟙 e) :=
    (ω.inv ×ₘ 𝟙 e ◁ (λ_ (𝟙 e)).inv)
  have h := map₂_whiskerLeft_comp T.tensor θ η
  have h' : (x₁ ×ₘ 𝟙 e) ◁ θ ≫ η = (ω.inv ×ₘ 𝟙 (𝟙 e ≫ 𝟙 e ≫ 𝟙 e)) :=
    Prod.ext (show x₁ ◁ 𝟙 (x₂ ≫ x₃) ≫ ω.inv = ω.inv by simp)
      (show 𝟙 e ◁ (λ_ (𝟙 e)).hom ≫ 𝟙 e ◁ (λ_ (𝟙 e)).inv = 𝟙 _ by simp)
  rw [h'] at h
  refine Eq.trans ?_ ((congrArg (fun t => T.tensorHom x₁ (𝟙 e) ◁ (T.tensor.mapComp (x₂ ×ₘ 𝟙 e)
    (x₃ ×ₘ 𝟙 e)).inv ≫ t ≫ (T.tensor.mapComp (y₁ ×ₘ 𝟙 e) (y₂ ≫ y₃ ×ₘ 𝟙 e ≫ 𝟙 e)).hom ≫
    T.tensorHom y₁ (𝟙 e) ◁ (T.tensor.mapComp (y₂ ×ₘ 𝟙 e) (y₃ ×ₘ 𝟙 e)).hom) h.symm).trans ?_)
  · simp only [Category.assoc]
    rfl
  · simp only [Category.assoc, TensorAssociator.tensorIso3, Iso.trans_inv, compTensorId,
      Iso.symm_inv, Bicategory.whiskerLeft_comp]
    rfl

theorem tensorIso33_left :
    (T.tensorIso33 (Iso.refl (𝟙 e ≫ 𝟙 e ≫ 𝟙 e)) ω.symm).hom =
      T.tensorHom (𝟙 e) x₁ ◁ (idTensorComp T e x₂ x₃).inv ≫
        (T.tensorIso3 (whiskerLeftIso (𝟙 e) (λ_ (𝟙 e))) ω).inv := by
  let θ : (𝟙 e ×ₘ x₂) ≫ (𝟙 e ×ₘ x₃) ⟶ (𝟙 e ×ₘ x₂ ≫ x₃) := ((λ_ (𝟙 e)).hom ×ₘ 𝟙 (x₂ ≫ x₃))
  let η : (𝟙 e ×ₘ x₁) ≫ (𝟙 e ×ₘ x₂ ≫ x₃) ⟶ (𝟙 e ×ₘ y₁) ≫ (𝟙 e ×ₘ y₂) ≫ (𝟙 e ×ₘ y₃) :=
    (𝟙 e ◁ (λ_ (𝟙 e)).inv ×ₘ ω.inv)
  have h := map₂_whiskerLeft_comp T.tensor θ η
  have h' : (𝟙 e ×ₘ x₁) ◁ θ ≫ η = (𝟙 (𝟙 e ≫ 𝟙 e ≫ 𝟙 e) ×ₘ ω.inv) :=
    Prod.ext (show 𝟙 e ◁ (λ_ (𝟙 e)).hom ≫ 𝟙 e ◁ (λ_ (𝟙 e)).inv = 𝟙 _ by simp)
      (show x₁ ◁ 𝟙 (x₂ ≫ x₃) ≫ ω.inv = ω.inv by simp)
  rw [h'] at h
  refine Eq.trans ?_ ((congrArg (fun t => T.tensorHom (𝟙 e) x₁ ◁ (T.tensor.mapComp (𝟙 e ×ₘ x₂)
    (𝟙 e ×ₘ x₃)).inv ≫ t ≫ (T.tensor.mapComp (𝟙 e ×ₘ y₁) (𝟙 e ≫ 𝟙 e ×ₘ y₂ ≫ y₃)).hom ≫
    T.tensorHom (𝟙 e) y₁ ◁ (T.tensor.mapComp (𝟙 e ×ₘ y₂) (𝟙 e ×ₘ y₃)).hom) h.symm).trans ?_)
  · simp only [Category.assoc]
    rfl
  · simp only [Category.assoc, TensorAssociator.tensorIso3, Iso.trans_inv, idTensorComp,
      Iso.symm_inv, Bicategory.whiskerLeft_comp]
    rfl

end Tensor

section Cells

variable (M : MonoidalBicategory B)
  {x₁ x₂ x₃ x₄ x₁₂ x₂₃ x₃₄ x₁₂₃ x₂₃₄ x₁₂₃₄ y₁₂₃ y₂₃₄ z₀ z₁ z₂ z₄ : B}
  {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₃ : M.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  {χ₀₁₄ : M.tensorObj x₁ x₂₃₄ ⟶ x₁₂₃₄} {ξ₀₁₄ : M.tensorObj x₁ y₂₃₄ ⟶ z₂}
  {χ₀₂₃ : M.tensorObj x₁₂ x₃ ⟶ y₁₂₃} {χ₀₂₄ : M.tensorObj x₁₂ x₃₄ ⟶ z₄}
  {χ₀₃₄ : M.tensorObj x₁₂₃ x₄ ⟶ z₁} {ξ₀₃₄ : M.tensorObj y₁₂₃ x₄ ⟶ z₀}
  {χ₁₂₃ : M.tensorObj x₂ x₃ ⟶ x₂₃} {χ₁₂₄ : M.tensorObj x₂ x₃₄ ⟶ x₂₃₄}
  {χ₁₃₄ : M.tensorObj x₂₃ x₄ ⟶ y₂₃₄} {χ₂₃₄ : M.tensorObj x₃ x₄ ⟶ x₃₄}
  {σ₁₂₃ : y₁₂₃ ⟶ x₁₂₃} {σ₂₃₄ : y₂₃₄ ⟶ x₂₃₄} {τ₁ : z₀ ⟶ z₁} {τ₂ : z₁ ⟶ z₂} {τ₃ : z₂ ⟶ x₁₂₃₄}
  {τ₄ : z₀ ⟶ z₄} {τ₅ : z₄ ⟶ x₁₂₃₄}
  (e₁ : M.tensorHom σ₁₂₃ (𝟙 x₄) ≫ χ₀₃₄ ≅ ξ₀₃₄ ≫ τ₁)
  (e₂ : M.tensorHom (𝟙 x₁) σ₂₃₄ ≫ χ₀₁₄ ≅ ξ₀₁₄ ≫ τ₃) (e₃ : τ₁ ≫ τ₂ ≫ τ₃ ≅ τ₄ ≫ τ₅)
  (μ₀₁₂₃ : M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃ ≫ σ₁₂₃)
  (μ₀₁₂₄ : M.assocApp x₁ x₂ x₃₄ ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ χ₀₂₄ ≫ τ₅)
  (μ₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ ξ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄ ≫ τ₂)
  (μ₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≅
    M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ ξ₀₃₄ ≫ τ₄)
  (μ₁₂₃₄ : M.assocApp x₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄ ≫ σ₂₃₄)

/-- The cell of the face `0134`, from a cell with another bracketing of `2`, `3`, `4`. -/
def face₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) (χ₁₃₄ ≫ σ₂₃₄) ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄ ≫ τ₂ ≫ τ₃ :=
  whiskerLeftIso (M.assocApp x₁ x₂₃ x₄)
      (whiskerRightIso (idTensorComp M.toTensorAssociator x₁ χ₁₃₄ σ₂₃₄) χ₀₁₄) ≪⊗≫
    whiskerLeftIso (M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) χ₁₃₄) e₂ ≪⊗≫
    whiskerRightIso μ₀₁₃₄ τ₃ ≪⊗≫ Iso.refl _

/-- The cell of the face `0234`, from a cell with another bracketing of `1`, `2`, `3` and from the
pentagonator of the source. -/
def face₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≫ τ₅ ≅
    M.tensorHom (χ₀₂₃ ≫ σ₁₂₃) (𝟙 x₄) ≫ χ₀₃₄ ≫ τ₂ ≫ τ₃ :=
  Iso.refl _ ≪⊗≫ whiskerRightIso μ₀₂₃₄ τ₅ ≪⊗≫
    whiskerLeftIso (M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ ξ₀₃₄) e₃.symm ≪⊗≫
    whiskerLeftIso (M.tensorHom χ₀₂₃ (𝟙 x₄)) (whiskerRightIso e₁.symm (τ₂ ≫ τ₃)) ≪⊗≫
    whiskerRightIso (compTensorId M.toTensorAssociator χ₀₂₃ σ₁₂₃ x₄).symm (χ₀₃₄ ≫ τ₂ ≫ τ₃)

variable (χ₀₁₂ χ₀₂₃) (τ₂ τ₃) in
/-- The comparison of the two paths at which the sides of the axioms start. -/
def start : M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄) ≫
      ξ₀₃₄ ≫ τ₁ ≫ τ₂ ≫ τ₃ ≅
    (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom (χ₀₂₃ ≫ σ₁₂₃) (𝟙 x₄)) ≫
      χ₀₃₄ ≫ τ₂ ≫ τ₃ :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄))
      (whiskerRightIso e₁.symm (τ₂ ≫ τ₃)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄))
      (whiskerRightIso (compTensorId M.toTensorAssociator χ₀₂₃ σ₁₂₃ x₄).symm
        (χ₀₃₄ ≫ τ₂ ≫ τ₃)) ≪⊗≫ Iso.refl _

theorem left_eq :
    𝟙 _ ⊗≫
      (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄)) ◁ e₁.inv ▷
        (τ₂ ≫ τ₃) ⊗≫
      (M.tensorIso33 μ₀₁₂₃.symm (Iso.refl (𝟙 x₄ ≫ 𝟙 x₄ ≫ 𝟙 x₄))).hom ▷ (χ₀₃₄ ≫ τ₂ ≫ τ₃) ⊗≫
      (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.tensorHom (M.tensorHom (𝟙 x₁) χ₁₂₃) (𝟙 x₄)) ◁
        μ₀₁₃₄.inv ▷ τ₃ ⊗≫
      M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ◁ (M.assocNat (𝟙 x₁) χ₁₂₃ (𝟙 x₄)).hom ▷
        (M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ ξ₀₁₄ ≫ τ₃) ⊗≫
      (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.assocApp x₁ (M.tensorObj x₂ x₃) x₄ ≫
        M.tensorHom (𝟙 x₁) (M.tensorHom χ₁₂₃ (𝟙 x₄)) ≫ M.tensorHom (𝟙 x₁) χ₁₃₄) ◁ e₂.inv ⊗≫
      (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.assocApp x₁ (M.tensorObj x₂ x₃) x₄) ◁
        (M.tensorIso33 (Iso.refl (𝟙 x₁ ≫ 𝟙 x₁ ≫ 𝟙 x₁)) μ₁₂₃₄.symm).hom ▷ χ₀₁₄ ⊗≫
      (M.pentagonator.app x₁ x₂ x₃ x₄).hom ▷
        (M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫ 𝟙 _ =
    (start M χ₀₁₂ χ₀₂₃ τ₂ τ₃ e₁).hom ≫
      (assocLeft M μ₀₁₂₃ (face₀₁₃₄ M e₂ μ₀₁₃₄) μ₁₂₃₄).inv ≫ (α_ _ _ _).hom := by
  unfold assocLeft face₀₁₃₄ start
  rw [tensorIso33_right, tensorIso33_left]
  simp only [bicategoricalIsoComp, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.symm_inv, whiskerLeftIso_hom, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv]
  generalize (M.tensorIso3 μ₀₁₂₃ (whiskerLeftIso (𝟙 x₄) (λ_ (𝟙 x₄)))).inv = g₁
  generalize (M.tensorIso3 (whiskerLeftIso (𝟙 x₁) (λ_ (𝟙 x₁))) μ₁₂₃₄).inv = g₂
  generalize (compTensorId M.toTensorAssociator χ₀₂₃ σ₁₂₃ x₄).inv = s₁
  generalize (idTensorComp M.toTensorAssociator x₁ χ₁₃₄ σ₂₃₄).inv = s₂
  let θ : M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ ξ₀₁₄ ≫ τ₃ ⟶ M.tensorHom (𝟙 x₁) (χ₁₃₄ ≫ σ₂₃₄) ≫ χ₀₁₄ :=
    M.tensorHom (𝟙 x₁) χ₁₃₄ ◁ e₂.inv ≫ (α_ _ _ _).inv ≫ s₂ ▷ χ₀₁₄
  calc
    _ = 𝟙 _ ⊗≫
          (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄)) ◁ e₁.inv ▷
            (τ₂ ≫ τ₃) ⊗≫
          (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ◁ s₁ ≫ g₁) ▷ (χ₀₃₄ ≫ τ₂ ≫ τ₃) ⊗≫
          (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫
            M.tensorHom (M.tensorHom (𝟙 x₁) χ₁₂₃) (𝟙 x₄)) ◁ μ₀₁₃₄.inv ▷ τ₃ ⊗≫
          M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ◁
            ((M.assocNat (𝟙 x₁) χ₁₂₃ (𝟙 x₄)).hom ▷ (M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ ξ₀₁₄ ≫ τ₃) ≫
              (M.assocApp x₁ (M.tensorObj x₂ x₃) x₄ ≫
                M.tensorHom (𝟙 x₁) (M.tensorHom χ₁₂₃ (𝟙 x₄))) ◁ θ) ⊗≫
          (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.assocApp x₁ (M.tensorObj x₂ x₃) x₄) ◁
            g₂ ▷ χ₀₁₄ ⊗≫
          (M.pentagonator.app x₁ x₂ x₃ x₄).hom ▷ (M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫
            M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫ 𝟙 _ := by
      simp only [θ]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      simp only [θ]
      bicategory

theorem right_eq :
    𝟙 _ ⊗≫
      (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ ξ₀₃₄) ◁ e₃.hom ⊗≫
      M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ◁ μ₀₂₃₄.inv ▷ τ₅ ⊗≫
      ((M.assocNat χ₀₁₂ (𝟙 x₃) (𝟙 x₄)).hom ≫ M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ◁
          (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄)).hom) ▷
        (M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≫ τ₅) ⊗≫
      M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ◁ (M.tensorNat (idNat χ₀₁₂) (idNat χ₂₃₄).symm).hom ▷
        (χ₀₂₄ ≫ τ₅) ⊗≫
      (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫ M.tensorHom (𝟙 (M.tensorObj x₁ x₂)) χ₂₃₄) ◁
        μ₀₁₂₄.inv ⊗≫
      M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ◁
        ((M.tensorHomIso (M.tensorIdIso x₁ x₂).symm (Iso.refl χ₂₃₄)).hom ▷ M.assocApp x₁ x₂ x₃₄ ≫
          (M.assocNat (𝟙 x₁) (𝟙 x₂) χ₂₃₄).hom) ▷ (M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫ 𝟙 _ =
    (start M χ₀₁₂ χ₀₂₃ τ₂ τ₃ e₁).hom ≫
      (assocRight M μ₀₁₂₄ (face₀₂₃₄ M e₁ e₃ μ₀₂₃₄)).inv ≫ (α_ _ _ _).hom := by
  have h₁ : (M.tensorNat (idNat χ₀₁₂).symm (idNat χ₂₃₄)).inv =
      (M.tensorNat (idNat χ₀₁₂) (idNat χ₂₃₄).symm).hom :=
    Category.assoc _ _ _
  have h₂ : (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄).symm).inv =
      (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄)).hom := rfl
  have h₃ : (M.tensorHomIso (M.tensorIdIso x₁ x₂) (Iso.refl χ₂₃₄)).inv =
      (M.tensorHomIso (M.tensorIdIso x₁ x₂).symm (Iso.refl χ₂₃₄)).hom := rfl
  unfold assocRight face₀₂₃₄ start
  simp only [bicategoricalIsoComp, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.symm_inv, whiskerLeftIso_hom, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    Iso.refl_hom, Iso.refl_inv]
  rw [h₁, h₂, h₃]
  generalize compTensorId M.toTensorAssociator χ₀₂₃ σ₁₂₃ x₄ = s₁
  let P := M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄)
  let T := 𝟙 (P ≫ ξ₀₃₄ ≫ τ₁ ≫ τ₂ ≫ τ₃) ⊗≫ (P ≫ ξ₀₃₄) ◁ e₃.hom ⊗≫
    M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ◁ μ₀₂₃₄.inv ▷ τ₅ ⊗≫
    ((M.assocNat χ₀₁₂ (𝟙 x₃) (𝟙 x₄)).hom ≫ M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ◁
        (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄)).hom) ▷
      (M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≫ τ₅) ⊗≫
    M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ◁ (M.tensorNat (idNat χ₀₁₂) (idNat χ₂₃₄).symm).hom ▷
      (χ₀₂₄ ≫ τ₅) ⊗≫
    (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫ M.tensorHom (𝟙 (M.tensorObj x₁ x₂)) χ₂₃₄) ◁
      μ₀₁₂₄.inv ⊗≫
    M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ◁
      ((M.tensorHomIso (M.tensorIdIso x₁ x₂).symm (Iso.refl χ₂₃₄)).hom ▷ M.assocApp x₁ x₂ x₃₄ ≫
        (M.assocNat (𝟙 x₁) (𝟙 x₂) χ₂₃₄).hom) ▷ (M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄)
  symm
  calc
    _ = 𝟙 _ ⊗≫ P ◁ e₁.inv ▷ (τ₂ ≫ τ₃) ⊗≫
          M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ◁ (s₁.inv ≫ s₁.hom) ▷ (χ₀₃₄ ≫ τ₂ ≫ τ₃) ⊗≫
          P ◁ e₁.hom ▷ (τ₂ ≫ τ₃) ⊗≫ T ⊗≫ 𝟙 _ := by
      simp only [T, P]
      bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (e₁.inv ≫ e₁.hom) ▷ (τ₂ ≫ τ₃) ⊗≫ T ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]
      simp only [P]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      simp only [T, P]
      bicategory

end Cells

variable {S : MonoidalBicategory A} {M : MonoidalBicategory B} {F : A ⥤ᵖ B}
  (χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F) (ω : ∀ X Y Z, AssocCell χ X Y Z) {ι : Type u₀}
  (p : (indiscreteTricategory ι M).Obj) (X Y Z W : A)

/-- The cell of the face `0123` of the string `X`, `Y`, `Z` of arrows of `S`. -/
abbrev ω₀₁₂₃ : Trifunctor.AssocCell (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p)
    (d := p) (χApp χ X Y) (χApp χ (S.tensorObj X Y) Z ≫ F.map (S.assocApp X Y Z)) (χApp χ Y Z)
    (χApp χ X (S.tensorObj Y Z)) :=
  ωFig χ ω X Y Z

/-- The cell of the face `0134` of the string `X`, `Y`, `Z`, `W` of arrows of `S`. -/
def ω₀₁₃₄ : Trifunctor.AssocCell (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p)
    (d := p) (χApp χ X (S.tensorObj Y Z))
    (χApp χ (S.tensorObj X (S.tensorObj Y Z)) W ≫ F.map (S.assocApp X (S.tensorObj Y Z) W) ≫
      F.map (S.tensorHom (𝟙 X) (S.assocApp Y Z W)))
    (χApp χ (S.tensorObj Y Z) W ≫ F.map (S.assocApp Y Z W))
    (χApp χ X (S.tensorObj Y (S.tensorObj Z W))) :=
  face₀₁₃₄ M (natIdTensor χ X (S.assocApp Y Z W)) (ωFig χ ω X (S.tensorObj Y Z) W)

/-- The cell of the face `0234` of the string `X`, `Y`, `Z`, `W` of arrows of `S`. It contains the
image of the pentagonator of `S`. -/
def ω₀₂₃₄ : Trifunctor.AssocCell (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p)
    (d := p) (χApp χ (S.tensorObj X Y) Z ≫ F.map (S.assocApp X Y Z))
    (χApp χ (S.tensorObj X (S.tensorObj Y Z)) W ≫ F.map (S.assocApp X (S.tensorObj Y Z) W) ≫
      F.map (S.tensorHom (𝟙 X) (S.assocApp Y Z W)))
    (χApp χ Z W)
    (χApp χ (S.tensorObj X Y) (S.tensorObj Z W) ≫ F.map (S.assocApp X Y (S.tensorObj Z W))) :=
  face₀₂₃₄ M (natTensorId χ (S.assocApp X Y Z) W)
    ((F.mapComp₃ _ _ _).symm ≪≫ F.map₂Iso (S.pentagonator.app X Y Z W) ≪≫ F.mapComp _ _)
    (ωFig χ ω (S.tensorObj X Y) Z W)

/-- **The axiom (HTA1) of a monoidal homomorphism is that of a trifunctor**, for every monoidal
bicategory `S` as its source: it is the equation of the axiom of a trifunctor at all strings of four
arrows of `S`. -/
theorem hta1_iff :
    TensorComparison.HTA1 χ ω S.pentagonator M.pentagonator ↔ ∀ X Y Z W : A,
      Trifunctor.hta1Left (ω₀₁₂₃ χ ω p X Y Z) (ω₀₁₃₄ χ ω p X Y Z W) (ω₀₁₂₃ χ ω p Y Z W) =
        Trifunctor.hta1Right (ω₀₁₂₃ χ ω p X Y (S.tensorObj Z W)) (ω₀₂₃₄ χ ω p X Y Z W)
          (Iso.refl (𝟙 (F.obj (S.tensorObj X (S.tensorObj Y (S.tensorObj Z W)))))) := by
  refine forall₄_congr fun X Y Z W => Iff.trans (Eq.congr
    (left_eq M (natTensorId χ (S.assocApp X Y Z) W) (natIdTensor χ X (S.assocApp Y Z W))
      (ωFig χ ω X Y Z) (ωFig χ ω X (S.tensorObj Y Z) W) (ωFig χ ω Y Z W))
    (right_eq M (natTensorId χ (S.assocApp X Y Z) W)
      ((F.mapComp₃ _ _ _).symm ≪≫ F.map₂Iso (S.pentagonator.app X Y Z W) ≪≫ F.mapComp _ _)
      (ωFig χ ω X Y (S.tensorObj Z W)) (ωFig χ ω (S.tensorObj X Y) Z W))) ?_
  rw [Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right]
  exact Iff.trans ⟨fun h => Iso.ext_inv h, congrArg Iso.inv⟩
    (StatementNotions.hta1_iff M p _ _ _ _ _).symm

end StatementNotions.AlgebraicSource
