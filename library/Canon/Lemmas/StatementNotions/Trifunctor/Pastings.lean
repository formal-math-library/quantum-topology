/-
The pastings of a monoidal homomorphism, for a source that composes strictly.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.StatementNotions.Tricategory.Indiscrete
import Canon.Lemmas.StatementNotions.Trifunctor.TensorIdentities
import Canon.StatementNotions.Trifunctor

/-!
# The axioms of a trifunctor in a monoidal bicategory

The axioms (HTA1) and (HTA2) of a trifunctor with values in a monoidal bicategory `M`, compared with
those of a monoidal homomorphism in which the images of the associators and unitors of the source
are identities.

* `StatementNotions.hta1_iff`, `StatementNotions.hta2_iff`: the axioms as equations of isomorphisms.
* `StatementNotions.assocImageLeft_eq_iff`, `StatementNotions.unitImageLeft_eq_iff`: the axioms with
  1-morphisms in the place of the images of associators and unitors, at identities.
-/

universe w v u u₀

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B) {ι : Type u₀}
  (p : (indiscreteTricategory ι M).Obj)

section Assoc

variable {x₁ x₂ x₃ x₄ x₁₂ x₂₃ x₃₄ x₁₂₃ x₂₃₄ x₁₂₃₄ : B}
  {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂} {χ₀₁₃ : M.tensorObj x₁ x₂₃ ⟶ x₁₂₃}
  {χ₀₁₄ : M.tensorObj x₁ x₂₃₄ ⟶ x₁₂₃₄} {χ₀₂₃ : M.tensorObj x₁₂ x₃ ⟶ x₁₂₃}
  {χ₀₂₄ : M.tensorObj x₁₂ x₃₄ ⟶ x₁₂₃₄} {χ₀₃₄ : M.tensorObj x₁₂₃ x₄ ⟶ x₁₂₃₄}
  {χ₁₂₃ : M.tensorObj x₂ x₃ ⟶ x₂₃} {χ₁₂₄ : M.tensorObj x₂ x₃₄ ⟶ x₂₃₄}
  {χ₁₃₄ : M.tensorObj x₂₃ x₄ ⟶ x₂₃₄} {χ₂₃₄ : M.tensorObj x₃ x₄ ⟶ x₃₄}
  (ω₀₁₂₃ : M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃)
  (ω₀₁₂₄ : M.assocApp x₁ x₂ x₃₄ ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ χ₀₂₄)
  (ω₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≅
    M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄)
  (ω₁₂₃₄ : M.assocApp x₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄)

/-- The side of (HTA1) with the pentagonator, as an isomorphism. -/
def assocLeft :
    (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫ M.assocApp x₁ x₂ (M.tensorObj x₃ x₄)) ≫
        M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
      (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄)) ≫ χ₀₃₄ :=
  whiskerRightIso (M.pentagonator.app x₁ x₂ x₃ x₄).symm
      (M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫
        M.assocApp x₁ (M.tensorObj x₂ x₃) x₄)
      (whiskerRightIso (M.tensorIso3 (whiskerLeftIso (𝟙 x₁) (λ_ (𝟙 x₁))) ω₁₂₃₄) χ₀₁₄) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄))
      (whiskerRightIso (M.assocNat (𝟙 x₁) χ₁₂₃ (𝟙 x₄)).symm
        (M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄)) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫
        M.tensorHom (M.tensorHom (𝟙 x₁) χ₁₂₃) (𝟙 x₄)) ω₀₁₃₄ ≪⊗≫
    whiskerRightIso (M.tensorIso3 ω₀₁₂₃ (whiskerLeftIso (𝟙 x₄) (λ_ (𝟙 x₄)))) χ₀₃₄

/-- The other side of (HTA1), as an isomorphism. -/
def assocRight :
    (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫ M.assocApp x₁ x₂ (M.tensorObj x₃ x₄)) ≫
        M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
      (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄)) ≫ χ₀₃₄ :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄)
      (whiskerRightIso ((M.assocNat (𝟙 x₁) (𝟙 x₂) χ₂₃₄).symm ≪≫
        whiskerRightIso (M.tensorHomIso (M.tensorIdIso x₁ x₂) (Iso.refl χ₂₃₄))
          (M.assocApp x₁ x₂ x₃₄)) (M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄)) ≪⊗≫
    whiskerLeftIso (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫
        M.tensorHom (𝟙 (M.tensorObj x₁ x₂)) χ₂₃₄) ω₀₁₂₄ ≪⊗≫
    whiskerLeftIso (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄)
      (whiskerRightIso (M.tensorNat (idNat χ₀₁₂).symm (idNat χ₂₃₄)) χ₀₂₄) ≪⊗≫
    whiskerRightIso (whiskerLeftIso (M.assocApp (M.tensorObj x₁ x₂) x₃ x₄)
        (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄).symm) ≪≫
      (M.assocNat χ₀₁₂ (𝟙 x₃) (𝟙 x₄)).symm) (M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄)) ω₀₂₃₄ ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄)
      (Iso.refl (𝟙 x₁₂₃₄)).symm ≪⊗≫ Iso.refl _

theorem hta1_iff :
    Trifunctor.hta1Left (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p) (d := p)
          (e := p) ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ =
        Trifunctor.hta1Right (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p) (d := p)
          (e := p) ω₀₁₂₄ ω₀₂₃₄ (Iso.refl (𝟙 x₁₂₃₄)) ↔
      assocLeft M ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = assocRight M ω₀₁₂₄ ω₀₂₃₄ := by
  rw [Iso.ext_iff]
  rfl

variable {σ₁₂₃ : x₁₂₃ ⟶ x₁₂₃} {σ₂₃₄ : x₂₃₄ ⟶ x₂₃₄} {τ₁ τ₂ τ₃ τ₄ τ₅ : x₁₂₃₄ ⟶ x₁₂₃₄}
  (e₁ : χ₀₃₄ ≫ τ₁ ⟶ M.tensorHom σ₁₂₃ (𝟙 x₄) ≫ χ₀₃₄)
  (e₂ : χ₀₁₄ ≫ τ₃ ⟶ M.tensorHom (𝟙 x₁) σ₂₃₄ ≫ χ₀₁₄) (e₃ : τ₁ ≫ τ₂ ≫ τ₃ ⟶ τ₄ ≫ τ₅)
  (μ₀₁₂₃ : M.assocApp x₁ x₂ x₃ ≫ M.tensorHom (𝟙 x₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃) ≫ χ₀₂₃ ≫ σ₁₂₃)
  (μ₀₁₂₄ : M.assocApp x₁ x₂ x₃₄ ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₂ (𝟙 x₃₄) ≫ χ₀₂₄ ≫ τ₅)
  (μ₀₁₃₄ : M.assocApp x₁ x₂₃ x₄ ≫ M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄ ≅
    M.tensorHom χ₀₁₃ (𝟙 x₄) ≫ χ₀₃₄ ≫ τ₂)
  (μ₀₂₃₄ : M.assocApp x₁₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₁₂) χ₂₃₄ ≫ χ₀₂₄ ≅
    M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄ ≫ τ₄)
  (μ₁₂₃₄ : M.assocApp x₂ x₃ x₄ ≫ M.tensorHom (𝟙 x₂) χ₂₃₄ ≫ χ₁₂₄ ≅
    M.tensorHom χ₁₂₃ (𝟙 x₄) ≫ χ₁₃₄ ≫ σ₂₃₄)

/-- The side of (HTA1) of a monoidal homomorphism with the pentagonator of the target, with any
1-morphisms `σ` and `τ` in the place of the images of the associators. -/
def assocImageLeft :
    M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄ ≫
        τ₁ ≫ τ₂ ≫ τ₃ ⟶
      M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫ M.assocApp x₁ x₂ (M.tensorObj x₃ x₄) ≫
        M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ :=
  𝟙 _ ⊗≫
    (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄)) ◁ e₁ ▷
      (τ₂ ≫ τ₃) ⊗≫
    (M.tensorIso33 μ₀₁₂₃.symm (Iso.refl (𝟙 x₄ ≫ 𝟙 x₄ ≫ 𝟙 x₄))).hom ▷ (χ₀₃₄ ≫ τ₂ ≫ τ₃) ⊗≫
    (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.tensorHom (M.tensorHom (𝟙 x₁) χ₁₂₃) (𝟙 x₄)) ◁
      μ₀₁₃₄.inv ▷ τ₃ ⊗≫
    M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ◁ (M.assocNat (𝟙 x₁) χ₁₂₃ (𝟙 x₄)).hom ▷
      (M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄ ≫ τ₃) ⊗≫
    (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.assocApp x₁ (M.tensorObj x₂ x₃) x₄ ≫
      M.tensorHom (𝟙 x₁) (M.tensorHom χ₁₂₃ (𝟙 x₄)) ≫ M.tensorHom (𝟙 x₁) χ₁₃₄) ◁ e₂ ⊗≫
    (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.assocApp x₁ (M.tensorObj x₂ x₃) x₄) ◁
      (M.tensorIso33 (Iso.refl (𝟙 x₁ ≫ 𝟙 x₁ ≫ 𝟙 x₁)) μ₁₂₃₄.symm).hom ▷ χ₀₁₄ ⊗≫
    (M.pentagonator.app x₁ x₂ x₃ x₄).hom ▷
      (M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫ 𝟙 _

/-- The other side of (HTA1) of a monoidal homomorphism, with any 1-morphisms `τ` in the place of
the images of the associators. -/
def assocImageRight :
    M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄ ≫
        τ₁ ≫ τ₂ ≫ τ₃ ⟶
      M.assocApp (M.tensorObj x₁ x₂) x₃ x₄ ≫ M.assocApp x₁ x₂ (M.tensorObj x₃ x₄) ≫
        M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫ M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄ :=
  𝟙 _ ⊗≫
    (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄) ≫ χ₀₃₄) ◁ e₃ ⊗≫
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
        (M.assocNat (𝟙 x₁) (𝟙 x₂) χ₂₃₄).hom) ▷ (M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫ 𝟙 _

theorem assocImageLeft_eq :
    assocImageLeft M (τ₂ := 𝟙 _) ((ρ_ χ₀₃₄).hom ≫ (λ_ χ₀₃₄).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₃₄)
        ((ρ_ χ₀₁₄).hom ≫ (λ_ χ₀₁₄).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₁₄)
        (ω₀₁₂₃ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₃)).symm) (ω₀₁₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm)
        (ω₁₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₁₃₄)).symm) =
      𝟙 _ ⊗≫ (assocLeft M ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄).inv ⊗≫ 𝟙 _ := by
  unfold assocImageLeft assocLeft
  rw [M.tensorIso33_right, M.tensorIso33_left]
  simp only [bicategoricalIsoComp, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.symm_inv, whiskerLeftIso_hom]
  generalize (M.tensorIso3 ω₀₁₂₃ (whiskerLeftIso (𝟙 x₄) (λ_ (𝟙 x₄)))).inv = g₁
  generalize (M.tensorIso3 (whiskerLeftIso (𝟙 x₁) (λ_ (𝟙 x₁))) ω₁₂₃₄).inv = g₂
  calc
    _ = 𝟙 _ ⊗≫ (M.tensorHom (M.tensorHom χ₀₁₂ (𝟙 x₃)) (𝟙 x₄) ≫ M.tensorHom χ₀₂₃ (𝟙 x₄)) ◁
          ((M.tensorIdIso x₁₂₃ x₄).inv ≫ (M.tensorIdIso x₁₂₃ x₄).hom) ▷ χ₀₃₄ ⊗≫ g₁ ▷ χ₀₃₄ ⊗≫
        (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫
          M.tensorHom (M.tensorHom (𝟙 x₁) χ₁₂₃) (𝟙 x₄)) ◁ ω₀₁₃₄.inv ⊗≫
        M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ◁
          (M.assocNat (𝟙 x₁) χ₁₂₃ (𝟙 x₄)).hom ▷ (M.tensorHom (𝟙 x₁) χ₁₃₄ ≫ χ₀₁₄) ⊗≫
        (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.assocApp x₁ (M.tensorObj x₂ x₃) x₄ ≫
          M.tensorHom (𝟙 x₁) (M.tensorHom χ₁₂₃ (𝟙 x₄)) ≫ M.tensorHom (𝟙 x₁) χ₁₃₄) ◁
          ((M.tensorIdIso x₁ x₂₃₄).inv ≫ (M.tensorIdIso x₁ x₂₃₄).hom) ▷ χ₀₁₄ ⊗≫
        (M.tensorHom (M.assocApp x₁ x₂ x₃) (𝟙 x₄) ≫ M.assocApp x₁ (M.tensorObj x₂ x₃) x₄) ◁
          g₂ ▷ χ₀₁₄ ⊗≫
        (M.pentagonator.app x₁ x₂ x₃ x₄).hom ▷ (M.tensorHom (𝟙 x₁) (M.tensorHom (𝟙 x₂) χ₂₃₄) ≫
          M.tensorHom (𝟙 x₁) χ₁₂₄ ≫ χ₀₁₄) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]
      bicategory

theorem assocImageRight_eq :
    assocImageRight M (τ₁ := 𝟙 _) (τ₂ := 𝟙 _) (τ₃ := 𝟙 _) (λ_ _).hom
        (ω₀₁₂₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₄)).symm)
        (ω₀₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm) =
      𝟙 _ ⊗≫ (assocRight M ω₀₁₂₄ ω₀₂₃₄).inv ⊗≫ 𝟙 _ := by
  have h₁ : (M.tensorNat (idNat χ₀₁₂).symm (idNat χ₂₃₄)).inv =
      (M.tensorNat (idNat χ₀₁₂) (idNat χ₂₃₄).symm).hom :=
    Category.assoc _ _ _
  have h₂ : (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄).symm).inv =
      (M.tensorHomIso (Iso.refl χ₀₁₂) (M.tensorIdIso x₃ x₄)).hom := rfl
  have h₃ : (M.tensorHomIso (M.tensorIdIso x₁ x₂) (Iso.refl χ₂₃₄)).inv =
      (M.tensorHomIso (M.tensorIdIso x₁ x₂).symm (Iso.refl χ₂₃₄)).hom := rfl
  unfold assocImageRight assocRight
  simp only [bicategoricalIsoComp, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv,
    Iso.symm_inv, whiskerLeftIso_hom, Iso.refl_inv]
  rw [h₁, h₂, h₃]
  bicategory

theorem assocImageLeft_eq_iff :
    assocImageLeft M (τ₂ := 𝟙 _) ((ρ_ χ₀₃₄).hom ≫ (λ_ χ₀₃₄).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₃₄)
          ((ρ_ χ₀₁₄).hom ≫ (λ_ χ₀₁₄).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₁₄)
          (ω₀₁₂₃ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₃)).symm)
          (ω₀₁₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm)
          (ω₁₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₁₃₄)).symm) =
        assocImageRight M (λ_ _).hom (ω₀₁₂₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₂₄)).symm)
          (ω₀₂₃₄ ≪≫ (whiskerLeftIso _ (ρ_ χ₀₃₄)).symm) ↔
      assocLeft M ω₀₁₂₃ ω₀₁₃₄ ω₁₂₃₄ = assocRight M ω₀₁₂₄ ω₀₂₃₄ := by
  rw [assocImageLeft_eq, assocImageRight_eq]
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id, Iso.cancel_iso_hom_left,
    Iso.cancel_iso_hom_right]
  exact ⟨fun h => Iso.ext_inv h, congrArg Iso.inv⟩

end Assoc

section Unit

variable {x₁ x₂ i x₁₂ : B} {j : M.tensorUnit.unit ⟶ i} {χ₀₁₂ : M.tensorObj x₁ x₂ ⟶ x₁₂}
  {χ₀₁₁ : M.tensorObj x₁ i ⟶ x₁} {χ₁₁₂ : M.tensorObj i x₂ ⟶ x₂}
  (ω : M.assocApp x₁ i x₂ ≫ M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ χ₀₁₂ ≅ M.tensorHom χ₀₁₁ (𝟙 x₂) ≫ χ₀₁₂)
  (γ : M.tensorHom j (𝟙 x₂) ≫ χ₁₁₂ ≅ M.tensorUnit.lApp x₂)
  (δ : M.tensorHom (𝟙 x₁) j ≫ χ₀₁₁ ≅ M.tensorUnit.rApp x₁)

/-- The side of (HTA2) with the middle unit cell, as an isomorphism. -/
def unitLeft :
    M.assocApp x₁ M.tensorUnit.unit x₂ ≫
        (M.tensorHom (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) ≫ M.tensorHom (𝟙 x₁) χ₁₁₂) ≫ χ₀₁₂ ≅
      M.tensorHom (M.tensorUnit.rApp x₁) (𝟙 x₂) ≫ χ₀₁₂ :=
  whiskerLeftIso (M.assocApp x₁ M.tensorUnit.unit x₂)
      (whiskerRightIso (tensorator M.tensor (𝟙 x₁) (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) χ₁₁₂ ≪≫
        M.tensorHomIso (λ_ (𝟙 x₁)) γ) χ₀₁₂) ≪⊗≫
    whiskerRightIso (M.twoUnitors.middleApp x₁ x₂) χ₀₁₂

/-- The other side of (HTA2), as an isomorphism. -/
def unitRight :
    M.assocApp x₁ M.tensorUnit.unit x₂ ≫
        (M.tensorHom (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) ≫ M.tensorHom (𝟙 x₁) χ₁₁₂) ≫ χ₀₁₂ ≅
      M.tensorHom (M.tensorUnit.rApp x₁) (𝟙 x₂) ≫ χ₀₁₂ :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (M.assocNat (𝟙 x₁) j (𝟙 x₂)).symm (M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ χ₀₁₂) ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂)) ω ≪⊗≫
    whiskerRightIso (tensorator M.tensor (M.tensorHom (𝟙 x₁) j) χ₀₁₁ (𝟙 x₂) (𝟙 x₂) ≪≫
      M.tensorHomIso δ (λ_ (𝟙 x₂))) χ₀₁₂ ≪⊗≫
    whiskerLeftIso (M.tensorHom (M.tensorUnit.rApp x₁) (𝟙 x₂) ≫ χ₀₁₂) (Iso.refl (𝟙 x₁₂)) ≪⊗≫
    Iso.refl _

theorem hta2_iff :
    Trifunctor.hta2Left (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p) χ₀₁₂ γ =
        Trifunctor.hta2Right (𝒯 := indiscreteTricategory ι M) (a := p) (b := p) (c := p) ω δ
          (Iso.refl (𝟙 x₁₂)) ↔
      unitLeft M γ = unitRight M ω δ := by
  rw [Iso.ext_iff]
  rfl

variable {σ₁ : x₁ ⟶ x₁} {σ₂ : x₂ ⟶ x₂} {τ₁ τ₂ τ₃ : x₁₂ ⟶ x₁₂}
  (e₁ : χ₀₁₂ ≫ τ₁ ⟶ M.tensorHom σ₁ (𝟙 x₂) ≫ χ₀₁₂)
  (e₂ : χ₀₁₂ ≫ τ₃ ⟶ M.tensorHom (𝟙 x₁) σ₂ ≫ χ₀₁₂) (e₃ : τ₁ ≫ τ₂ ≫ τ₃ ⟶ 𝟙 x₁₂)
  (μ : M.assocApp x₁ i x₂ ≫ M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ χ₀₁₂ ≅
    M.tensorHom χ₀₁₁ (𝟙 x₂) ≫ χ₀₁₂ ≫ τ₂)
  (g : M.tensorHom j (𝟙 x₂) ≫ χ₁₁₂ ≫ σ₂ ≅ M.tensorUnit.lApp x₂)
  (d : σ₁ ≅ M.tensorUnit.rInvApp x₁ ≫ M.tensorHom (𝟙 x₁) j ≫ χ₀₁₁)

/-- The side of (HTA2) of a monoidal homomorphism with the middle unit cell of the target, with any
1-morphisms `σ` and `τ` in the place of the images of the associators and unitors. -/
def unitImageLeft : χ₀₁₂ ≫ τ₁ ≫ τ₂ ≫ τ₃ ⟶ χ₀₁₂ :=
  𝟙 _ ⊗≫ e₁ ▷ (τ₂ ≫ τ₃) ⊗≫
    (M.tensorIso13 d (λ_ (𝟙 x₂ ≫ 𝟙 x₂) ≪≫ λ_ (𝟙 x₂)).symm).hom ▷ (χ₀₁₂ ≫ τ₂ ≫ τ₃) ⊗≫
    (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫
      M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂)) ◁ μ.inv ▷ τ₃ ⊗≫
    M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁ (M.assocNat (𝟙 x₁) j (𝟙 x₂)).hom ▷
      (M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ χ₀₁₂ ≫ τ₃) ⊗≫
    (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫ M.assocApp x₁ M.tensorUnit.unit x₂ ≫
      M.tensorHom (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) ≫ M.tensorHom (𝟙 x₁) χ₁₁₂) ◁ e₂ ⊗≫
    (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫ M.assocApp x₁ M.tensorUnit.unit x₂) ◁
      (M.tensorIso13 (λ_ (𝟙 x₁ ≫ 𝟙 x₁) ≪≫ λ_ (𝟙 x₁)).symm g.symm).inv ▷ χ₀₁₂ ⊗≫
    (M.twoUnitors.μFig x₁ x₂).hom ▷ χ₀₁₂ ⊗≫ 𝟙 _

variable (χ₀₁₂) in
/-- The other side of (HTA2) of a monoidal homomorphism, with any 1-morphisms `τ` in the place of
the images of the associators and unitors. -/
def unitImageRight : χ₀₁₂ ≫ τ₁ ≫ τ₂ ≫ τ₃ ⟶ χ₀₁₂ :=
  𝟙 _ ⊗≫ χ₀₁₂ ◁ e₃ ⊗≫ 𝟙 _

variable (x₁ x₂) in
/-- The counit of the right unitor at `x₁`, tensored with the identity of `x₂`. -/
def unitCounit : M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫
    M.tensorHom (M.tensorUnit.rApp x₁) (𝟙 x₂) ≅ M.tensorHom (𝟙 x₁) (𝟙 x₂) :=
  tensorator M.tensor (M.tensorUnit.rInvApp x₁) (M.tensorUnit.rApp x₁) (𝟙 x₂) (𝟙 x₂) ≪≫
    M.tensorHomIso (M.tensorUnit.rCounitIso x₁) (λ_ (𝟙 x₂))

theorem unitImageLeft_eq :
    unitImageLeft M (τ₂ := 𝟙 _) ((ρ_ χ₀₁₂).hom ≫ (λ_ χ₀₁₂).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₁₂)
        ((ρ_ χ₀₁₂).hom ≫ (λ_ χ₀₁₂).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₁₂)
        (ω ≪≫ (whiskerLeftIso _ (ρ_ χ₀₁₂)).symm) (whiskerLeftIso _ (ρ_ χ₁₁₂) ≪≫ γ)
        ((M.tensorUnit.rCounitIso x₁).symm ≪≫ whiskerLeftIso _ δ.symm) =
      𝟙 _ ⊗≫ (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).inv ▷ χ₀₁₂ ⊗≫
        M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
          ((unitRight M ω δ).inv ≫ (unitLeft M γ).hom) ⊗≫
        (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).hom ▷ χ₀₁₂ ⊗≫ 𝟙 _ := by
  have h : (M.twoUnitors.μFig x₁ x₂).hom = M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
      (M.twoUnitors.middleApp x₁ x₂).hom ≫ (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).hom := by
    simp [TwoUnitors.μFig, unitCounit]
  unfold unitImageLeft
  rw [M.tensorIso13_right, M.tensorIso13_left, h, ← unitCounit]
  generalize unitCounit M x₁ x₂ = C
  unfold unitLeft unitRight
  simp only [bicategoricalIsoComp, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv,
    whiskerLeftIso_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_inv]
  clear h
  calc
    _ = 𝟙 _ ⊗≫ ((M.tensorIdIso x₁ x₂).inv ≫ C.inv) ▷ χ₀₁₂ ⊗≫
        M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁ ((M.tensorHomIso δ (λ_ (𝟙 x₂))).inv ≫
          (tensorator M.tensor (M.tensorHom (𝟙 x₁) j) χ₀₁₁ (𝟙 x₂) (𝟙 x₂)).inv) ▷ χ₀₁₂ ⊗≫
        (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫
          M.tensorHom (M.tensorHom (𝟙 x₁) j) (𝟙 x₂)) ◁ ω.inv ⊗≫
        M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁ (M.assocNat (𝟙 x₁) j (𝟙 x₂)).hom ▷
          (M.tensorHom (𝟙 x₁) χ₁₁₂ ≫ χ₀₁₂) ⊗≫
        (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫ M.assocApp x₁ M.tensorUnit.unit x₂ ≫
          M.tensorHom (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) ≫ M.tensorHom (𝟙 x₁) χ₁₁₂) ◁
          ((M.tensorIdIso x₁ x₂).inv ≫ (M.tensorIdIso x₁ x₂).hom) ▷ χ₀₁₂ ⊗≫
        (M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ≫ M.assocApp x₁ M.tensorUnit.unit x₂) ◁
          ((tensorator M.tensor (𝟙 x₁) (𝟙 x₁) (M.tensorHom j (𝟙 x₂)) χ₁₁₂).hom ≫
            (M.tensorHomIso (λ_ (𝟙 x₁)) γ).hom) ▷ χ₀₁₂ ⊗≫
        M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
          (M.twoUnitors.middleApp x₁ x₂).hom ▷ χ₀₁₂ ⊗≫
        (C.hom ≫ (M.tensorIdIso x₁ x₂).hom) ▷ χ₀₁₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

theorem unitImageLeft_eq_iff :
    unitImageLeft M (τ₂ := 𝟙 _)
          ((ρ_ χ₀₁₂).hom ≫ (λ_ χ₀₁₂).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₁₂)
          ((ρ_ χ₀₁₂).hom ≫ (λ_ χ₀₁₂).inv ≫ (M.tensorIdIso _ _).inv ▷ χ₀₁₂)
          (ω ≪≫ (whiskerLeftIso _ (ρ_ χ₀₁₂)).symm) (whiskerLeftIso _ (ρ_ χ₁₁₂) ≪≫ γ)
          ((M.tensorUnit.rCounitIso x₁).symm ≪≫ whiskerLeftIso _ δ.symm) =
        unitImageRight M χ₀₁₂ ((λ_ _).hom ≫ (λ_ _).hom) ↔ unitLeft M γ = unitRight M ω δ := by
  have h : unitImageRight M χ₀₁₂ ((λ_ _).hom ≫ (λ_ _).hom) =
      𝟙 _ ⊗≫ (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).inv ▷ χ₀₁₂ ⊗≫
        M.tensorHom (M.tensorUnit.rInvApp x₁) (𝟙 x₂) ◁
          𝟙 (M.tensorHom (M.tensorUnit.rApp x₁) (𝟙 x₂) ≫ χ₀₁₂) ⊗≫
        (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).hom ▷ χ₀₁₂ ⊗≫ 𝟙 _ := by
    generalize unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂ = C
    calc
      _ = 𝟙 _ ⊗≫ (C.inv ≫ C.hom) ▷ χ₀₁₂ ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        unfold unitImageRight
        bicategory
      _ = _ := by bicategory
  rw [unitImageLeft_eq, h]
  simp only [bicategoricalComp, Category.id_comp, Category.comp_id, cancel_epi, cancel_mono]
  let ε := tensorator M.tensor (M.tensorUnit.rApp x₁) (M.tensorUnit.rInvApp x₁) (𝟙 x₂) (𝟙 x₂) ≪≫
    M.tensorHomIso (M.tensorUnit.rUnitIso x₁) (λ_ (𝟙 x₂)) ≪≫ M.tensorIdIso _ _
  exact ⟨fun h => Iso.ext ((Iso.inv_comp_eq_id _).1 ((precompEquivalenceOfIso
    (unitCounit M x₁ x₂ ≪≫ M.tensorIdIso x₁ x₂).symm ε x₁₂).functor.map_injective h)),
    fun h => by rw [h, Iso.inv_hom_id]⟩

end Unit

end StatementNotions
