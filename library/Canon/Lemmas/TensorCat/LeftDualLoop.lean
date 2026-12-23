import Canon.Lemmas.TensorCat.SquaredNormValues
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Closed loops with chosen left duals

* In a monoidal category, the transpose of a morphism `f : x ⟶ x₂`, formed with a left dual
  `x₁` of `x` and a left dual `x₃` of `x₂`, turns the coevaluation of `x₃` into that of `x₁`
  followed by `f`.
* The canonical isomorphism `j : V ≅ Vᘁᘁ` of a finite-dimensional vector space makes the dual
  space `Vᘁ` a left dual of `V`, by `exactPairingCongrRight j`. The two closed loops made with
  this pairing and with the pairing of `V` with `Vᘁ` are traces.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Module

section Transpose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coevaluation of a left dual `x₃` of `x₂`, followed on the left factor by the transpose
`x₃ ⟶ x₁` of a morphism `f : x ⟶ x₂`, is the coevaluation of the left dual `x₁` of `x` followed
by `f` on the right factor. The transpose is written out: it is the composite
`x₃ ⟶ 𝟙 ⊗ x₃ ⟶ (x₁ ⊗ x) ⊗ x₃ ⟶ (x₁ ⊗ x₂) ⊗ x₃ ⟶ x₁ ⊗ (x₂ ⊗ x₃) ⟶ x₁ ⊗ 𝟙 ⟶ x₁`. -/
theorem coevaluation_comp_transpose_whiskerRight {x x₁ x₂ x₃ : C} (p₁ : ExactPairing x₁ x)
    (p₃ : ExactPairing x₃ x₂) (f : x ⟶ x₂) :
    p₃.coevaluation' ≫ ((λ_ x₃).inv ≫ p₁.coevaluation' ▷ x₃ ≫ (x₁ ◁ f) ▷ x₃ ≫
        (α_ x₁ x₂ x₃).hom ≫ x₁ ◁ p₃.evaluation' ≫ (ρ_ x₁).hom) ▷ x₂ =
      p₁.coevaluation' ≫ x₁ ◁ f :=
  @coevaluation_comp_leftAdjointMate C _ _ x x₂ (@HasLeftDual.mk C _ _ x x₁ p₁)
    (@HasLeftDual.mk C _ _ x₂ x₃ p₃) f

end Transpose

section Vec

variable (K : Type u) [Field K]

/-- The loop `𝟙 ⟶ V ⊗ Vᘁ ⟶ V ⊗ Vᘁ ⟶ 𝟙` of an endomorphism `f` of `V` on the left factor,
closed with the evaluation of the pairing that makes `Vᘁ` a left dual of `V`, has the scalar
`LinearMap.trace K V f`. -/
theorem fgModuleCat_endScalar_loop_exactPairingCongrRight (V : FGModuleCat.{u} K)
    (f : V ⟶ V) :
    endScalar K ((inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K)).coevaluation' ≫
        f ▷ (Vᘁ : FGModuleCat.{u} K) ≫
        (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
          ExactPairing (Vᘁ : FGModuleCat.{u} K) V).evaluation') =
      LinearMap.trace K V f.hom.hom := by
  rw [← fgModuleCat_endScalar_quantumTrace K V f]
  unfold quantumTraceB
  rw [comp_whiskerRight, Category.assoc]
  rfl

/-- The loop `𝟙 ⟶ Vᘁ ⊗ V ⟶ Vᘁ ⊗ V ⟶ 𝟙` of an endomorphism `g` of `V` on the right factor,
opened with the coevaluation of the pairing that makes `Vᘁ` a left dual of `V`, has the scalar
`LinearMap.trace K V g`. -/
theorem fgModuleCat_endScalar_loop_exactPairingCongrRight' (V : FGModuleCat.{u} K)
    (g : V ⟶ V) :
    endScalar K ((exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
          ExactPairing (Vᘁ : FGModuleCat.{u} K) V).coevaluation' ≫
        (Vᘁ : FGModuleCat.{u} K) ◁ g ≫
        (inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K)).evaluation') =
      LinearMap.trace K V g.hom.hom := by
  have h : (exactPairingCongrRight (fgModuleCatDoubleDualIso K V) :
        ExactPairing (Vᘁ : FGModuleCat.{u} K) V).coevaluation' ≫
      (Vᘁ : FGModuleCat.{u} K) ◁ g ≫
      (inferInstance : ExactPairing V (Vᘁ : FGModuleCat.{u} K)).evaluation' =
      η_ (Vᘁ : FGModuleCat K) ((Vᘁ : FGModuleCat K)ᘁ : FGModuleCat K) ≫
        (Vᘁ : FGModuleCat K) ◁ ((fgModuleCatDoubleDualIso K V).inv ≫ g) ≫
        ε_ V (Vᘁ : FGModuleCat K) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  rw [h, fgModuleCat_loop_left]
  exact endScalar_smul_id K
    (id_ne_zero_of_bijective_algebraMap (fgModuleCat_unit_end (k := K))) _

end Vec

end TensorCat
