/-
Unit cells of a tricategory at composites.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.OverCells

/-!
# Unit cells at composites

A string of arrows in a tricategory has comparisons of its arrows with the right unitor.  The one of
a composite is determined by that of its last arrow, and the middle unit cells lie over it.

* `RefinedNotions.SegalForm.exists_rightOver`, `RefinedNotions.SegalForm.MiddleOver.of_composite`.
-/

universe w v u u₀ w₁ v₁ u₁

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

section Bicategory

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {a b c z : A} {x : a ⟶ z} {y : b ⟶ z}
  {u₀ u₁ u₂ u₃ u₄ u₅ u₆ : a ⟶ b}

/-- If a pasting and all its other parts lie over an object, so does one in its middle. -/
theorem triangleComm_of_middle {n₀ : u₀ ≫ y ≅ x} {n₁ : u₁ ≫ y ≅ x} {n₂ : u₂ ≫ y ≅ x}
    {n₆ : u₆ ≫ y ≅ x} {r : u₀ ⟶ u₆} {p : u₀ ⟶ u₁} {t : u₁ ⟶ u₂} {q₁ : u₂ ⟶ u₃} {q₂ : u₃ ⟶ u₄}
    {q₃ : u₄ ⟶ u₅} {q₄ : u₅ ⟶ u₆} [IsIso p] [IsIso q₁] [IsIso q₂] [IsIso q₃] [IsIso q₄]
    (e : r = ((((p ≫ t) ≫ q₁) ≫ q₂) ≫ q₃) ≫ q₄) (hr : TriangleComm n₀ n₆ r)
    (hp : TriangleComm n₀ n₁ p) (hq : TriangleComm n₂ n₆ (q₁ ≫ q₂ ≫ q₃ ≫ q₄)) :
    TriangleComm n₁ n₂ t := by
  have h : p ≫ t = r ≫ (asIso (q₁ ≫ q₂ ≫ q₃ ≫ q₄)).inv := by
    rw [e]
    simp
  exact triangleComm_of_eq h hp (hr.comp (TriangleComm.inv (t := asIso (q₁ ≫ q₂ ≫ q₃ ≫ q₄)) hq))

end Bicategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₀₂ : 𝒯.Hom a c}
  {f₁₃ : 𝒯.Hom b d} {f₀₃ : 𝒯.Hom a d}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}
  {k : 𝒯.Hom c c} {ι₂ : idObj 𝒯.id c ⟶ k} {χ₁₂₂ : compObj 𝒯.comp f₁₂ k ⟶ f₁₂}
  {χ₀₂₂ : compObj 𝒯.comp f₀₂ k ⟶ f₀₂} {χ₂₂₃ : compObj 𝒯.comp k f₂₃ ⟶ f₂₃}

/-- Every triangle of the right unitor at an equivalence comes from a right unit cell. -/
theorem exists_rightTri_eq {A : 𝒯.Hom a c} {x : A ⟶ f₀₂} (hx : Bicategory.IsEquivalence x)
    (n : rApp 𝒯.rightUnitor A ≫ x ≅ compHom 𝒯.comp x ι₂ ≫ χ₀₂₂) :
    ∃ δ : RightCell ι₂ χ₀₂₂, rightTri 𝒯.rightUnitor δ x = n := by
  obtain ⟨ω, hω⟩ := exists_appTri_eq (𝒯.rightUnitor a c).hom (o := f₀₂) (z := f₀₂)
    (p := compHom 𝒯.comp (𝟙 f₀₂) ι₂ ≫ χ₀₂₂) (q := 𝟙 f₀₂) x hx
    (conjTri n (tensorTri χ₀₂₂ (ρ_ x) (unitTri ι₂)).symm (ρ_ x).symm)
  refine ⟨((ρ_ _).symm ≪≫ ω).symm, ?_⟩
  have h : ρ_ _ ≪≫ ((ρ_ (rApp 𝒯.rightUnitor f₀₂)).symm ≪≫ ω).symm.symm = ω :=
    Iso.ext ((ρ_ _).hom_inv_id_assoc ω.hom)
  refine (congrArg (fun ω => conjTri ((𝒯.rightUnitor a c).hom.appTri (o := f₀₂) (z := f₀₂)
    (p := compHom 𝒯.comp (𝟙 f₀₂) ι₂ ≫ χ₀₂₂) (q := 𝟙 f₀₂) (a := A) ω x)
      (tensorTri χ₀₂₂ (ρ_ x) (unitTri ι₂)) (ρ_ x)) h).trans ?_
  rw [hω]
  exact conjTri_conjTri_symm n _ _

/-- The comparison of the last arrow with the right unitor gives one of the composite, over which
the right unit cells lie. -/
theorem exists_rightOver (hχ : Bicategory.IsEquivalence χ₀₁₂)
    (ω₀₁₂₂ : AssocCell χ₀₁₂ χ₀₂₂ χ₁₂₂ χ₀₁₂) (δ₁₂ : RightCell ι₂ χ₁₂₂) :
    ∃ δ₀₂ : RightCell ι₂ χ₀₂₂, RightOver ω₀₁₂₂ δ₁₂ δ₀₂ := by
  let q := compHom 𝒯.comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂
  obtain ⟨δ, hδ⟩ := exists_rightTri_eq (ι₂ := ι₂) (χ₀₂₂ := χ₀₂₂)
    (isEquivalence_end hχ (.id f₀₁) (.id f₁₂))
    ((whiskerRightIso (𝒯.rightUnit f₀₁ f₁₂) q).symm ≪≫
      compTri (assocTri 𝒯.associator ω₀₁₂₂ (𝟙 f₀₁) (𝟙 f₁₂) ι₂)
        (tensorTri χ₀₁₂ (λ_ (𝟙 f₀₁)) (rightTri 𝒯.rightUnitor δ₁₂ (𝟙 f₁₂))))
  refine ⟨δ, RightAt.over (x' := 𝟙 f₀₁) (y' := 𝟙 f₁₂) ?_ (.id _) (.id _)⟩
  unfold RightAt TriangleComm
  rw [hδ]
  exact (whiskerRightIso (𝒯.rightUnit f₀₁ f₁₂) q).hom_inv_id_assoc _

/-- If the middle unit cells lie over the cells of an arrow, they lie over those of its composites.
This is the second unit axiom. -/
theorem MiddleOver.of_composite (hχ : Bicategory.IsEquivalence χ₀₁₂)
    {ω₀₁₂₂ : AssocCell χ₀₁₂ χ₀₂₂ χ₁₂₂ χ₀₁₂} {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃}
    {ω₀₂₂₃ : AssocCell χ₀₂₂ χ₀₂₃ χ₂₂₃ χ₀₂₃} {ω₁₂₂₃ : AssocCell χ₁₂₂ χ₁₂₃ χ₂₂₃ χ₁₂₃}
    {γ₂₃ : LeftCell ι₂ χ₂₂₃} {δ₁₂ : RightCell ι₂ χ₁₂₂} {δ₀₂ : RightCell ι₂ χ₀₂₂}
    (hπ : PentagonOver ω₀₁₂₂ ω₀₁₂₃ ω₀₁₂₃ ω₀₂₂₃ ω₁₂₂₃) (hμ : MiddleOver ω₁₂₂₃ γ₂₃ δ₁₂)
    (hρ : RightOver ω₀₁₂₂ δ₁₂ δ₀₂) : MiddleOver ω₀₂₂₃ γ₂₃ δ₀₂ := by
  have hK := 𝒯.unitPrisms.2 f₀₁ f₁₂ f₂₃
  simp only [bicategoricalComp, ← Category.assoc] at hK
  unfold PentagonOver PentagonAt at hπ
  unfold MiddleOver MiddleAt at hμ
  unfold RightOver RightAt at hρ
  refine MiddleAt.over (x' := compHom 𝒯.comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂) (y' := 𝟙 f₂₃) ?_
    (isEquivalence_end hχ (.id _) (.id _)) (.id _)
  refine TriangleComm.inv (t := (𝒯.middleUnit _ _).symm) (triangleComm_of_whiskerRight
    (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 f₀₁) (𝟙 f₁₂) (𝟙 f₂₃))
    (triangleComm_of_middle hK
      (n₀ := compTri
        (compTri (tensorTri χ₀₂₃ (assocTri 𝒯.associator ω₀₁₂₂ (𝟙 f₀₁) (𝟙 f₁₂) ι₂) (λ_ (𝟙 f₂₃)))
          (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 f₀₁) (compHom 𝒯.comp (𝟙 f₁₂) ι₂ ≫ χ₁₂₂) (𝟙 f₂₃)))
        (tensorTri χ₀₁₃ (λ_ (𝟙 f₀₁))
          (tensorTri χ₁₂₃ (rightTri 𝒯.rightUnitor δ₁₂ (𝟙 f₁₂)) (λ_ (𝟙 f₂₃)))))
      (n₆ := compTri
        (compTri (assocTri 𝒯.associator ω₀₂₂₃ (compHom 𝒯.comp (𝟙 f₀₁) (𝟙 f₁₂) ≫ χ₀₁₂) ι₂ (𝟙 f₂₃))
          (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 f₀₁) (𝟙 f₁₂) (compHom 𝒯.comp ι₂ (𝟙 f₂₃) ≫ χ₂₂₃)))
        (tensorTri χ₀₁₃ (λ_ (𝟙 f₀₁)) (tensorTri χ₁₂₃ (λ_ (𝟙 f₁₂))
          (leftTri 𝒯.leftUnitor γ₂₃ (𝟙 f₂₃))))) ?_ ?_ ?_))
  · exact triangleComm_of_over _ _
  · exact triangleComm_of_over _ _
  · exact triangleComm_of_over _ _

end RefinedNotions.SegalForm
