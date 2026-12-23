/-
The middle unit cells of a tricategory over strings with identities.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.UnitCells
import Canon.Lemmas.StatementNotions.SegalNerve.UnitFaithful

/-!
# The middle unit cells of a tricategory over strings with identities

The middle unit cells of a tricategory determine the comparisons of a string with the right unitor.

* `StatementNotions.SegalTricategory.exists_rightCell`: the comparison with the right unitor.
* `StatementNotions.SegalTricategory.MiddleOver.of_pentagon`: the middle unit cells at a composite.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions.Trifunctor
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

/-- The triangle at the other end of an invertible 2-cell. -/
theorem exists_triangleComm {B : Type u} [Bicategory.{w, v} B] {a b z : B} {x : a ⟶ z} {y : b ⟶ z}
    {u u' : a ⟶ b} (n : u ≫ y ≅ x) (t : u ≅ u') : ∃ n' : u' ≫ y ≅ x, TriangleComm n n' t.hom :=
  ⟨whiskerRightIso t.symm y ≪≫ n, by simp [TriangleComm]⟩

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {v₀ v₁ v₂ v₃ : 𝒯.Obj} {f₀₁ : 𝒯.Hom v₀ v₁}
  {f₀₂ : 𝒯.Hom v₀ v₂} {f₀₃ : 𝒯.Hom v₀ v₃} {f₁₂ : 𝒯.Hom v₁ v₂} {f₁₃ : 𝒯.Hom v₁ v₃}
  {f₂₃ : 𝒯.Hom v₂ v₃} {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃}
  {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃} {e₁ : 𝒯.Hom v₁ v₁} {ι₁ : idObj 𝒯.id v₁ ⟶ e₁}
  {χ₀₁₁ : compObj 𝒯.comp f₀₁ e₁ ⟶ f₀₁}

/-- Every triangle of the right unitor at an equivalence comes from a cell `δ`. -/
theorem exists_rightTri {A : 𝒯.Hom v₀ v₁} {x : A ⟶ f₀₁} (hx : Bicategory.IsEquivalence x)
    (N : rApp 𝒯.rightUnitor A ≫ x ≅ compHom 𝒯.comp x ι₁ ≫ χ₀₁₁) :
    ∃ δ : RightCell ι₁ χ₀₁₁, rightTri 𝒯.rightUnitor δ x = N := by
  obtain ⟨δ, hδ⟩ := exists_appTri (𝒯.rightUnitor v₀ v₁).hom (o := f₀₁) (z := f₀₁) hx
    (p := compHom 𝒯.comp (𝟙 f₀₁) ι₁ ≫ χ₀₁₁) (q := 𝟙 f₀₁)
    (conjTri N (tensorTri χ₀₁₁ (ρ_ x) (unitTri ι₁)).symm (ρ_ x).symm)
  have h : ρ_ (rApp 𝒯.rightUnitor f₀₁) ≪≫ ((ρ_ _).symm ≪≫ δ).symm.symm = δ := by
    ext
    exact (ρ_ _).hom_inv_id_assoc _
  exact ⟨((ρ_ _).symm ≪≫ δ).symm, (congrArg (fun d => conjTri ((𝒯.rightUnitor v₀ v₁).hom.appTri
    (o := f₀₁) (z := f₀₁) d x) _ _) h).trans ((congrArg (fun n => conjTri n _ _) hδ).trans
      (conjTri_symm _ _ _))⟩

/-- The comparison with the right unitor is determined by the middle unit cells. -/
theorem exists_rightCell {χ₁₁₁ : compObj 𝒯.comp e₁ e₁ ⟶ e₁}
    (ω₀₁₁₁ : AssocCell χ₀₁₁ χ₀₁₁ χ₁₁₁ χ₀₁₁) (γ₁₁ : LeftCell ι₁ χ₁₁₁)
    (hι : Bicategory.IsEquivalence ι₁) (hχ : Bicategory.IsEquivalence χ₀₁₁) :
    ∃ δ₀₁ : RightCell ι₁ χ₀₁₁, MiddleOver ω₀₁₁₁ γ₁₁ δ₀₁ := by
  have hid := IsEquivalence.id f₀₁
  obtain ⟨M, hM⟩ := exists_triangleComm (compTri (assocTri 𝒯.associator ω₀₁₁₁ (𝟙 _) ι₁ ι₁)
    (tensorTri χ₀₁₁ (λ_ (𝟙 _)) (leftTri 𝒯.leftUnitor γ₁₁ ι₁))) (𝒯.middleUnit f₀₁ _)
  obtain ⟨N, rfl⟩ := exists_tensorTri hχ hid hι M
  obtain ⟨δ, rfl⟩ := exists_rightTri hid N
  exact ⟨δ, MiddleOver.of_isEquivalence hid hι hM⟩

variable {χ₁₁₂ : compObj 𝒯.comp e₁ f₁₂ ⟶ f₁₂} {χ₁₁₃ : compObj 𝒯.comp e₁ f₁₃ ⟶ f₁₃}
  {ω₀₁₁₂ : AssocCell χ₀₁₁ χ₀₁₂ χ₁₁₂ χ₀₁₂} {ω₀₁₁₃ : AssocCell χ₀₁₁ χ₀₁₃ χ₁₁₃ χ₀₁₃}
  {ω₁₁₂₃ : AssocCell χ₁₁₂ χ₁₂₃ χ₁₂₃ χ₁₁₃} {γ₁₂ : LeftCell ι₁ χ₁₁₂} {γ₁₃ : LeftCell ι₁ χ₁₁₃}
  {δ₀₁ : RightCell ι₁ χ₀₁₁}

/-- The middle unit cells at a composite. -/
theorem MiddleOver.of_pentagon (h₂ : MiddleOver ω₀₁₁₂ γ₁₂ δ₀₁) (h : LeftOver ω₁₁₂₃ γ₁₂ γ₁₃)
    (hπ : Pentagon ω₀₁₁₂ ω₀₁₁₃ ω₀₁₂₃ ω₀₁₂₃ ω₁₁₂₃) (hχ : Bicategory.IsEquivalence χ₁₂₃) :
    MiddleOver ω₀₁₁₃ γ₁₃ δ₀₁ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) := IsEquivalence.id f
  apply MiddleOver.of_isEquivalence (hid f₀₁) (isEquivalence_fold (hid f₁₂) (hid f₂₃) hχ)
  unfold MiddleOver at h₂
  unfold LeftOver at h
  unfold Pentagon at hπ
  have hR := congrArg (TriangleComm
    (compTri
      (compTri (tensorTri χ₀₂₃ (assocTri 𝒯.associator ω₀₁₁₂ (𝟙 _) ι₁ (𝟙 _)) (λ_ (𝟙 _)))
        (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 _) (compHom 𝒯.comp ι₁ (𝟙 _) ≫ χ₁₁₂) (𝟙 _)))
      (tensorTri χ₀₁₃ (λ_ (𝟙 _)) (tensorTri χ₁₂₃ (leftTri 𝒯.leftUnitor γ₁₂ (𝟙 _)) (λ_ (𝟙 _)))))
    (compTri (assocTri 𝒯.associator ω₀₁₂₃ (compHom 𝒯.comp (𝟙 _) ι₁ ≫ χ₀₁₁) (𝟙 _) (𝟙 _))
      (tensorTri χ₀₁₃ (rightTri 𝒯.rightUnitor δ₀₁ (𝟙 _)) (λ_ (compHom 𝒯.comp (𝟙 _) (𝟙 _) ≫ χ₁₂₃)))))
    (𝒯.unitPrisms.1 f₀₁ f₁₂ f₂₃)
  refine TriangleComm.elim_comp (hR.mpr (lies_over _ _ _)) (lies_over _ _ _) (lies_over _ _ _)
    fun hR => ?_
  exact TriangleComm.elim_comp hR (lies_over _ _ _) (lies_over _ _ _)
    (TriangleComm.of_whiskerLeft (isEquivalence_assocApp _ _ _))

end StatementNotions.SegalTricategory
