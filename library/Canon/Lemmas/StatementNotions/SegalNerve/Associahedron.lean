/-
The pentagonator over strings of five arrows.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Pentagon
import Canon.Lemmas.StatementNotions.SegalNerve.UnitFaithful

/-!
# The pentagonator over strings of five arrows

If the pentagonator lies over five of the faces of a string of five arrows, then it does so over the
sixth. This is the axiom of a tricategory on composites of five.

* `StatementNotions.SegalTricategory.Pentagon.of_faces`: the face without the second vertex.
* `StatementNotions.SegalTricategory.Pentagon.zeroth`: the composite of the first arrow with the face
  without the first vertex.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory StatementNotions.Trifunctor
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {v₀ v₁ v₂ v₃ v₄ v₅ : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom v₀ v₁} {f₀₂ : 𝒯.Hom v₀ v₂} {f₀₃ : 𝒯.Hom v₀ v₃} {f₀₄ : 𝒯.Hom v₀ v₄}
  {f₀₅ : 𝒯.Hom v₀ v₅} {f₁₂ : 𝒯.Hom v₁ v₂} {f₁₃ : 𝒯.Hom v₁ v₃} {f₁₄ : 𝒯.Hom v₁ v₄}
  {f₁₅ : 𝒯.Hom v₁ v₅} {f₂₃ : 𝒯.Hom v₂ v₃} {f₂₄ : 𝒯.Hom v₂ v₄} {f₂₅ : 𝒯.Hom v₂ v₅}
  {f₃₄ : 𝒯.Hom v₃ v₄} {f₃₅ : 𝒯.Hom v₃ v₅} {f₄₅ : 𝒯.Hom v₄ v₅}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄} {χ₀₁₅ : compObj 𝒯.comp f₀₁ f₁₅ ⟶ f₀₅}
  {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃} {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄}
  {χ₀₂₅ : compObj 𝒯.comp f₀₂ f₂₅ ⟶ f₀₅} {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₀₃₅ : compObj 𝒯.comp f₀₃ f₃₅ ⟶ f₀₅} {χ₀₄₅ : compObj 𝒯.comp f₀₄ f₄₅ ⟶ f₀₅}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃} {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₂₅ : compObj 𝒯.comp f₁₂ f₂₅ ⟶ f₁₅} {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄}
  {χ₁₃₅ : compObj 𝒯.comp f₁₃ f₃₅ ⟶ f₁₅} {χ₁₄₅ : compObj 𝒯.comp f₁₄ f₄₅ ⟶ f₁₅}
  {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄} {χ₂₃₅ : compObj 𝒯.comp f₂₃ f₃₅ ⟶ f₂₅}
  {χ₂₄₅ : compObj 𝒯.comp f₂₄ f₄₅ ⟶ f₂₅} {χ₃₄₅ : compObj 𝒯.comp f₃₄ f₄₅ ⟶ f₃₅}

variable {ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃} {ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄}
  {ω₀₁₂₅ : AssocCell χ₀₁₂ χ₀₂₅ χ₁₂₅ χ₀₁₅} {ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄}
  {ω₀₁₃₅ : AssocCell χ₀₁₃ χ₀₃₅ χ₁₃₅ χ₀₁₅} {ω₀₁₄₅ : AssocCell χ₀₁₄ χ₀₄₅ χ₁₄₅ χ₀₁₅}
  {ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄} {ω₀₂₃₅ : AssocCell χ₀₂₃ χ₀₃₅ χ₂₃₅ χ₀₂₅}
  {ω₀₂₄₅ : AssocCell χ₀₂₄ χ₀₄₅ χ₂₄₅ χ₀₂₅} {ω₀₃₄₅ : AssocCell χ₀₃₄ χ₀₄₅ χ₃₄₅ χ₀₃₅}
  {ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄} {ω₁₂₃₅ : AssocCell χ₁₂₃ χ₁₃₅ χ₂₃₅ χ₁₂₅}
  {ω₁₂₄₅ : AssocCell χ₁₂₄ χ₁₄₅ χ₂₄₅ χ₁₂₅} {ω₁₃₄₅ : AssocCell χ₁₃₄ χ₁₄₅ χ₃₄₅ χ₁₃₅}
  {ω₂₃₄₅ : AssocCell χ₂₃₄ χ₂₄₅ χ₃₄₅ χ₂₃₅}

/-- If the pentagonator lies over five of the faces of a string of five arrows, then it does so over
the face without the second vertex, at a composite of two arrows. -/
theorem Pentagon.sixth (h₀ : Pentagon ω₁₂₃₄ ω₁₂₃₅ ω₁₂₄₅ ω₁₃₄₅ ω₂₃₄₅)
    (h₂ : Pentagon ω₀₁₃₄ ω₀₁₃₅ ω₀₁₄₅ ω₀₃₄₅ ω₁₃₄₅) (h₃ : Pentagon ω₀₁₂₄ ω₀₁₂₅ ω₀₁₄₅ ω₀₂₄₅ ω₁₂₄₅)
    (h₄ : Pentagon ω₀₁₂₃ ω₀₁₂₅ ω₀₁₃₅ ω₀₂₃₅ ω₁₂₃₅) (h₅ : Pentagon ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄)
    {X : 𝒯.Hom v₀ v₁} {Y : 𝒯.Hom v₁ v₂} {B : 𝒯.Hom v₂ v₃} {C : 𝒯.Hom v₃ v₄} {D : 𝒯.Hom v₄ v₅}
    (x₁ : X ⟶ f₀₁) (x₂ : Y ⟶ f₁₂) (y : B ⟶ f₂₃) (z : C ⟶ f₃₄) (w : D ⟶ f₄₅) : TriangleComm
      (compTri (tensorTri χ₀₄₅ (assocTri 𝒯.associator ω₀₂₃₄ (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂) y z)
          (λ_ w))
        (compTri (assocTri 𝒯.associator ω₀₂₄₅ (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂)
            (compHom 𝒯.comp y z ≫ χ₂₃₄) w)
          (tensorTri χ₀₂₅ (λ_ (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂))
            (assocTri 𝒯.associator ω₂₃₄₅ y z w))))
      (compTri (assocTri 𝒯.associator ω₀₃₄₅ (compHom 𝒯.comp (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂) y ≫ χ₀₂₃)
          z w)
        (assocTri 𝒯.associator ω₀₂₃₅ (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂) y (compHom 𝒯.comp z w ≫ χ₃₄₅)))
      (𝒯.pentagonator (compObj 𝒯.comp X Y) B C D).hom := by
  have H := 𝒯.associahedron X Y B C D
  unfold Pentagon at h₀ h₂ h₃ h₄ h₅
  have hR := congrArg (TriangleComm
    (compTri
      (compTri (tensorTri χ₀₄₅ (tensorTri χ₀₃₄
          (assocTri 𝒯.associator ω₀₁₂₃ x₁ x₂ y) (λ_ z)) (λ_ w))
        (compTri (tensorTri χ₀₄₅ (assocTri 𝒯.associator ω₀₁₃₄ x₁ (compHom 𝒯.comp x₂ y ≫ χ₁₂₃) z)
            (λ_ w))
          (tensorTri χ₀₄₅ (tensorTri χ₀₁₄ (λ_ x₁)
            (assocTri 𝒯.associator ω₁₂₃₄ x₂ y z)) (λ_ w))))
      (compTri (assocTri 𝒯.associator ω₀₁₄₅ x₁
          (compHom 𝒯.comp x₂ (compHom 𝒯.comp y z ≫ χ₂₃₄) ≫ χ₁₂₄) w)
        (compTri (tensorTri χ₀₁₅ (λ_ x₁)
            (assocTri 𝒯.associator ω₁₂₄₅ x₂ (compHom 𝒯.comp y z ≫ χ₂₃₄) w))
          (tensorTri χ₀₁₅ (λ_ x₁) (tensorTri χ₁₂₅ (λ_ x₂)
            (assocTri 𝒯.associator ω₂₃₄₅ y z w))))))
    (compTri
      (compTri (assocTri 𝒯.associator ω₀₃₄₅
          (compHom 𝒯.comp (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂) y ≫ χ₀₂₃) z w)
        (assocTri 𝒯.associator ω₀₂₃₅ (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂) y (compHom 𝒯.comp z w ≫ χ₃₄₅)))
      (assocTri 𝒯.associator ω₀₁₂₅ x₁ x₂
        (compHom 𝒯.comp y (compHom 𝒯.comp z w ≫ χ₃₄₅) ≫ χ₂₃₅)))) H
  replace hR := hR.mpr (lies_over _ _ _)
  iterate 3
    apply TriangleComm.elim_comp hR
    · exact lies_over _ _ _
    · exact lies_over _ _ _
    clear hR
    intro hR
  exact hR.of_whiskerRight

/-- If the pentagonator lies over five of the faces of a string of five arrows, then it does so over
the face without the second vertex. -/
theorem Pentagon.of_faces (hχ : Bicategory.IsEquivalence χ₀₁₂)
    (h₀ : Pentagon ω₁₂₃₄ ω₁₂₃₅ ω₁₂₄₅ ω₁₃₄₅ ω₂₃₄₅) (h₂ : Pentagon ω₀₁₃₄ ω₀₁₃₅ ω₀₁₄₅ ω₀₃₄₅ ω₁₃₄₅)
    (h₃ : Pentagon ω₀₁₂₄ ω₀₁₂₅ ω₀₁₄₅ ω₀₂₄₅ ω₁₂₄₅) (h₄ : Pentagon ω₀₁₂₃ ω₀₁₂₅ ω₀₁₃₅ ω₀₂₃₅ ω₁₂₃₅)
    (h₅ : Pentagon ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄) :
    Pentagon ω₀₂₃₄ ω₀₂₃₅ ω₀₂₄₅ ω₀₃₄₅ ω₂₃₄₅ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) := IsEquivalence.id f
  exact Pentagon.of_isEquivalence (isEquivalence_fold (hid _) (hid _) hχ) (hid _) (hid _) (hid _)
    (Pentagon.sixth h₀ h₂ h₃ h₄ h₅ (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _))

/-- If the pentagonator lies over five of the faces of a string of five arrows, then its composite
with the first arrow does so over the face without the first vertex. -/
theorem Pentagon.zeroth (h₁ : Pentagon ω₀₂₃₄ ω₀₂₃₅ ω₀₂₄₅ ω₀₃₄₅ ω₂₃₄₅)
    (h₂ : Pentagon ω₀₁₃₄ ω₀₁₃₅ ω₀₁₄₅ ω₀₃₄₅ ω₁₃₄₅) (h₃ : Pentagon ω₀₁₂₄ ω₀₁₂₅ ω₀₁₄₅ ω₀₂₄₅ ω₁₂₄₅)
    (h₄ : Pentagon ω₀₁₂₃ ω₀₁₂₅ ω₀₁₃₅ ω₀₂₃₅ ω₁₂₃₅) (h₅ : Pentagon ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄)
    {X : 𝒯.Hom v₀ v₁} {Y : 𝒯.Hom v₁ v₂} {B : 𝒯.Hom v₂ v₃} {C : 𝒯.Hom v₃ v₄} {D : 𝒯.Hom v₄ v₅}
    (x₁ : X ⟶ f₀₁) (x₂ : Y ⟶ f₁₂) (y : B ⟶ f₂₃) (z : C ⟶ f₃₄) (w : D ⟶ f₄₅) : TriangleComm
      (tensorTri χ₀₁₅ (compTri (λ_ x₁) (compTri (λ_ x₁) (λ_ x₁)))
        (compTri (tensorTri χ₁₄₅ (assocTri 𝒯.associator ω₁₂₃₄ x₂ y z) (λ_ w))
          (compTri (assocTri 𝒯.associator ω₁₂₄₅ x₂ (compHom 𝒯.comp y z ≫ χ₂₃₄) w)
            (tensorTri χ₁₂₅ (λ_ x₂) (assocTri 𝒯.associator ω₂₃₄₅ y z w)))))
      (tensorTri χ₀₁₅ (compTri (λ_ x₁) (λ_ x₁))
        (compTri (assocTri 𝒯.associator ω₁₃₄₅ (compHom 𝒯.comp x₂ y ≫ χ₁₂₃) z w)
          (assocTri 𝒯.associator ω₁₂₃₅ x₂ y (compHom 𝒯.comp z w ≫ χ₃₄₅))))
      ((𝒯.comp v₀ v₁ v₅).map₂
        ((whiskerLeftIso (𝟙 X) (λ_ (𝟙 X))).hom ×ₘ (𝒯.pentagonator Y B C D).hom)) := by
  have H := 𝒯.associahedron X Y B C D
  unfold Pentagon at h₁ h₂ h₃ h₄ h₅
  have hR := congrArg (TriangleComm
    (compTri
      (compTri (tensorTri χ₀₄₅ (tensorTri χ₀₃₄
          (assocTri 𝒯.associator ω₀₁₂₃ x₁ x₂ y) (λ_ z)) (λ_ w))
        (compTri (tensorTri χ₀₄₅ (assocTri 𝒯.associator ω₀₁₃₄ x₁ (compHom 𝒯.comp x₂ y ≫ χ₁₂₃) z)
            (λ_ w))
          (tensorTri χ₀₄₅ (tensorTri χ₀₁₄ (λ_ x₁)
            (assocTri 𝒯.associator ω₁₂₃₄ x₂ y z)) (λ_ w))))
      (compTri (assocTri 𝒯.associator ω₀₁₄₅ x₁
          (compHom 𝒯.comp x₂ (compHom 𝒯.comp y z ≫ χ₂₃₄) ≫ χ₁₂₄) w)
        (compTri (tensorTri χ₀₁₅ (λ_ x₁)
            (assocTri 𝒯.associator ω₁₂₄₅ x₂ (compHom 𝒯.comp y z ≫ χ₂₃₄) w))
          (tensorTri χ₀₁₅ (λ_ x₁) (tensorTri χ₁₂₅ (λ_ x₂)
            (assocTri 𝒯.associator ω₂₃₄₅ y z w))))))
    (compTri
      (compTri (assocTri 𝒯.associator ω₀₃₄₅
          (compHom 𝒯.comp (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂) y ≫ χ₀₂₃) z w)
        (assocTri 𝒯.associator ω₀₂₃₅ (compHom 𝒯.comp x₁ x₂ ≫ χ₀₁₂) y (compHom 𝒯.comp z w ≫ χ₃₄₅)))
      (assocTri 𝒯.associator ω₀₁₂₅ x₁ x₂
        (compHom 𝒯.comp y (compHom 𝒯.comp z w ≫ χ₃₄₅) ≫ χ₂₃₅)))) H
  refine TriangleComm.elim_comp (hR.mp (lies_over _ _ _)) (lies_over _ _ _) (lies_over _ _ _)
    fun hR => ?_
  refine TriangleComm.elim_comp hR (lies_over _ _ _) (lies_over _ _ _) fun hR => ?_
  refine TriangleComm.elim_comp_right hR (n₂ := compTri (tensorTri χ₀₄₅ (tensorTri χ₀₃₄
      (assocTri 𝒯.associator ω₀₁₂₃ x₁ x₂ y) (λ_ z)) (λ_ w))
    (compTri
      (compTri (tensorTri χ₀₄₅ (assocTri 𝒯.associator ω₀₁₃₄ x₁ (compHom 𝒯.comp x₂ y ≫ χ₁₂₃) z)
          (λ_ w))
        (compTri (assocTri 𝒯.associator ω₀₁₄₅ x₁
            (compHom 𝒯.comp (compHom 𝒯.comp x₂ y ≫ χ₁₂₃) z ≫ χ₁₃₄) w)
          (tensorTri χ₀₁₅ (λ_ x₁)
            (assocTri 𝒯.associator ω₁₃₄₅ (compHom 𝒯.comp x₂ y ≫ χ₁₂₃) z w))))
      (tensorTri χ₀₁₅ (λ_ x₁) (assocTri 𝒯.associator ω₁₂₃₅ x₂ y (compHom 𝒯.comp z w ≫ χ₃₄₅)))))
    (lies_over _ _ _) (lies_over _ _ _) fun hR => ?_
  replace hR := TriangleComm.of_whiskerLeft
    (((isEquivalence_compHom _ (isEquivalence_compHom _ (isEquivalence_assocApp _ _ _) (.id _))
      (.id _)).comp ((isEquivalence_compHom _ (isEquivalence_assocApp _ _ _) (.id _)).comp
        (isEquivalence_assocApp _ _ _)))) hR
  simp only [compIso3, compHomIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at hR
  refine TriangleComm.elim hR (lies_over _ _ _) fun hR => ?_
  exact TriangleComm.elim hR (lies_over _ _ _) fun hR => hR.of_comp (lies_over _ _ _)

end StatementNotions.SegalTricategory
