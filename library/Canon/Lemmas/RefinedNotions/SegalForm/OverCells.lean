/-
Associativity cells of a string of arrows that are determined by the pentagonator.
-/
import Canon.Lemmas.RefinedNotions.SegalForm.OverNaturality

/-!
# Cells of a string that are determined by the others

In a string of arrows in a tricategory, the comparison of the composites of three arrows with the
associator is determined by four others, if the pentagonator is to lie over the string.

* `RefinedNotions.SegalForm.exists_appTri_eq`: a transformation at an object from its triangle at an
  equivalence.
* `RefinedNotions.SegalForm.exists_pentagonOver`: the associativity cell.
-/

universe w v u u₀

open CategoryTheory AlgebraicTricategory
open Bicategory hiding idNat pasteNat
open StatementNotions StatementNotions.Trifunctor StatementNotions.SegalTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RefinedNotions.SegalForm

/-- A triangle is determined by a composite with it. -/
theorem exists_compTri {B : Type u} [Bicategory.{w, v} B] {a b c z : B} {x : a ⟶ z} {y : b ⟶ z}
    {k : c ⟶ z} {s : a ⟶ c} {u : a ⟶ b} {t : b ⟶ c} (l : s ≫ k ≅ x) (m : t ≫ k ≅ y)
    (e : s ≅ u ≫ t) : ∃ n : u ≫ y ≅ x, TriangleComm l (compTri n m) e.hom :=
  ⟨whiskerLeftIso u m.symm ≪≫ (α_ u t k).symm ≪≫ whiskerRightIso e.symm k ≪≫ l, by
    simp [TriangleComm, compTri]⟩

/-- Isomorphic ends may be replaced back. -/
theorem conjTri_conjTri_symm {B : Type u} [Bicategory.{w, v} B] {a b z : B} {x x' : a ⟶ z}
    {y y' : b ⟶ z} {u : a ⟶ b} (n : u ≫ y ≅ x) (i : x' ≅ x) (j : y' ≅ y) :
    conjTri (conjTri n i.symm j.symm) i j = n := by
  ext
  simp [conjTri]

/-- The triangle of a transformation at an equivalence determines that at an object. -/
theorem exists_appTri_eq {A : Type*} [Bicategory A] {C : Type*} [Bicategory C] {T T' : A ⥤ᵖ C}
    (θ : Pseudofunctor.StrongTrans T T') {o a : A} {z : C} {p : T.obj o ⟶ z} {q : T'.obj o ⟶ z}
    (x : a ⟶ o) (hx : Bicategory.IsEquivalence x)
    (m : θ.app a ≫ T'.map x ≫ q ≅ T.map x ≫ p) :
    ∃ ω : θ.app o ≫ q ≅ p, θ.appTri ω x = m := by
  obtain ⟨ω, hω⟩ := SymBicatGeneral.exists_whiskerLeftIso_eq
    (SymBicatGeneral.isEquivalence_pseudofunctor_map T hx)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ.naturality x) q ≪≫ α_ _ _ _ ≪≫ m)
  refine ⟨ω, Iso.ext ?_⟩
  simp [Pseudofunctor.StrongTrans.appTri, hω]

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}} {a b c d e : 𝒯.Obj}
  {f₀₁ : 𝒯.Hom a b} {f₁₂ : 𝒯.Hom b c} {f₂₃ : 𝒯.Hom c d} {f₃₄ : 𝒯.Hom d e} {f₀₂ : 𝒯.Hom a c}
  {f₁₃ : 𝒯.Hom b d} {f₂₄ : 𝒯.Hom c e} {f₀₃ : 𝒯.Hom a d} {f₁₄ : 𝒯.Hom b e} {f₀₄ : 𝒯.Hom a e}
  {χ₀₁₂ : compObj 𝒯.comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₁₃ : compObj 𝒯.comp f₀₁ f₁₃ ⟶ f₀₃}
  {χ₀₁₄ : compObj 𝒯.comp f₀₁ f₁₄ ⟶ f₀₄} {χ₀₂₃ : compObj 𝒯.comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₀₂₄ : compObj 𝒯.comp f₀₂ f₂₄ ⟶ f₀₄} {χ₀₃₄ : compObj 𝒯.comp f₀₃ f₃₄ ⟶ f₀₄}
  {χ₁₂₃ : compObj 𝒯.comp f₁₂ f₂₃ ⟶ f₁₃} {χ₁₂₄ : compObj 𝒯.comp f₁₂ f₂₄ ⟶ f₁₄}
  {χ₁₃₄ : compObj 𝒯.comp f₁₃ f₃₄ ⟶ f₁₄} {χ₂₃₄ : compObj 𝒯.comp f₂₃ f₃₄ ⟶ f₂₄}

/-- An associativity cell is determined by its triangle at some equivalences. -/
theorem exists_assocTri_eq {A : 𝒯.Hom a b} {B : 𝒯.Hom b c} {C : 𝒯.Hom c d} {x : A ⟶ f₀₁}
    {y : B ⟶ f₁₂} {z : C ⟶ f₂₃} (hx : Bicategory.IsEquivalence x)
    (hy : Bicategory.IsEquivalence y) (hz : Bicategory.IsEquivalence z)
    (n : assocApp 𝒯.associator A B C ≫ compHom 𝒯.comp x (compHom 𝒯.comp y z ≫ χ₁₂₃) ≫ χ₀₁₃ ≅
      compHom 𝒯.comp (compHom 𝒯.comp x y ≫ χ₀₁₂) z ≫ χ₀₂₃) :
    ∃ ω : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃, assocTri 𝒯.associator ω x y z = n := by
  obtain ⟨ω, h⟩ := exists_appTri_eq (𝒯.associator a b c d).hom (o := ((f₀₁, f₁₂), f₂₃))
    (a := ((A, B), C)) (z := f₀₃) (p := compHom 𝒯.comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃)
    (q := compHom 𝒯.comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃) ((x ×ₘ y) ×ₘ z)
    (isEquivalence_pair (isEquivalence_pair hx hy) hz)
    (conjTri n (tensorTri χ₀₂₃ (Iso.refl (compHom 𝒯.comp x y ≫ χ₀₁₂)) (ρ_ z)).symm
      (tensorTri χ₀₁₃ (ρ_ x) (Iso.refl (compHom 𝒯.comp y z ≫ χ₁₂₃))).symm)
  exact ⟨ω, (congrArg (fun m => conjTri m _ _) h).trans (conjTri_conjTri_symm n _ _)⟩

/-- **An associativity cell is determined by the pentagonator** and the four other ones. -/
theorem exists_pentagonOver (hχ : Bicategory.IsEquivalence χ₀₁₂)
    (ω₀₁₂₃ : AssocCell χ₀₁₂ χ₀₂₃ χ₁₂₃ χ₀₁₃) (ω₀₁₂₄ : AssocCell χ₀₁₂ χ₀₂₄ χ₁₂₄ χ₀₁₄)
    (ω₀₁₃₄ : AssocCell χ₀₁₃ χ₀₃₄ χ₁₃₄ χ₀₁₄) (ω₁₂₃₄ : AssocCell χ₁₂₃ χ₁₃₄ χ₂₃₄ χ₁₂₄) :
    ∃ ω₀₂₃₄ : AssocCell χ₀₂₃ χ₀₃₄ χ₂₃₄ χ₀₂₄,
      PentagonOver ω₀₁₂₃ ω₀₁₂₄ ω₀₁₃₄ ω₀₂₃₄ ω₁₂₃₄ := by
  have hid {a b : 𝒯.Obj} (f : 𝒯.Hom a b) : Bicategory.IsEquivalence (𝟙 f) := .id _
  obtain ⟨n, hn⟩ := exists_compTri
    (compTri (tensorTri χ₀₃₄ (assocTri 𝒯.associator ω₀₁₂₃ (𝟙 f₀₁) (𝟙 f₁₂) (𝟙 f₂₃)) (λ_ (𝟙 f₃₄)))
      (compTri (assocTri 𝒯.associator ω₀₁₃₄ (𝟙 f₀₁) (compHom 𝒯.comp (𝟙 f₁₂) (𝟙 f₂₃) ≫ χ₁₂₃)
          (𝟙 f₃₄))
        (tensorTri χ₀₁₄ (λ_ (𝟙 f₀₁)) (assocTri 𝒯.associator ω₁₂₃₄ (𝟙 f₁₂) (𝟙 f₂₃) (𝟙 f₃₄)))))
    (assocTri 𝒯.associator ω₀₁₂₄ (𝟙 f₀₁) (𝟙 f₁₂) (compHom 𝒯.comp (𝟙 f₂₃) (𝟙 f₃₄) ≫ χ₂₃₄))
    (𝒯.pentagonator f₀₁ f₁₂ f₂₃ f₃₄)
  obtain ⟨ω, rfl⟩ := exists_assocTri_eq (isEquivalence_end hχ (hid f₀₁) (hid f₁₂)) (hid f₂₃)
    (hid f₃₄) n
  exact ⟨ω, PentagonAt.over hn (hid _) (hid _) (hid _) (hid _)⟩

end RefinedNotions.SegalForm
