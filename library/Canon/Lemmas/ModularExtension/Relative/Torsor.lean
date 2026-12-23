import Canon.Lemmas.FurtherTheorems.RelativeProduct.Associativity
import Canon.Lemmas.FurtherTheorems.RelativeProduct.Centre
import Canon.Lemmas.ModularExtension.Finiteness.Classes
import Canon.Lemmas.ModularExtension.Relative.Group
import Canon.Lemmas.ModularExtension.Relative.Product
import Canon.Lemmas.ModularExtension.Relative.ProductExists
import Canon.StandardForms.GaloisSignature

/-!
# The minimal extensions over a symmetric fusion category form a group and torsors

Let `E` be a symmetric fusion category over `ℂ`. The classes of its minimal non-degenerate
extensions form a finite abelian group under the relative product over `E`, and the classes of the
minimal non-degenerate extensions of a braided fusion category `C` with Müger centre `E` are a
torsor for it when there are any (`TensorCat.MinimalExtension.exists_commGroup_minimalMext`).

The relative product is a relation `TensorCat.MinimalExtension.productRel` on classes. Given two of
its three classes, there is exactly one third class; it is symmetric over `E`, and associative.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheorems StandardForms.GaloisSignature

universe v u w u₁

namespace TensorCat

/-- Minimal extensions have the same class exactly when they are equivalent. -/
theorem MinimalMext.mk_eq_iff {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {E₁ E₂ : MinimalExtension B} :
    (Quot.mk _ E₁ : MinimalMext B) = Quot.mk _ E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  have h : Equivalence fun E₁ E₂ : MinimalExtension B => IsEquivalentExtension E₁.ι E₂.ι :=
    ⟨fun _ => .refl _, .symm, .trans⟩
  ⟨fun h' => h.eqvGen_iff.1 (Quot.eqvGen_exact h'), fun h' => Quot.sound h'⟩

variable {E : Type w} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {η : E ⥤ C} [η.Braided]

namespace MinimalExtension

section Facts

variable {E₁ E₁' E₃ E₃' : MinimalExtension C} {E₂ E₂' : MinimalExtension E}

/-- The relative product is well defined. -/
theorem isEquivalentExtension_product
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι))
    (h' : IsRelativeProduct η (𝟭 E) E₁'.ι E₂'.ι E₃'.ι (η ⋙ E₃'.ι))
    (h₁ : IsEquivalentExtension E₁.ι E₁'.ι) (h₂ : IsEquivalentExtension E₂.ι E₂'.ι) :
    IsEquivalentExtension E₃.ι E₃'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension E₃'.isMinimalExtension h' h₁ h₂

/-- Every relative product of minimal extensions is a minimal extension. -/
theorem isMinimalExtension_of_isRelativeProduct {Z : Type u₁} [Category.{v} Z] [Preadditive Z]
    [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] {j : C ⥤ Z} [j.Braided] {l : E ⥤ Z}
    [l.Braided] (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι j l) : IsMinimalExtension j := by
  obtain ⟨hη, -⟩ := id h
  obtain ⟨E₃, h₃⟩ := exists_isRelativeProduct hη E₁ E₂
  obtain ⟨_, _, _, _, _, _, -⟩ := hη
  exact (h.isEquivalentExtension E₃.isMinimalExtension h₃ (.refl _)
    (.refl _)).symm.isMinimalExtension E₃.isMinimalExtension

/-- Division is well defined. -/
theorem isEquivalentExtension_division
    (h : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι))
    (h' : IsRelativeProduct η (𝟭 E) E₁'.ι E₂'.ι E₃'.ι (η ⋙ E₃'.ι))
    (h₁ : IsEquivalentExtension E₁.ι E₁'.ι) (h₃ : IsEquivalentExtension E₃.ι E₃'.ι) :
    IsEquivalentExtension E₂.ι E₂'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h
  exact h.isEquivalentExtension_right E₃.isMinimalExtension h' h₁ h₃

/-- Division is possible. -/
theorem exists_division (hη : IsBraidedFusionOver ℂ η) (E₁ E₃ : MinimalExtension C) :
    ∃ E₂ : MinimalExtension E, IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) := by
  obtain ⟨_, _, _, _, _, _, hη⟩ := hη
  exact IsRelativeProduct.exists_right hη.symm E₁.isMinimalExtension E₃.isMinimalExtension

/-- The relative product is associative. -/
theorem isEquivalentExtension_assoc {E₁ E₁₂ Z Z' : MinimalExtension C}
    {E₂ E₃ E₂₃ : MinimalExtension E}
    (h₁ : IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₁₂.ι (η ⋙ E₁₂.ι))
    (h₂ : IsRelativeProduct η (𝟭 E) E₁₂.ι E₃.ι Z.ι (η ⋙ Z.ι))
    (h₃ : IsRelativeProduct (𝟭 E) (𝟭 E) E₂.ι E₃.ι E₂₃.ι (𝟭 E ⋙ E₂₃.ι))
    (h₄ : IsRelativeProduct η (𝟭 E) E₁.ι E₂₃.ι Z'.ι (η ⋙ Z'.ι)) :
    IsEquivalentExtension Z.ι Z'.ι := by
  obtain ⟨⟨_, _, _, _, _, _, -⟩, -⟩ := id h₁
  obtain ⟨r⟩ := IsMultitensor.rigid (k := ℂ) (C := E)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  exact FurtherTheorems.RelativeProduct.isEquivalentExtension_assoc h₁ h₂ h₃ h₄

end Facts

/-- **The relative product as a relation on classes**: some extensions in the classes `x` and `g`
have a relative product in the class `y`. -/
def productRel (η : E ⥤ C) [η.Braided] (x : MinimalMext C) (g : MinimalMext E)
    (y : MinimalMext C) : Prop :=
  ∃ (E₁ E₃ : MinimalExtension C) (E₂ : MinimalExtension E), Quot.mk _ E₁ = x ∧ Quot.mk _ E₂ = g ∧
    Quot.mk _ E₃ = y ∧ IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι)

section Rel

variable (hη : IsBraidedFusionOver ℂ η)

include hη

/-- A class of extensions of `C` and one of extensions of `E` have exactly one product. -/
theorem existsUnique_productRel (x : MinimalMext C) (g : MinimalMext E) :
    ∃! y, productRel η x g y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction g using Quot.ind with | _ E₂ => ?_
  obtain ⟨E₃, h⟩ := exists_isRelativeProduct hη E₁ E₂
  refine ⟨Quot.mk _ E₃, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, h₂, rfl, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_product h' h (MinimalMext.mk_eq_iff.1 h₁)
    (MinimalMext.mk_eq_iff.1 h₂))

/-- Two classes of extensions of `C` have exactly one quotient. -/
theorem existsUnique_productRel_div (x y : MinimalMext C) :
    ∃! g : MinimalMext E, productRel η x g y := by
  induction x using Quot.ind with | _ E₁ => ?_
  induction y using Quot.ind with | _ E₃ => ?_
  obtain ⟨E₂, h⟩ := exists_division hη E₁ E₃
  refine ⟨Quot.mk _ E₂, ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩, ?_⟩
  rintro _ ⟨E₁', E₃', E₂', h₁, rfl, h₃, h'⟩
  exact MinimalMext.mk_eq_iff.2 (isEquivalentExtension_division h' h
    (MinimalMext.mk_eq_iff.1 h₁) (MinimalMext.mk_eq_iff.1 h₃))

/-- The relative product of classes is associative. -/
theorem productRel_assoc {x y z : MinimalMext C} {g h k : MinimalMext E}
    (h₁ : productRel η x g y) (h₂ : productRel η y h z) (h₃ : productRel (𝟭 E) g h k) :
    productRel η x k z := by
  have hE : IsFusion ℂ E := hη.isFusion_base
  have h0 : IsBraidedFusionOver ℂ (𝟭 E) := isBraidedFusionOver_id E
  induction x using Quot.ind with | _ E₁ => ?_
  induction g using Quot.ind with | _ E₂ => ?_
  induction h using Quot.ind with | _ E₃ => ?_
  obtain ⟨E₁₂, r₁⟩ := exists_isRelativeProduct hη E₁ E₂
  obtain ⟨Z, r₂⟩ := exists_isRelativeProduct hη E₁₂ E₃
  obtain ⟨E₂₃, r₃⟩ := exists_isRelativeProduct h0 E₂ E₃
  obtain ⟨Z', r₄⟩ := exists_isRelativeProduct hη E₁ E₂₃
  obtain rfl := (existsUnique_productRel hη _ _).unique h₁ ⟨E₁, E₁₂, E₂, rfl, rfl, rfl, r₁⟩
  obtain rfl := (existsUnique_productRel hη _ _).unique h₂ ⟨E₁₂, Z, E₃, rfl, rfl, rfl, r₂⟩
  obtain rfl := (existsUnique_productRel h0 _ _).unique h₃ ⟨E₂, E₂₃, E₃, rfl, rfl, rfl, r₃⟩
  exact ⟨E₁, Z', E₂₃, rfl, rfl,
    (MinimalMext.mk_eq_iff.2 (isEquivalentExtension_assoc r₁ r₂ r₃ r₄)).symm, r₄⟩

end Rel

/-- **The minimal extensions of a symmetric fusion category `E` form a finite abelian group** under
the relative product, and those of a braided fusion category with Müger centre `E` are a torsor for
it. -/
theorem exists_commGroup_minimalMext (E : Type w) [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [SymmetricCategory E] [IsFusion ℂ E] :
    ∃ _ : CommGroup (MinimalMext E), Finite (MinimalMext E) ∧
      (∀ E₁ E₂ : MinimalExtension E, ∃ E₃ : MinimalExtension E,
        IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι E₃.ι E₃.ι) ∧
      (∀ (x y : MinimalMext E) (E₁ E₂ E₃ : MinimalExtension E), Quot.mk _ E₁ = x →
        Quot.mk _ E₂ = y → IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι E₃.ι E₃.ι →
          x * y = Quot.mk _ E₃) ∧
      ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [BraidedCategory C] (η : E ⥤ C) [η.Braided], IsBraidedFusionOver ℂ η →
          Nonempty (MinimalExtension C) →
        (∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension E), ∃ E₃ : MinimalExtension C,
          IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι)) ∧
        (∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension E) (Z : Type u) [Category.{v} Z]
            [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] (j : C ⥤ Z)
            [j.Braided], IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι j (η ⋙ j) →
          IsMinimalExtension j) ∧
        ∃ _ : MulAction (MinimalMext E) (MinimalMext C),
          (∀ (g : MinimalMext E) (x : MinimalMext C) (E₁ E₃ : MinimalExtension C)
              (E₂ : MinimalExtension E), Quot.mk _ E₁ = x → Quot.mk _ E₂ = g →
            IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) → g • x = Quot.mk _ E₃) ∧
          ∀ x y : MinimalMext C, ∃! g : MinimalMext E, g • x = y := by
  have h0 : IsBraidedFusionOver ℂ (𝟭 E) := isBraidedFusionOver_id E
  obtain ⟨E₀⟩ := RelativeProduct.nonempty_minimalExtension_of_symmetric E
  have : Nonempty (MinimalMext E) := ⟨Quot.mk _ E₀⟩
  obtain ⟨G, hG⟩ := exists_commGroup_of_relation (r := productRel (𝟭 E))
    (existsUnique_productRel h0) (fun x z => (existsUnique_productRel_div h0 x z).exists) (by
      rintro _ _ _ ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩
      exact ⟨E₂, E₃, E₁, rfl, rfl, rfl, h.symm E₃.isMinimalExtension⟩)
    fun _ _ _ _ _ _ => productRel_assoc h0
  have he (E₃ : MinimalExtension E) : NatTrans.IsMonoidal E₃.ι.leftUnitor.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal E₃.ι.leftUnitor.inv)
  refine ⟨G, finite_minimalMext E, fun E₁ E₂ => ?_, ?_, ?_⟩
  · obtain ⟨E₃, h⟩ := exists_isRelativeProduct h0 E₁ E₂
    exact ⟨E₃, h.of_iso E₃.ι.leftUnitor⟩
  · rintro _ _ E₁ E₂ E₃ rfl rfl h
    exact hG _ _ _ ⟨E₁, E₃, E₂, rfl, rfl, rfl, h.of_iso E₃.ι.leftUnitor.symm⟩
  · intro C _ _ _ _ _ η _ hη _
    have hG' (x y : MinimalMext E) : productRel (𝟭 E) x y (x * y) := by
      obtain ⟨z, hz, -⟩ := existsUnique_productRel h0 x y
      rwa [hG _ _ _ hz]
    obtain ⟨A, hA, hA'⟩ := exists_mulAction_of_relation (r := productRel η)
      (existsUnique_productRel hη) (existsUnique_productRel_div hη)
      fun _ _ _ _ _ h₁ h₂ => productRel_assoc hη h₁ h₂ (hG' _ _)
    refine ⟨exists_isRelativeProduct hη,
      fun _ _ _ _ _ _ _ _ _ _ h => isMinimalExtension_of_isRelativeProduct h, A, ?_, hA'⟩
    rintro _ _ E₁ E₃ E₂ rfl rfl h
    exact hA _ _ _ ⟨E₁, E₃, E₂, rfl, rfl, rfl, h⟩

end MinimalExtension

end TensorCat
