import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ArrowPairCoherence

/-!
# Compatibility of comparison cells reflected along 1-morphisms

For homomorphism data into squares and pairs of 2-cells whose pseudofunctor is compatible, the
naturality of each comparison cell along 1-morphisms with left inverses shows that the cell is
compatible as soon as the one at their sources and the squares of `χ` along them are.
-/

universe w v u w₀ v₀ u₀

namespace Canon.ArrowPair

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {B : Type u₀} [Bicategory.{w₀, v₀} B] [SymmetricMonoidalBicategoryData B] {C : Type u}
  [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]
  {F : SymmetricMonoidalHomomorphismData B (ArrowPair C)}
  [hmap₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), IsCompatiblePair (F.map₂ η)]
  [hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), IsCompatiblePair (F.mapComp f g).hom]

/-- A tensor product of 1-morphisms cancels with one of their inverses. -/
abbrev tensorPairCounit {X X' Y Y' : ArrowPair C} {k : X ⟶ X'} {k₀ : X' ⟶ X} {l : Y ⟶ Y'}
    {l₀ : Y' ⟶ Y} (i : k₀ ≫ k ≅ 𝟙 _) (j : l₀ ≫ l ≅ 𝟙 _) :
    tensorHom k₀ l₀ ≫ tensorHom k l ≅ 𝟙 _ :=
  tensorComp k₀ l₀ k l ≪≫ tensorIso i j ≪≫ tensorId _ _

/-- The image of an invertible 2-cell is compatible. -/
instance map₂Iso_hom {a b : B} {f g : a ⟶ b} (η : f ≅ g) :
    IsCompatiblePair (F.toPseudofunctor.map₂Iso η).hom :=
  hmap₂ η.hom

section Nat

variable {a a' b b' a₀ a₀' b₀ b₀' : B} {e : a₀ ⟶ a} {e' : a₀' ⟶ a'} {d : b₀ ⟶ b} {d' : b₀' ⟶ b'}
  {f : a ⟶ a'} {f₀ : a₀ ⟶ a₀'} {g : b ⟶ b'} {g₀ : b₀ ⟶ b₀'}
  {k : F.obj a ⟶ F.obj a₀} {l : F.obj b ⟶ F.obj b₀}

/-- A square of `χ` is compatible when those along the 1-morphisms are. -/
theorem tensorComparisonNat_of_factor (s : BicatSquare f₀ f e e') (t : BicatSquare g₀ g d d')
    (i : k ≫ F.map e ≅ 𝟙 _) (j : l ≫ F.map d ≅ 𝟙 _)
    [IsCompatiblePair (F.tensorComparisonNat e d).hom]
    [IsCompatiblePair (F.tensorComparisonNat e' d').hom]
    [IsCompatiblePair (F.tensorComparisonNat f₀ g₀).hom] :
    IsCompatiblePair (F.tensorComparisonNat f g).hom := by
  have h₁ : IsCompatiblePair (F.tensorComparisonNat (f₀ ≫ e') (g₀ ≫ d')).hom := by
    have e₁ := congrArg Iso.hom (F.tensorComparisonNat_comp f₀ e' g₀ d')
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.prod_hom, Category.assoc, Bicategory.whiskerLeft_comp] at e₁
    have h := (congrArg IsCompatiblePair e₁).mpr inferInstance
    simp only [IsCompatiblePair.comp_left_iff] at h
    exact h
  have h₂ : IsCompatiblePair (F.tensorComparisonNat (e ≫ f) (d ≫ g)).hom := by
    have e₂ := F.tensorComparisonNat_natural s.hom t.hom
    have h := (congrArg IsCompatiblePair e₂).mp inferInstance
    have : IsIso (F.map₂ (tensorHom₂ s.hom t.hom)) :=
      (F.toPseudofunctor.map₂Iso (tensorIso s t)).isIso_hom
    exact (IsCompatiblePair.comp_right_iff _ _).1 h
  have e₃ := congrArg Iso.hom (F.tensorComparisonNat_comp e f d g)
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.prod_hom, Category.assoc, Bicategory.whiskerLeft_comp] at e₃
  have h := (congrArg IsCompatiblePair e₃).mp inferInstance
  have : IsIso (F.map₂ (tensor.mapComp (e ×ₘ d) (f ×ₘ g)).inv) :=
    (F.toPseudofunctor.map₂Iso (tensorComp e d f g)).isIso_hom
  simp only [IsCompatiblePair.comp_left_iff, IsCompatiblePair.comp_right_iff] at h
  exact h.of_whiskerLeft (tensorPairCounit i j)

end Nat

section Cells

variable {a b c a₀ b₀ c₀ : B} (e : a₀ ⟶ a) (d : b₀ ⟶ b) (m : c₀ ⟶ c)
  [hmapId : ∀ a : B, IsCompatiblePair (F.mapId a).hom]
  [hnat : ∀ {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b'),
    IsCompatiblePair (F.tensorComparisonNat f g).hom]
  {k : F.obj a ⟶ F.obj a₀} {l : F.obj b ⟶ F.obj b₀} {n : F.obj c ⟶ F.obj c₀}

omit hmapId in
/-- A cell `ω` is compatible when the one at the sources is. -/
theorem associativityCell_of_factor (i : k ≫ F.map e ≅ 𝟙 _) (j : l ≫ F.map d ≅ 𝟙 _)
    (o : n ≫ F.map m ≅ 𝟙 _) [IsCompatiblePair (F.associativityCell a₀ b₀ c₀).hom] :
    IsCompatiblePair (F.associativityCell a b c).hom := by
  have h' := F.associativityCell_natural e d m
  simp only [BicatSquare.IsCompatible] at h'
  have h := (congrArg IsCompatiblePair h').mpr inferInstance
  exact ((IsCompatiblePair.comp_right_iff _ _).1 h).of_whiskerLeft
    (tensorPairCounit (tensorPairCounit i j) o)

/-- A cell `γ` is compatible when the one at the source is. -/
theorem leftUnitCell_of_factor (i : k ≫ F.map e ≅ 𝟙 _)
    [IsCompatiblePair (F.leftUnitCell a₀).hom] : IsCompatiblePair (F.leftUnitCell a).hom := by
  have h' := F.leftUnitCell_natural e
  simp only [BicatSquare.IsCompatible] at h'
  have h := (congrArg IsCompatiblePair h').mpr inferInstance
  exact ((IsCompatiblePair.comp_right_iff _ _).1 h).of_whiskerLeft
    (tensorPairCounit (λ_ (𝟙 (unit : ArrowPair C))) i)

/-- A cell `δ` is compatible when the one at the source is. -/
theorem rightUnitCell_of_factor (i : k ≫ F.map e ≅ 𝟙 _)
    [IsCompatiblePair (F.rightUnitCell a₀).hom] : IsCompatiblePair (F.rightUnitCell a).hom := by
  have h' := F.rightUnitCell_natural e
  simp only [BicatSquare.IsCompatible] at h'
  have h := (congrArg IsCompatiblePair h').mpr inferInstance
  exact ((IsCompatiblePair.comp_right_iff _ _).1 h).of_whiskerLeft i

omit hmapId in
/-- A cell `u` is compatible when the one at the sources is. -/
theorem braidingCell_of_factor (i : k ≫ F.map e ≅ 𝟙 _) (j : l ≫ F.map d ≅ 𝟙 _)
    [IsCompatiblePair (F.braidingCell a₀ b₀).hom] :
    IsCompatiblePair (F.braidingCell a b).hom := by
  have h' := F.braidingCell_natural e d
  simp only [BicatSquare.IsCompatible] at h'
  have h := (congrArg IsCompatiblePair h').mpr inferInstance
  exact ((IsCompatiblePair.comp_right_iff _ _).1 h).of_whiskerLeft (tensorPairCounit i j)

end Cells

end Canon.ArrowPair
