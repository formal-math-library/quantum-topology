import Canon.TensorCat.Component
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Retract
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Lemmas on component subcategories

Facts about `TensorCat.componentSubcategory` that the construction of the monoidal structure
on a diagonal component rests on: closure under tensor products, the summand of the unit
object belonging to its own component, and the unit isomorphisms `U ⊗ X ≅ X ≅ X ⊗ U`.

Further, Remark 4.3.4 and Exercise 4.3.11 (1) of Etingof–Gelaki–Nikshych–Ostrik: the
components are closed under subobjects, quotients, retracts and all limits that exist, duals
move `C_pq` to `C_qp`, and for a simple summand `V` of the unit object with idempotent `q`
the tensor product of nonzero objects of `C_pq` and `C_qr` with left duals is not zero.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section Basic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of an object of `C_pq` and an object of `C_rs` lies in `C_ps`. -/
theorem componentSubcategory_tensor {p q r s : 𝟙_ C ⟶ 𝟙_ C} {X Y : C}
    (hX : componentSubcategory p q X) (hY : componentSubcategory r s Y) :
    componentSubcategory p s (X ⊗ Y) := by
  constructor
  · rw [whiskerRight_tensor, hX.1]; simp
  · rw [tensor_whiskerLeft, hY.2]; simp

/-- A direct summand `U` of the unit object lies in the diagonal component of its idempotent
`r ≫ i`. -/
theorem componentSubcategory_retract {U : C} (R : Retract U (𝟙_ C)) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) U := by
  have key : ∀ f : 𝟙_ C ⟶ U, (R.r ≫ R.i) ▷ 𝟙_ C ≫ 𝟙_ C ◁ f = 𝟙_ C ◁ f ≫ (R.r ≫ R.i) ▷ U :=
    fun f => (whisker_exchange _ _).symm
  constructor
  · have h₁ : (R.r ≫ R.i) ▷ 𝟙_ C ≫ 𝟙_ C ◁ R.r = 𝟙_ C ◁ R.r := by
      have : (R.r ≫ R.i) ▷ 𝟙_ C = 𝟙_ C ◁ (R.r ≫ R.i) := by
        rw [whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal]
      rw [this, ← MonoidalCategory.whiskerLeft_comp]; simp
    have h₂ := key R.r
    rw [h₁] at h₂
    calc (R.r ≫ R.i) ▷ U = 𝟙_ C ◁ R.i ≫ 𝟙_ C ◁ R.r ≫ (R.r ≫ R.i) ▷ U := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc]; simp
      _ = 𝟙 _ := by rw [← h₂, ← MonoidalCategory.whiskerLeft_comp]; simp
  · have h₁ : R.r ▷ 𝟙_ C ≫ U ◁ (R.r ≫ R.i) = R.r ▷ 𝟙_ C := by
      have : 𝟙_ C ◁ (R.r ≫ R.i) = (R.r ≫ R.i) ▷ 𝟙_ C := by
        rw [whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal]
      rw [← whisker_exchange, this, ← comp_whiskerRight]; simp
    calc U ◁ (R.r ≫ R.i) = R.i ▷ 𝟙_ C ≫ R.r ▷ 𝟙_ C ≫ U ◁ (R.r ≫ R.i) := by
          rw [← comp_whiskerRight_assoc]; simp
      _ = 𝟙 _ := by rw [h₁, ← comp_whiskerRight]; simp

/-- For a direct summand `U` of the unit object with idempotent `p = r ≫ i`, and `X` on which
`p` acts as the identity from the left, `i ▷ X ≫ λ` and `λ⁻¹ ≫ r ▷ X` are inverse
isomorphisms between `U ⊗ X` and `X`. -/
theorem componentSubcategory_leftUnitor_inv_hom {U : C} (R : Retract U (𝟙_ C))
    {q : 𝟙_ C ⟶ 𝟙_ C} {X : C} (hX : componentSubcategory (R.r ≫ R.i) q X) :
    ((λ_ X).inv ≫ R.r ▷ X) ≫ R.i ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  have := hX.1
  rw [comp_whiskerRight] at this
  simp [reassoc_of% this]

/-- The other composite of the maps `i ▷ X ≫ λ` and `λ⁻¹ ≫ r ▷ X` is the identity of
`U ⊗ X`, for every object `X`. -/
theorem componentSubcategory_leftUnitor_hom_inv {U : C} (R : Retract U (𝟙_ C)) (X : C) :
    (R.i ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ R.r ▷ X = 𝟙 (U ⊗ X) := by
  simp [← comp_whiskerRight]

/-- For a direct summand `U` of the unit object with idempotent `p = r ≫ i`, and `X` on which
`p` acts as the identity from the right, `X ◁ i ≫ ρ` and `ρ⁻¹ ≫ X ◁ r` are inverse
isomorphisms between `X ⊗ U` and `X`. -/
theorem componentSubcategory_rightUnitor_inv_hom {U : C} (R : Retract U (𝟙_ C))
    {p : 𝟙_ C ⟶ 𝟙_ C} {X : C} (hX : componentSubcategory p (R.r ≫ R.i) X) :
    ((ρ_ X).inv ≫ X ◁ R.r) ≫ X ◁ R.i ≫ (ρ_ X).hom = 𝟙 X := by
  have := hX.2
  rw [MonoidalCategory.whiskerLeft_comp] at this
  simp [reassoc_of% this]

/-- The other composite of the maps `X ◁ i ≫ ρ` and `ρ⁻¹ ≫ X ◁ r` is the identity of
`X ⊗ U`, for every object `X`. -/
theorem componentSubcategory_rightUnitor_hom_inv {U : C} (R : Retract U (𝟙_ C)) (X : C) :
    (X ◁ R.i ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ R.r = 𝟙 (X ⊗ U) := by
  simp [← MonoidalCategory.whiskerLeft_comp]

end Basic

section Closure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {p q : 𝟙_ C ⟶ 𝟙_ C}

/-- Membership in a component in terms of the two natural endomorphisms of an object induced
by `p` and `q`. -/
theorem componentSubcategory_iff_unitor (X : C) :
    componentSubcategory p q X ↔
      (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X ∧ (ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom = 𝟙 X := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · rw [h₁]; simp
    · rw [h₂]; simp
  · rintro ⟨h₁, h₂⟩
    constructor
    · rw [← cancel_epi (λ_ X).inv, ← cancel_mono (λ_ X).hom]; simpa using h₁
    · rw [← cancel_epi (ρ_ X).inv, ← cancel_mono (ρ_ X).hom]; simpa using h₂

/-- The endomorphism of an object induced by an endomorphism of the unit object acting from
the left is natural. -/
theorem leftUnitor_conj_naturality (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ f = f ≫ (λ_ Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom := by
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]

/-- The endomorphism of an object induced by an endomorphism of the unit object acting from
the right is natural. -/
theorem rightUnitor_conj_naturality (q : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ((ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom) ≫ f = f ≫ (ρ_ Y).inv ≫ Y ◁ q ≫ (ρ_ Y).hom := by
  rw [Category.assoc, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- Acting by an endomorphism of the unit object on the right of `X` or on the left of `Y`
gives the same endomorphism of `X ⊗ Y`. -/
theorem whiskerLeft_leftUnitor_conj (p : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    X ◁ ((λ_ Y).inv ≫ p ▷ Y ≫ (λ_ Y).hom) = ((ρ_ X).inv ≫ X ◁ p ≫ (ρ_ X).hom) ▷ Y := by
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  monoidal

/-- A component is closed under subobjects. -/
theorem componentSubcategory_of_mono {X Y : C} (f : X ⟶ Y) [Mono f]
    (hY : componentSubcategory p q Y) : componentSubcategory p q X := by
  rw [componentSubcategory_iff_unitor] at hY ⊢
  constructor
  · rw [← cancel_mono f, leftUnitor_conj_naturality, hY.1, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono f, rightUnitor_conj_naturality, hY.2, Category.comp_id, Category.id_comp]

/-- A component is closed under quotients. -/
theorem componentSubcategory_of_epi {X Y : C} (f : X ⟶ Y) [Epi f]
    (hX : componentSubcategory p q X) : componentSubcategory p q Y := by
  rw [componentSubcategory_iff_unitor] at hX ⊢
  constructor
  · rw [← cancel_epi f, ← leftUnitor_conj_naturality, hX.1, Category.comp_id, Category.id_comp]
  · rw [← cancel_epi f, ← rightUnitor_conj_naturality, hX.2, Category.comp_id, Category.id_comp]

instance componentSubcategory_isStableUnderRetracts :
    (componentSubcategory p q).IsStableUnderRetracts where
  of_retract R hY :=
    have : Mono R.i := R.splitMono.mono
    componentSubcategory_of_mono R.i hY

instance componentSubcategory_isClosedUnderIsomorphisms :
    (componentSubcategory p q).IsClosedUnderIsomorphisms where
  of_iso e hX := componentSubcategory_of_mono e.inv hX

/-- A component is closed under all limits that exist in the ambient category. -/
instance componentSubcategory_isClosedUnderLimitsOfShape (J : Type*) [Category J] :
    (componentSubcategory p q).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    rw [componentSubcategory_iff_unitor]
    have hd := fun j => (componentSubcategory_iff_unitor _).mp (h.prop_diag_obj j)
    constructor
    · apply h.isLimit.hom_ext
      intro j
      change ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ h.π.app j = 𝟙 X ≫ h.π.app j
      rw [leftUnitor_conj_naturality, (hd j).1, Category.comp_id, Category.id_comp]
    · apply h.isLimit.hom_ext
      intro j
      change ((ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom) ≫ h.π.app j = 𝟙 X ≫ h.π.app j
      rw [rightUnitor_conj_naturality, (hd j).2, Category.comp_id, Category.id_comp]

instance componentSubcategory_isClosedUnderFiniteProducts :
    (componentSubcategory p q).IsClosedUnderFiniteProducts where

/-- In an exact pairing `(X, Y)` (so `Y` is a right dual of `X`), if `X` lies in `C_pq` then
`Y` lies in `C_qp`. -/
theorem componentSubcategory_of_exactPairing_left (X Y : C) [ExactPairing X Y]
    (h : componentSubcategory p q X) : componentSubcategory q p Y := by
  rw [componentSubcategory_iff_unitor] at h ⊢
  have zig : (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
    rw [ExactPairing.coevaluation_evaluation_assoc]; simp
  constructor
  · have key : X ◁ ((λ_ Y).inv ≫ q ▷ Y ≫ (λ_ Y).hom) = 𝟙 _ := by
      rw [whiskerLeft_leftUnitor_conj, h.2, id_whiskerRight]
    generalize (λ_ Y).inv ≫ q ▷ Y ≫ (λ_ Y).hom = l at key ⊢
    calc l = ((ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) ≫ l := by
          rw [zig, Category.id_comp]
      _ = (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ Y ◁ (X ◁ l) ≫ (α_ Y X Y).inv ≫
            ε_ X Y ▷ Y ≫ (λ_ Y).hom := by
          simp only [Category.assoc]
          rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
            ← associator_inv_naturality_right_assoc]
      _ = 𝟙 Y := by rw [key, MonoidalCategory.whiskerLeft_id, Category.id_comp, zig]
  · have key : ((ρ_ Y).inv ≫ Y ◁ p ≫ (ρ_ Y).hom) ▷ X = 𝟙 _ := by
      rw [← whiskerLeft_leftUnitor_conj, h.1, MonoidalCategory.whiskerLeft_id]
    generalize (ρ_ Y).inv ≫ Y ◁ p ≫ (ρ_ Y).hom = r at key ⊢
    calc r = r ≫ ((ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) := by
          rw [zig, Category.comp_id]
      _ = (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ (r ▷ X) ▷ Y ≫
            ε_ X Y ▷ Y ≫ (λ_ Y).hom := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left_assoc]
      _ = 𝟙 Y := by rw [key, id_whiskerRight, Category.id_comp, zig]

/-- In an exact pairing `(X, Y)` (so `X` is a left dual of `Y`), if `Y` lies in `C_pq` then
`X` lies in `C_qp`. -/
theorem componentSubcategory_of_exactPairing_right (X Y : C) [ExactPairing X Y]
    (h : componentSubcategory p q Y) : componentSubcategory q p X := by
  rw [componentSubcategory_iff_unitor] at h ⊢
  have zag : (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by
    rw [ExactPairing.evaluation_coevaluation_assoc]; simp
  constructor
  · have key : Y ◁ ((λ_ X).inv ≫ q ▷ X ≫ (λ_ X).hom) = 𝟙 _ := by
      rw [whiskerLeft_leftUnitor_conj, h.2, id_whiskerRight]
    generalize (λ_ X).inv ≫ q ▷ X ≫ (λ_ X).hom = l at key ⊢
    calc l = l ≫ ((λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) := by
          rw [zag, Category.comp_id]
      _ = (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (Y ◁ l) ≫
            X ◁ ε_ X Y ≫ (ρ_ X).hom := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc]
      _ = 𝟙 X := by rw [key, MonoidalCategory.whiskerLeft_id, Category.id_comp, zag]
  · have key : ((ρ_ X).inv ≫ X ◁ p ≫ (ρ_ X).hom) ▷ Y = 𝟙 _ := by
      rw [← whiskerLeft_leftUnitor_conj, h.1, MonoidalCategory.whiskerLeft_id]
    generalize (ρ_ X).inv ≫ X ◁ p ≫ (ρ_ X).hom = r at key ⊢
    calc r = ((λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) ≫ r := by
          rw [zag, Category.id_comp]
      _ = (λ_ X).inv ≫ η_ X Y ▷ X ≫ (r ▷ Y) ▷ X ≫ (α_ X Y X).hom ≫
            X ◁ ε_ X Y ≫ (ρ_ X).hom := by
          simp only [Category.assoc]
          rw [← rightUnitor_naturality, whisker_exchange_assoc,
            associator_naturality_left_assoc]
      _ = 𝟙 X := by rw [key, id_whiskerRight, Category.id_comp, zag]

end Closure

section Nonzero

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasKernels C]

/-- Exercise 4.3.11 (1) of Etingof–Gelaki–Nikshych–Ostrik: for a simple direct summand `V` of
the unit object with idempotent `q`, the tensor product of a nonzero object of `C_pq` and a
nonzero object of `C_qr`, each with a left dual, is not zero. -/
theorem componentSubcategory_tensor_not_isZero {V : C} (R : Retract V (𝟙_ C)) [Simple V]
    {p r : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    (hX : componentSubcategory p (R.r ≫ R.i) X) (hY : componentSubcategory (R.r ≫ R.i) r Y)
    (hX0 : ¬ IsZero X) (hY0 : ¬ IsZero Y) : ¬ IsZero (X ⊗ Y) := by
  intro h0
  -- the coevaluation `𝟙 ⟶ ᘁX ⊗ X` is not zero
  have hη : η_ (ᘁX) X ≠ 0 := by
    intro h
    apply hX0
    rw [IsZero.iff_id_eq_zero]
    have hz := ExactPairing.coevaluation_evaluation (ᘁX) X
    rw [h, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at hz
    have : 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
    rw [this, ← hz, zero_comp, comp_zero]
  -- it factors through the summand `V`
  have hWX : componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) ((ᘁX : C) ⊗ X) :=
    componentSubcategory_tensor (componentSubcategory_of_exactPairing_right (ᘁX : C) X hX) hX
  have hfac : R.r ≫ R.i ≫ η_ (ᘁX) X = η_ (ᘁX) X := by
    have h₁ := leftUnitor_conj_naturality (R.r ≫ R.i) (η_ (ᘁX) X)
    rw [((componentSubcategory_iff_unitor _).1 hWX).1, Category.comp_id] at h₁
    have h₂ : (λ_ (𝟙_ C)).inv ≫ (R.r ≫ R.i) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = R.r ≫ R.i := by
      simp [unitors_equal, unitors_inv_equal]
    rw [h₂, Category.assoc] at h₁
    exact h₁
  have hη' : R.i ≫ η_ (ᘁX) X ≠ 0 := by
    intro h
    apply hη
    rw [← hfac, h, comp_zero]
  have hmono : Mono (R.i ≫ η_ (ᘁX) X) := mono_of_nonzero_from_simple hη'
  -- tensoring with `Y` on the right preserves monomorphisms
  have hpres : (tensorRight Y).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (tensorRightAdjunction (ᘁY) Y)
  have hmono' : Mono ((R.i ≫ η_ (ᘁX) X) ▷ Y) := (tensorRight Y).map_mono (R.i ≫ η_ (ᘁX) X)
  -- the target is zero, the source is `Y`
  have hzero : IsZero (((ᘁX : C) ⊗ X) ⊗ Y) := by
    have : IsZero ((ᘁX : C) ⊗ (X ⊗ Y)) := by
      rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, h0.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.whiskerLeft_zero]
    exact this.of_iso (α_ (ᘁX) X Y)
  have hVY : IsZero (V ⊗ Y) := IsZero.of_mono ((R.i ≫ η_ (ᘁX) X) ▷ Y) hzero
  apply hY0
  have e : V ⊗ Y ≅ Y :=
    ⟨R.i ▷ Y ≫ (λ_ Y).hom, (λ_ Y).inv ≫ R.r ▷ Y, componentSubcategory_leftUnitor_hom_inv R Y,
      componentSubcategory_leftUnitor_inv_hom R hY⟩
  exact hVY.of_iso e.symm

end Nonzero

end TensorCat
