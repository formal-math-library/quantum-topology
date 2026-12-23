import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.ModularExtension.ChargedTruncation.CutAssociator
import Canon.Lemmas.ModularExtension.ChargedTruncation.CutLinear
import Canon.Lemmas.TensorCat.Subcategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Duals in the cut category

* `HigherFusion.Truncation.inCut_rightDual`: the cut category is closed under duals.
* `HigherFusion.Truncation.coevaluation_cut`, `HigherFusion.Truncation.cut_evaluation`: the
  coevaluation and the evaluation absorb the projector.
* `HigherFusion.Truncation.zigzag`, `HigherFusion.Truncation.zigzag'`: with the coevaluation
  rescaled by `λ⁻¹` on `X` the zigzags with the associator rescaled by `λ` on `X` are identities.
-/

universe v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z]
  (T : Truncation Z)

omit [Linear ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] in
/-- A morphism out of the unit object absorbs the projector to `D`. -/
theorem comp_d_of_unit {b : Z} (g : 𝟙_ Z ⟶ b) : g ≫ T.d.app b = g := by
  rw [app_comp, T.d_unit]
  exact Category.id_comp g

omit [Linear ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] in
/-- A morphism out of the unit object absorbs the projector. -/
theorem coevaluation_cut {b : Z} (g : 𝟙_ Z ⟶ b) : g ≫ T.cut.app b = g := by
  have h : T.cut.app (𝟙_ Z) = 𝟙 (𝟙_ Z) := T.inCut_of_inD T.d_unit
  rw [app_comp, h]
  exact Category.id_comp g

omit [Linear ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] in
/-- A morphism to the unit object absorbs the projector. -/
theorem cut_evaluation {b : Z} (g : b ⟶ 𝟙_ Z) : T.cut.app b ≫ g = g := by
  have h : T.cut.app (𝟙_ Z) = 𝟙 (𝟙_ Z) := T.inCut_of_inD T.d_unit
  rw [← app_comp, h]
  exact Category.comp_id g

/-- The projector to `D` as an endomorphism. -/
def projD (a : Z) : a ⟶ a :=
  T.d.app a

/-- The projector to `X` as an endomorphism. -/
def projX (a : Z) : a ⟶ a :=
  T.x.app a

omit [Linear ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] in
/-- The projector to `X` is idempotent. -/
theorem projX_projX (a : Z) : T.projX a ≫ T.projX a = T.projX a :=
  T.x_comp_x a

omit [Linear ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] in
/-- The projector to `D` on a product with the projector to `D` on the second factor. -/
theorem whiskerLeft_projD (a b : Z) :
    a ◁ T.projD b ≫ T.projD (a ⊗ b) = T.projD a ⊗ₘ T.projD b := by
  have h : T.projD b ▷ a ≫ T.projD (b ⊗ a) = T.projD b ⊗ₘ T.projD a := T.whiskerRight_d_comp_d b a
  have hβ : T.projD (a ⊗ b) ≫ (β_ a b).hom = (β_ a b).hom ≫ T.projD (b ⊗ a) :=
    (app_comp T.d (β_ a b).hom).symm
  rw [← cancel_mono (β_ a b).hom, Category.assoc, hβ,
    BraidedCategory.braiding_naturality_right_assoc, h]
  exact (BraidedCategory.braiding_naturality _ _).symm

omit [Linear ℂ Z] [MonoidalLinear ℂ Z] in
/-- A morphism out of the unit object into a product of two objects of the cut category sees the
projector to `X` on either factor alike. -/
theorem unit_x_whiskerRight {a b : Z} (hb : T.inCut b) (g : 𝟙_ Z ⟶ a ⊗ b) :
    g ≫ T.projX a ▷ b = g ≫ (T.projX a ⊗ₘ T.projX b) := by
  have hd : g ≫ (T.projX a ⊗ₘ T.projD b) = 0 := by
    have hxd : T.projX a ≫ T.projD a = 0 := T.x_comp_d a
    calc g ≫ (T.projX a ⊗ₘ T.projD b) = g ≫ (T.projX a ⊗ₘ T.projD b) ≫ T.projD (a ⊗ b) :=
          ((Category.assoc _ _ _).symm.trans
            (T.comp_d_of_unit (g ≫ (T.projX a ⊗ₘ T.projD b)))).symm
      _ = g ≫ T.projX a ▷ b ≫ (a ◁ T.projD b ≫ T.projD (a ⊗ b)) := by
          simp [tensorHom_def]
      _ = 0 := by
          rw [T.whiskerLeft_projD, tensorHom_def, ← comp_whiskerRight_assoc, hxd,
            MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  calc g ≫ T.projX a ▷ b = g ≫ (T.projX a ⊗ₘ (T.projD b + T.projX b)) := by
        rw [show T.projD b + T.projX b = 𝟙 b from hb, tensorHom_id]
    _ = _ := by rw [MonoidalPreadditive.tensor_add, Preadditive.comp_add, hd, zero_add]

omit [Linear ℂ Z] [MonoidalLinear ℂ Z] in
/-- A morphism out of the unit object into a product of two objects of the cut category sees the
projector to `X` on either factor alike. -/
theorem unit_x_whiskerLeft {a b : Z} (ha : T.inCut a) (g : 𝟙_ Z ⟶ a ⊗ b) :
    g ≫ a ◁ T.projX b = g ≫ (T.projX a ⊗ₘ T.projX b) := by
  rw [← cancel_mono (β_ a b).hom, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_naturality,
    ← Category.assoc, ← Category.assoc, T.unit_x_whiskerRight ha]

/-- The scalar `1` on `D` and `c` on `X`. -/
def rescale (c : ℂ) (a : Z) : a ⟶ a :=
  𝟙 a + (c - 1) • T.projX a

omit [Linear ℂ Z] [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] in
/-- The projector to the part of three objects of `X`, in terms of endomorphisms. -/
theorem xTriple_eq (a b e : Z) :
    T.xTriple a b e = (T.projX a ⊗ₘ T.projX b) ⊗ₘ T.projX e :=
  rfl

omit [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] in
/-- Rescaling by a number and by its inverse. -/
theorem rescale_rescale {c c' : ℂ} (h : c * c' = 1) (a : Z) :
    T.rescale c a ≫ T.rescale c' a = 𝟙 a := by
  have hx : T.projX a ≫ T.projX a = T.projX a := T.projX_projX a
  simp only [rescale, Preadditive.comp_add, Preadditive.add_comp, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, hx]
  match_scalars <;> first | ring1 | linear_combination h

variable [RightRigidCategory Z]

/-- The coevaluation of an object, rescaled by `c` on `X`. -/
def cutCoevaluation (c : ℂ) (a : Z) : 𝟙_ Z ⟶ a ⊗ (aᘁ : Z) :=
  η_ a (aᘁ : Z) ≫ T.rescale c a ▷ (aᘁ : Z)

/-- The first zigzag. -/
theorem zigzag {c c' : ℂ} (h : c * c' = 1) {a : Z} (ha' : T.inCut (aᘁ : Z)) :
    T.cutCoevaluation c' a ▷ a ≫ T.twistScalar c a (aᘁ : Z) a ≫ (α_ a (aᘁ : Z) a).hom ≫
      a ◁ ε_ a (aᘁ : Z) = (λ_ a).hom ≫ (ρ_ a).inv := by
  -- the projector to `X` on the three strands is the one on the outer strand
  have hx : η_ a (aᘁ : Z) ▷ a ≫ ((T.projX a ⊗ₘ T.projX (aᘁ : Z)) ⊗ₘ T.projX a) ≫
      (α_ a (aᘁ : Z) a).hom ≫ a ◁ ε_ a (aᘁ : Z) =
        (λ_ a).hom ≫ T.projX a ≫ (ρ_ a).inv := by
    calc _ = (η_ a (aᘁ : Z) ≫ (T.projX a ⊗ₘ T.projX (aᘁ : Z))) ▷ a ≫
          (a ⊗ (aᘁ : Z)) ◁ T.projX a ≫ (α_ a (aᘁ : Z) a).hom ≫ a ◁ ε_ a (aᘁ : Z) := by
          rw [tensorHom_def (T.projX a ⊗ₘ T.projX (aᘁ : Z)), comp_whiskerRight]
          simp
      _ = η_ a (aᘁ : Z) ▷ a ≫ (T.projX a ▷ (aᘁ : Z)) ▷ a ≫ (a ⊗ (aᘁ : Z)) ◁ T.projX a ≫
            (α_ a (aᘁ : Z) a).hom ≫ a ◁ ε_ a (aᘁ : Z) := by
          rw [← T.unit_x_whiskerRight ha', comp_whiskerRight, Category.assoc]
      _ = 𝟙 _ ⊗≫ (η_ a (aᘁ : Z) ▷ a ≫ (a ⊗ (aᘁ : Z)) ◁ T.projX a) ⊗≫
            (T.projX a ▷ ((aᘁ : Z) ⊗ a) ≫ a ◁ ε_ a (aᘁ : Z)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange_assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ Z ◁ T.projX a ⊗≫ (η_ a (aᘁ : Z) ▷ a ⊗≫ a ◁ ε_ a (aᘁ : Z)) ⊗≫
            T.projX a ▷ 𝟙_ Z ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, ← whisker_exchange]; monoidal
      _ = (λ_ a).hom ≫ (T.projX a ≫ T.projX a) ≫ (ρ_ a).inv := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := by rw [T.projX_projX]
  have hz : η_ a (aᘁ : Z) ▷ a ≫ T.twistScalar c a (aᘁ : Z) a ≫ (α_ a (aᘁ : Z) a).hom ≫
      a ◁ ε_ a (aᘁ : Z) = (λ_ a).hom ≫ T.rescale c a ≫ (ρ_ a).inv := by
    simp only [twistScalar, xTriple_eq, rescale, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, hx,
      ExactPairing.evaluation_coevaluation]
  -- the correction moves to the end
  have hc : T.rescale c' a ▷ (aᘁ : Z) ▷ a ≫ T.twistScalar c a (aᘁ : Z) a =
      T.twistScalar c a (aᘁ : Z) a ≫ T.rescale c' a ▷ (aᘁ : Z) ▷ a := by
    have h₁ : T.projX a ▷ (aᘁ : Z) ▷ a ≫
        ((T.projX a ⊗ₘ T.projX (aᘁ : Z)) ⊗ₘ T.projX a) =
          ((T.projX a ⊗ₘ T.projX (aᘁ : Z)) ⊗ₘ T.projX a) ≫ T.projX a ▷ (aᘁ : Z) ▷ a := by
      simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    simp only [twistScalar, xTriple_eq, rescale, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, h₁]
    module
  calc _ = η_ a (aᘁ : Z) ▷ a ≫ (T.rescale c' a ▷ (aᘁ : Z) ▷ a ≫
        T.twistScalar c a (aᘁ : Z) a) ≫ (α_ a (aᘁ : Z) a).hom ≫ a ◁ ε_ a (aᘁ : Z) := by
        simp [cutCoevaluation]
    _ = (η_ a (aᘁ : Z) ▷ a ≫ T.twistScalar c a (aᘁ : Z) a ≫ (α_ a (aᘁ : Z) a).hom ≫
          a ◁ ε_ a (aᘁ : Z)) ≫ T.rescale c' a ▷ 𝟙_ Z := by
        simp only [hc, Category.assoc, whisker_exchange, associator_naturality_left_assoc]
    _ = _ := by
        rw [hz]
        simp only [Category.assoc, ← rightUnitor_inv_naturality, reassoc_of% T.rescale_rescale h]

/-- The second zigzag. -/
theorem zigzag' {c c' : ℂ} (h : c * c' = 1) {a : Z} (ha : T.inCut a) (ha' : T.inCut (aᘁ : Z)) :
    (aᘁ : Z) ◁ T.cutCoevaluation c' a ≫ (α_ (aᘁ : Z) a (aᘁ : Z)).inv ≫
      T.twistScalar c (aᘁ : Z) a (aᘁ : Z) ≫ ε_ a (aᘁ : Z) ▷ (aᘁ : Z) =
        (ρ_ (aᘁ : Z)).hom ≫ (λ_ (aᘁ : Z)).inv := by
  -- the correction may be put on the second factor of the coevaluation
  have hη : T.cutCoevaluation c' a = η_ a (aᘁ : Z) ≫ a ◁ T.rescale c' (aᘁ : Z) := by
    simp only [cutCoevaluation, rescale, MonoidalPreadditive.add_whiskerRight,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Preadditive.comp_add,
      Linear.comp_smul, T.unit_x_whiskerRight ha', T.unit_x_whiskerLeft ha]
  have hx : (aᘁ : Z) ◁ η_ a (aᘁ : Z) ≫ (α_ (aᘁ : Z) a (aᘁ : Z)).inv ≫
      ((T.projX (aᘁ : Z) ⊗ₘ T.projX a) ⊗ₘ T.projX (aᘁ : Z)) ≫ ε_ a (aᘁ : Z) ▷ (aᘁ : Z) =
        (ρ_ (aᘁ : Z)).hom ≫ T.projX (aᘁ : Z) ≫ (λ_ (aᘁ : Z)).inv := by
    calc _ = (aᘁ : Z) ◁ (η_ a (aᘁ : Z) ≫ a ◁ T.projX (aᘁ : Z)) ≫
          (α_ (aᘁ : Z) a (aᘁ : Z)).inv ≫ (T.projX (aᘁ : Z) ▷ a) ▷ (aᘁ : Z) ≫
            ((aᘁ : Z) ⊗ a) ◁ T.projX (aᘁ : Z) ≫ ε_ a (aᘁ : Z) ▷ (aᘁ : Z) := by
          rw [T.unit_x_whiskerLeft ha, ← T.unit_x_whiskerRight ha',
            tensorHom_def (T.projX (aᘁ : Z) ⊗ₘ T.projX a), tensorHom_def' (T.projX (aᘁ : Z))]
          monoidal
      _ = 𝟙 _ ⊗≫ (aᘁ : Z) ◁ η_ a (aᘁ : Z) ⊗≫
            (((aᘁ : Z) ⊗ a) ◁ T.projX (aᘁ : Z) ≫ (T.projX (aᘁ : Z) ▷ a) ▷ (aᘁ : Z)) ⊗≫
              (((aᘁ : Z) ⊗ a) ◁ T.projX (aᘁ : Z) ≫ ε_ a (aᘁ : Z) ▷ (aᘁ : Z)) ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((aᘁ : Z) ◁ η_ a (aᘁ : Z) ≫ T.projX (aᘁ : Z) ▷ (a ⊗ (aᘁ : Z))) ⊗≫
            (((aᘁ : Z) ⊗ a) ◁ (T.projX (aᘁ : Z) ≫ T.projX (aᘁ : Z)) ≫
              ε_ a (aᘁ : Z) ▷ (aᘁ : Z)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange (T.projX (aᘁ : Z) ▷ a) (T.projX (aᘁ : Z))]
          monoidal
      _ = 𝟙 _ ⊗≫ ((aᘁ : Z) ◁ η_ a (aᘁ : Z) ≫ T.projX (aᘁ : Z) ▷ (a ⊗ (aᘁ : Z))) ⊗≫
            (((aᘁ : Z) ⊗ a) ◁ T.projX (aᘁ : Z) ≫ ε_ a (aᘁ : Z) ▷ (aᘁ : Z)) ⊗≫ 𝟙 _ := by
          rw [T.projX_projX]
      _ = 𝟙 _ ⊗≫ T.projX (aᘁ : Z) ▷ 𝟙_ Z ⊗≫ ((aᘁ : Z) ◁ η_ a (aᘁ : Z) ⊗≫
            ε_ a (aᘁ : Z) ▷ (aᘁ : Z)) ⊗≫ 𝟙_ Z ◁ T.projX (aᘁ : Z) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, whisker_exchange]; monoidal
      _ = (ρ_ _).hom ≫ (T.projX (aᘁ : Z) ≫ T.projX (aᘁ : Z)) ≫ (λ_ (aᘁ : Z)).inv := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = _ := by rw [T.projX_projX]
  have hz : (aᘁ : Z) ◁ η_ a (aᘁ : Z) ≫ (α_ (aᘁ : Z) a (aᘁ : Z)).inv ≫
      T.twistScalar c (aᘁ : Z) a (aᘁ : Z) ≫ ε_ a (aᘁ : Z) ▷ (aᘁ : Z) =
        (ρ_ (aᘁ : Z)).hom ≫ T.rescale c (aᘁ : Z) ≫ (λ_ (aᘁ : Z)).inv := by
    simp only [twistScalar, xTriple_eq, rescale, Preadditive.add_comp, Preadditive.comp_add,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, hx,
      ExactPairing.coevaluation_evaluation]
  have hc : ((aᘁ : Z) ⊗ a) ◁ T.rescale c' (aᘁ : Z) ≫ T.twistScalar c (aᘁ : Z) a (aᘁ : Z) =
      T.twistScalar c (aᘁ : Z) a (aᘁ : Z) ≫ ((aᘁ : Z) ⊗ a) ◁ T.rescale c' (aᘁ : Z) := by
    have h₁ : ((aᘁ : Z) ⊗ a) ◁ T.projX (aᘁ : Z) ≫
        ((T.projX (aᘁ : Z) ⊗ₘ T.projX a) ⊗ₘ T.projX (aᘁ : Z)) =
          ((T.projX (aᘁ : Z) ⊗ₘ T.projX a) ⊗ₘ T.projX (aᘁ : Z)) ≫
            ((aᘁ : Z) ⊗ a) ◁ T.projX (aᘁ : Z) := by
      simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    simp only [twistScalar, xTriple_eq, rescale, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, h₁]
    module
  calc _ = (aᘁ : Z) ◁ η_ a (aᘁ : Z) ≫ (α_ (aᘁ : Z) a (aᘁ : Z)).inv ≫
        (((aᘁ : Z) ⊗ a) ◁ T.rescale c' (aᘁ : Z) ≫ T.twistScalar c (aᘁ : Z) a (aᘁ : Z)) ≫
          ε_ a (aᘁ : Z) ▷ (aᘁ : Z) := by
        rw [hη, whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc]
        simp only [Category.assoc]
    _ = ((aᘁ : Z) ◁ η_ a (aᘁ : Z) ≫ (α_ (aᘁ : Z) a (aᘁ : Z)).inv ≫
          T.twistScalar c (aᘁ : Z) a (aᘁ : Z) ≫ ε_ a (aᘁ : Z) ▷ (aᘁ : Z)) ≫
            𝟙_ Z ◁ T.rescale c' (aᘁ : Z) := by
        simp only [hc, Category.assoc, whisker_exchange]
    _ = _ := by
        rw [hz]
        simp only [Category.assoc, ← leftUnitor_inv_naturality, reassoc_of% T.rescale_rescale h]

variable [IsFusion ℂ Z] {f : Z}

omit [MonoidalLinear ℂ Z] in
/-- The cut category is closed under duals. -/
theorem IsCharged.inCut_rightDual (hT : T.IsCharged f) {a : Z} (ha : T.inCut a) :
    T.inCut (aᘁ : Z) := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  obtain ⟨a₀, a₁, i₀, r₀, i₁, r₁, h₀, h₁, htot⟩ := T.exists_parts ha
  have := T.isThickMonoidal_inD
  have hd₀ : T.inCut (a₀ᘁ : Z) := T.inCut_of_inD (IsThickMonoidal.prop_rightDual ℂ T.inD h₀)
  have hd₁ : T.inCut (a₁ᘁ : Z) := T.inCut_of_inX (hT.inX_dual _ h₁)
  have h := congrArg (fun m => rightAdjointMate m) htot
  simp only [rightAdjointMate_add, comp_rightAdjointMate, rightAdjointMate_id] at h
  unfold inCut at hd₀ hd₁ ⊢
  calc T.cut.app (aᘁ : Z) = T.cut.app (aᘁ : Z) ≫ ((i₀ᘁ) ≫ (r₀ᘁ) + (i₁ᘁ) ≫ (r₁ᘁ)) := by
        rw [h]; exact (Category.comp_id _).symm
    _ = (i₀ᘁ) ≫ (r₀ᘁ) + (i₁ᘁ) ≫ (r₁ᘁ) := by
        rw [Preadditive.comp_add, ← reassoc_of% (app_comp T.cut (i₀ᘁ)),
          ← reassoc_of% (app_comp T.cut (i₁ᘁ)), hd₀, hd₁]
        simp
    _ = 𝟙 _ := h

end Truncation

end HigherFusion
