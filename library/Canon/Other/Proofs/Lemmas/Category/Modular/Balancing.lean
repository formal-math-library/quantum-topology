import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple

/-!
# Balancing: twists, dimensions and the S-matrix

The trace of the twist, the formula for the S-matrix through twists and multiplicities, and the
invariance of twists under isomorphism and duality.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Twist

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

lemma twist_eq_smul (X : C) [HasScalarEnd_o k X] :
    (RibbonCategory.twist X).hom = twistScalar k X • 𝟙 X :=
  (endScalar_smul_id _).symm

lemma twistScalar_congr {X Y : C} [HasScalarEnd_o k X] [HasScalarEnd_o k Y] (e : X ≅ Y) :
    twistScalar k X = twistScalar k Y := by
  rw [twistScalar, endScalar_eq_iff, ← cancel_mono e.hom,
    ← RibbonCategory.twist_naturality e.hom, twist_eq_smul (k := k) Y]
  simp

lemma twistScalar_ne_zero (X : C) [HasScalarEnd_o k X] : twistScalar k X ≠ 0 := by
  intro h
  have hone : endScalar k (𝟙 X) = 1 := endScalar_id
  rw [← (RibbonCategory.twist X).hom_inv_id, endScalar_comp] at hone
  rw [show endScalar k (RibbonCategory.twist X).hom = 0 from h, zero_mul] at hone
  exact zero_ne_one hone

@[simp]
lemma twistScalar_tensorUnit [HasScalarEnd_o k (𝟙_ C)] : twistScalar k (𝟙_ C) = 1 := by
  rw [twistScalar, RibbonCategory.twist_tensorUnit, Iso.refl_hom, endScalar_id]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] in
lemma rightAdjointMate_smul {X Y : C} [HasRightDual X] [HasRightDual Y] (c : k) (f : X ⟶ Y) :
    (c • f)ᘁ = c • fᘁ := by
  simp [rightAdjointMate]

lemma twistScalar_rightDual (X : C) [HasScalarEnd_o k X] [HasScalarEnd_o k Xᘁ] :
    twistScalar k Xᘁ = twistScalar k X := by
  rw [twistScalar, endScalar_eq_iff, RibbonCategory.twist_rightDual, twist_eq_smul (k := k) X,
    rightAdjointMate_smul, rightAdjointMate_id]

variable [HasScalarEnd_o k (𝟙_ C)]

/-- The trace of the twist of an absolutely simple object. -/
lemma endScalar_catTrace_twist (X : C) [HasScalarEnd_o k X] :
    endScalar k (catTrace (RibbonCategory.twist X).hom) = twistScalar k X * qdim k X := by
  rw [twist_eq_smul (k := k) X, catTrace_eq_smul_qdim]

/-- The trace of the twist of a tensor product of two absolutely simple objects. -/
lemma endScalar_catTrace_twist_tensor (X Y : C) [HasScalarEnd_o k X] [HasScalarEnd_o k Y] :
    endScalar k (catTrace (RibbonCategory.twist (X ⊗ Y)).hom) =
      twistScalar k X * twistScalar k Y * hopfLinkScalar k X Y := by
  have h : (RibbonCategory.twist (X ⊗ Y)).hom =
      (twistScalar k X * twistScalar k Y) • ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [RibbonCategory.twist_tensor, twist_eq_smul (k := k) X, twist_eq_smul (k := k) Y]
    simp [tensorHom_def, smul_smul, mul_comm]
  rw [h, catTrace_smul, endScalar_smul, hopfLinkScalar]

/-- The trace of the twist is additive along a splitting of the identity. -/
lemma endScalar_catTrace_twist_eq_sum {Y : C} {ι : Type*} [Fintype ι] (Z : ι → C)
    (p : ∀ i, Y ⟶ Z i) (s : ∀ i, Z i ⟶ Y) (hsp : ∀ i, s i ≫ p i = 𝟙 (Z i))
    (htot : ∑ i, p i ≫ s i = 𝟙 Y) :
    endScalar k (catTrace (RibbonCategory.twist Y).hom) =
      ∑ i, endScalar k (catTrace (RibbonCategory.twist (Z i)).hom) := by
  conv_lhs => rw [← Category.id_comp (RibbonCategory.twist Y).hom, ← htot]
  rw [Preadditive.sum_comp, catTrace_sum, endScalar_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, catTrace_comp_comm, Category.assoc, ← RibbonCategory.twist_naturality,
    ← Category.assoc, hsp, Category.id_comp]

end Twist

section Fusion

variable [IsAlgClosed k] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [IsFusionCategory k C] [Finite (SimpleClass C)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The trace of the twist of any object, by multiplicities of the simple classes. -/
theorem endScalar_catTrace_twist_eq_sum_multiplicity (Y : C) :
    endScalar k (catTrace (RibbonCategory.twist Y).hom) =
      ∑ s : SimpleClass C,
        (multiplicity k Y s : k) * (twistScalar k s.rep * qdim k s.rep) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct Y
  calc endScalar k (catTrace (RibbonCategory.twist Y).hom)
      = ∑ i, endScalar k (catTrace (RibbonCategory.twist (f i)).hom) :=
        endScalar_catTrace_twist_eq_sum f (fun i => e.hom ≫ biproduct.π f i)
          (fun i => biproduct.ι f i ≫ e.inv) (fun i => by simp)
          (by
            calc ∑ i, (e.hom ≫ biproduct.π f i) ≫ biproduct.ι f i ≫ e.inv
                = e.hom ≫ (∑ i, biproduct.π f i ≫ biproduct.ι f i) ≫ e.inv := by
                  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
              _ = 𝟙 Y := by rw [biproduct.total, Category.id_comp, e.hom_inv_id])
    _ = ∑ i, twistScalar k (SimpleClass.mk (f i)).rep * qdim k (SimpleClass.mk (f i)).rep :=
        Finset.sum_congr rfl fun i _ => by
          have := hf i
          rw [endScalar_catTrace_twist, twistScalar_congr (SimpleClass.rep_mk (f i)).some.symm,
            qdim_congr (SimpleClass.rep_mk (f i)).some.symm]
    _ = _ := by
      rw [← Finset.sum_fiberwise Finset.univ (fun i => SimpleClass.mk (f i))]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [multiplicity_eq_card k e, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- The balancing formula for the S-matrix. -/
theorem twist_mul_twist_mul_hopfLinkScalar (X Y : C) [Simple X] [Simple Y] :
    twistScalar k X * twistScalar k Y * hopfLinkScalar k X Y =
      ∑ W : SimpleClass C,
        (multiplicity k (X ⊗ Y) W : k) * (twistScalar k W.rep * qdim k W.rep) := by
  rw [← endScalar_catTrace_twist_tensor, endScalar_catTrace_twist_eq_sum_multiplicity]

/-- The dimensions of simple objects form an eigenvector of the fusion rules: the multiplicities
of a fixed class in tensor products with a fixed object, weighted by dimensions. -/
theorem sum_qdim_mul_multiplicity (Y : C) (W : SimpleClass C) :
    ∑ X : SimpleClass C, qdim k X.rep * (multiplicity k (X.rep ⊗ Y) W : k) =
      qdim k W.rep * qdim k Y := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  let : ExactPairing Yᘁ Y := BraidedCategory.exactPairing_swap Y Yᘁ
  calc ∑ X : SimpleClass C, qdim k X.rep * (multiplicity k (X.rep ⊗ Y) W : k)
      = ∑ X : SimpleClass C, (multiplicity k (W.rep ⊗ Yᘁ) X : k) * qdim k X.rep := by
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [mul_comm]
        congr 2
        rw [multiplicity_eq_finrank_hom, multiplicity_eq_finrank_hom,
            GrothendieckRing.finrank_hom_comm k X.rep,
          (HomFinrank.tensorRightLinearEquiv k W.rep Yᘁ Y X.rep).finrank_eq]
    _ = qdim k (W.rep ⊗ Yᘁ) := (qdim_eq_sum_multiplicity _).symm
    _ = qdim k W.rep * qdim k Y := by rw [qdim_tensor, qdim_rightDual]

/-- The S-matrix applied to the vector of twisted dimensions gives the Gauss sum. -/
theorem sum_twist_qdim_mul_hopfLinkScalar (Y : C) [Simple Y] :
    (∑ X : SimpleClass C, twistScalar k X.rep * qdim k X.rep * hopfLinkScalar k X.rep Y) =
      (twistScalar k Y)⁻¹ * qdim k Y * gaussSum k C := by
  have hY : twistScalar k Y ≠ 0 := twistScalar_ne_zero Y
  rw [eq_comm, mul_assoc, inv_mul_eq_iff_eq_mul₀ hY, Finset.mul_sum]
  calc qdim k Y * gaussSum k C
      = ∑ W : SimpleClass C, (twistScalar k W.rep * qdim k W.rep) *
          ∑ X : SimpleClass C, qdim k X.rep * (multiplicity k (X.rep ⊗ Y) W : k) := by
        rw [gaussSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [sum_qdim_mul_multiplicity]
        ring
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      calc ∑ W : SimpleClass C, twistScalar k W.rep * qdim k W.rep *
            (qdim k X.rep * (multiplicity k (X.rep ⊗ Y) W : k))
          = qdim k X.rep * ∑ W : SimpleClass C,
              (multiplicity k (X.rep ⊗ Y) W : k) * (twistScalar k W.rep * qdim k W.rep) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun W _ => by ring
        _ = _ := by
            rw [← twist_mul_twist_mul_hopfLinkScalar]
            ring

end Fusion

end Canon
