/-
The two loops of the canonical Frobenius algebra in `C ⊠ Cᵒᵖ`.
-/
import Canon.Lemmas.StateSum.OneFour
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.TensorCat.CanonicalFrobenius
import Mathlib.Algebra.BigOperators.Field

/-!
# The loops of the canonical Frobenius algebra

In the Frobenius algebra `⊕ᵢ (S i, op (S i))` of a finite splitting family `S`, with counit and
comultiplication scaled by `μ₀`, the unit followed by the counit is the scalar `μ₀` and the
comultiplication followed by the multiplication is the scalar `μ₀⁻¹ ∑ᵢ dim (S i) ^ 2`.

* `TensorCat.BoxOp.diagonalOne_diagonalCounit`, `diagonalComul_diagonalMul`: the two loops.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Opposite StateSum TensorNetwork
open scoped TensorProduct

attribute [local instance] CategoryTheory.Linear.opLinear
  TensorCat.BoxOp.monoidalPreadditive_op TensorCat.BoxOp.monoidalLinear_op

namespace TensorCat.BoxOp

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (hC : IsSemisimpleSpherical k C) {Γ : Type} [Fintype Γ] {S : Γ → C}
  (hS : IsSplittingFamily k S)

omit [Fintype Γ] in
include hS in
/-- A loop of two Casimir elements at a member counts the morphisms to the middle. -/
theorem casimir_comp_casimir_self (l : Γ) (W : C) :
    casimir hC (S l) W ≫ casimir hC W (S l) =
      ((Module.finrank k (S l ⟶ W) : k) / PivotalCategoryB.scalarDim k (S l) ^ 2) •
        𝟙 (box k (S l)) := by
  obtain ⟨b, b', hb⟩ := exists_dualPair hC (S l) W
  have hd := scalarDim_ne_zero_of_isSimpleObject k hC.1.algebraMap_bijective hC.2.1
    (hS.isSimpleObject l)
  have hloop : ∀ i j, b i ≫ b' j = (scalarTraceForm k (S l) (b i ≫ b' j) *
      (PivotalCategoryB.scalarDim k (S l))⁻¹) • 𝟙 (S l) := fun i j => by
    obtain ⟨x, hx⟩ := (hS.isSimpleObject l).exists_smul_id_eq (b i ≫ b' j)
    rw [← hx, map_smul, scalarTraceForm_id k hC.1.algebraMap_bijective, smul_eq_mul,
      _root_.mul_assoc, mul_inv_cancel₀ hd, _root_.mul_one]
  rw [casimir_eq_sum _ hb, casimir_eq_sum _ (isDualPair_flip hb), Preadditive.sum_comp]
  simp only [Preadditive.comp_sum, pair_comp_pair]
  have hterm : ∀ i j, pair (k := k) (b i ≫ b' j) (b j ≫ b' i) =
      (scalarTraceForm k (S l) (b i ≫ b' j) * scalarTraceForm k (S l) (b j ≫ b' i) /
        PivotalCategoryB.scalarDim k (S l) ^ 2) • 𝟙 (box k (S l)) := fun i j => by
    conv_lhs => rw [hloop i j, hloop j i]
    change LinearProduct.homMk (p := box k (S l)) (q := box k (S l))
      ((_ : k) • 𝟙 (S l)) ((_ : k) • 𝟙 (op (S l))) = _
    rw [LinearProduct.homMk_smul_left, LinearProduct.homMk_smul_right, smul_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    field_simp
  simp only [hterm, ← Finset.sum_smul, ← Finset.sum_div]
  congr 2
  have hsum : ∀ i, ∑ j, scalarTraceForm k (S l) (b i ≫ b' j) *
      scalarTraceForm k (S l) (b j ≫ b' i) = scalarTraceForm k (S l) (b i ≫ b' i) := fun i => by
    have h := congrArg (fun x => scalarTraceForm k (S l) (x ≫ b' i)) (hb.1 (b i))
    simpa [Preadditive.sum_comp, tracePairing_apply] using h
  simp only [hsum]
  exact hb.sum_pairing_eq_finrank

attribute [local instance] Mat_.instMonoidalCategoryStruct_canon
  Mat_.instMonoidalCategory_canon matCompletionLinear

include hS in
/-- The unit followed by the counit is the scalar of the counit. -/
theorem diagonalOne_diagonalCounit (μ₀ : k) :
    diagonalOne hC S ≫ diagonalCounit hC S μ₀ = μ₀ • 𝟙 (𝟙_ (DeligneProduct k C Cᵒᵖ)) := by
  classical
  apply Mat_.hom_ext
  intro z z'
  have hz : z = z' := rfl
  subst hz
  refine (Mat_.comp_apply _ _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (μ₀ • ·) (Mat_.id_apply_self _ z).symm)
  change ∑ r, casimir hC (𝟙_ C) (S r) ≫ (μ₀ • casimir hC (S r) (𝟙_ C)) = μ₀ • 𝟙 (box k (𝟙_ C))
  simp only [Linear.comp_smul, ← Finset.smul_sum]
  refine congrArg (μ₀ • ·) ?_
  rw [Finset.sum_congr rfl fun r _ => ((congrArg (casimir hC (𝟙_ C) (S r) ≫ ·)
    (scalarDim_smul_casimir_to_unit hC hS r).symm).trans (Linear.comp_smul _ _ _ _ _ _))]
  rw [sum_smul_casimir_comp hC hS]
  have h1 := scalarDim_smul_casimir_self hC (X := 𝟙_ C) hC.1.algebraMap_bijective
  rwa [PivotalCategoryB.scalarDim_unit k hC.1.algebraMap_bijective, one_smul] at h1

include hS in
/-- The comultiplication followed by the multiplication is the sum of the squared dimensions
divided by the scalar of the counit. -/
theorem diagonalComul_diagonalMul (μ₀ : k) :
    diagonalComul hC S μ₀ ≫ diagonalMul hC S =
      (μ₀⁻¹ * ∑ i, PivotalCategoryB.scalarDim k (S i) ^ 2) • 𝟙 (diagonal k S) := by
  classical
  have := hC.1.finite_hom
  have := hC.1.toIsSpherical
  apply Mat_.hom_ext
  intro (l : Γ) (r : Γ)
  refine (Mat_.comp_apply _ _ _ _).trans ?_
  change ∑ p : Γ × Γ, ((μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l)) •
      casimir hC (S l) (S p.1 ⊗ S p.2) : box k (S l) ⟶ box k (S p.1) ⊗ box k (S p.2)) ≫
    ((PivotalCategoryB.scalarDim k (S p.1) * PivotalCategoryB.scalarDim k (S p.2)) •
      casimir hC (S p.1 ⊗ S p.2) (S r) : box k (S p.1) ⊗ box k (S p.2) ⟶ box k (S r)) =
    (μ₀⁻¹ * ∑ i, PivotalCategoryB.scalarDim k (S i) ^ 2) •
      (𝟙 (diagonal k S) : diagonal k S ⟶ diagonal k S) l r
  by_cases h : l = r
  · subst h
    refine Eq.trans ?_ (congrArg (_ • ·) (Mat_.id_apply_self (diagonal k S) l)).symm
    simp only [Linear.smul_comp, Linear.comp_smul]
    refine (Finset.sum_congr rfl fun (p : Γ × Γ) _ =>
      congrArg (fun z : box k (S l) ⟶ box k (S l) => (_ : k) • (_ : k) • z)
        (casimir_comp_casimir_self hC hS l (S p.1 ⊗ S p.2))).trans ?_
    simp only [smul_smul, ← Finset.sum_smul]
    refine congrArg₂ (· • ·) ?_ rfl
    have hd := scalarDim_ne_zero_of_isSimpleObject k hC.1.algebraMap_bijective hC.2.1
      (hS.isSimpleObject l)
    have hb := fun c => sum_scalarTraceForm_id_mul_finrank k hC.1.algebraMap_bijective hS l c
    simp only [scalarTraceForm_id k hC.1.algebraMap_bijective] at hb
    have hterm : ∀ p : Γ × Γ,
        PivotalCategoryB.scalarDim k (S p.1) * PivotalCategoryB.scalarDim k (S p.2) *
          (μ₀⁻¹ * PivotalCategoryB.scalarDim k (S l) *
            ((Module.finrank k (S l ⟶ S p.1 ⊗ S p.2) : k) /
              PivotalCategoryB.scalarDim k (S l) ^ 2)) =
        μ₀⁻¹ * (PivotalCategoryB.scalarDim k (S l))⁻¹ *
          (PivotalCategoryB.scalarDim k (S p.1) * (PivotalCategoryB.scalarDim k (S p.2) *
            (Module.finrank k (S l ⟶ S p.1 ⊗ S p.2) : k))) := fun p => by
      field_simp
    rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hc : ∀ c, ∑ x, PivotalCategoryB.scalarDim k (S c) *
        (PivotalCategoryB.scalarDim k (S x) * (Module.finrank k (S l ⟶ S c ⊗ S x) : k)) =
        PivotalCategoryB.scalarDim k (S c) ^ 2 * PivotalCategoryB.scalarDim k (S l) := fun c => by
      rw [← Finset.mul_sum, hb]
      ring
    rw [Finset.sum_congr rfl fun c _ => hc c, ← Finset.sum_mul]
    field_simp
  · refine Eq.trans ?_ ((congrArg (_ • ·) (Mat_.id_apply_of_ne (diagonal k S) l r h)).trans
      (smul_zero _)).symm
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [Linear.smul_comp, Linear.comp_smul, casimir, Preadditive.sum_comp,
      Preadditive.comp_sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    erw [pair_comp_pair]
    refine (congrArg (fun f => (_ : k) • (_ : k) • pair (k := k) f _)
      (hS.eq_zero_of_ne h _)).trans ?_
    simp only [pair]
    erw [LinearProduct.homMk_zero_left]
    simp

end TensorCat.BoxOp
