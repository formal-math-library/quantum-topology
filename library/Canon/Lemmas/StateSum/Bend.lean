/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.TraceDual
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Bending morphisms along duality data compatible with a trace

For duality data `D : StateSum.TraceDual tr A A'` the bending maps `D.bendR`, `D.unbendR`,
`D.bendL`, `D.unbendL` are linear, they are inverse to the bending maps of `D.symm`, and, when
the trace is cyclic, they are adjoint for the trace pairings.  Hence they carry dual pairs of
families of morphisms to dual pairs, which is what the symmetry of the state sum under the
exchange of two neighbouring vertices needs.  The two objects have the same dimension.
-/

open CategoryTheory MonoidalCategory TensorNetwork

universe u u₁ v₁

namespace StateSum

namespace TraceDual

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {A A' : C}
  (D : TraceDual tr A A')

/-- The exact pairing `(η, ε)` of `A` with `A'` carried by duality data. -/
abbrev exactPairing : ExactPairing A A' where
  coevaluation' := D.η
  evaluation' := D.ε
  coevaluation_evaluation' := D.zig
  evaluation_coevaluation' := D.zag

section Inverse

/-- Bending the last factor of the source and back, with the exchanged data, is the identity. -/
theorem symm_bendR_unbendR {P Q : C} (y : Q ⊗ A' ⟶ P) : D.symm.bendR (D.unbendR y) = y :=
  letI : ExactPairing A' A := D.symm.exactPairing
  (tensorRightHomEquiv Q A' A P).left_inv y

/-- Bending the last factor of the target with the exchanged data and back is the identity. -/
theorem unbendR_symm_bendR {P Q : C} (x : P ⟶ Q ⊗ A) : D.unbendR (D.symm.bendR x) = x :=
  letI : ExactPairing A' A := D.symm.exactPairing
  (tensorRightHomEquiv P A' A Q).right_inv x

/-- Bending the last factor of the target and back, with the exchanged data, is the identity. -/
theorem symm_unbendR_bendR {P Q : C} (x : P ⟶ Q ⊗ A') : D.symm.unbendR (D.bendR x) = x :=
  D.symm.unbendR_symm_bendR x

/-- Bending the last factor of the source with the exchanged data and back is the identity. -/
theorem bendR_symm_unbendR {P Q : C} (y : Q ⊗ A ⟶ P) : D.bendR (D.symm.unbendR y) = y :=
  D.symm.symm_bendR_unbendR y

/-- Bending the first factor of the source and back, with the exchanged data, is the
identity. -/
theorem symm_bendL_unbendL {R Q : C} (y : A' ⊗ Q ⟶ R) : D.symm.bendL (D.unbendL y) = y :=
  letI : ExactPairing A A' := D.exactPairing
  (tensorLeftHomEquiv Q A A' R).left_inv y

/-- Bending the first factor of the target with the exchanged data and back is the identity. -/
theorem unbendL_symm_bendL {R Q : C} (x : R ⟶ A ⊗ Q) : D.unbendL (D.symm.bendL x) = x :=
  letI : ExactPairing A A' := D.exactPairing
  (tensorLeftHomEquiv R A A' Q).right_inv x

/-- Bending the first factor of the target and back, with the exchanged data, is the
identity. -/
theorem symm_unbendL_bendL {R Q : C} (x : R ⟶ A' ⊗ Q) : D.symm.unbendL (D.bendL x) = x :=
  D.symm.unbendL_symm_bendL x

/-- Bending the first factor of the source with the exchanged data and back is the identity. -/
theorem bendL_symm_unbendL {R Q : C} (y : A ⊗ Q ⟶ R) : D.bendL (D.symm.unbendL y) = y :=
  D.symm.symm_bendL_unbendL y

end Inverse

section Linear

variable [MonoidalPreadditive C]

/-- `bendR` is additive. -/
theorem bendR_add {P Q : C} (x y : P ⟶ Q ⊗ A') : D.bendR (x + y) = D.bendR x + D.bendR y := by
  simp [bendR, Preadditive.add_comp]

/-- `unbendR` is additive. -/
theorem unbendR_add {P Q : C} (x y : Q ⊗ A' ⟶ P) :
    D.unbendR (x + y) = D.unbendR x + D.unbendR y := by
  simp [unbendR, Preadditive.comp_add]

/-- `bendL` is additive. -/
theorem bendL_add {R Q : C} (x y : R ⟶ A' ⊗ Q) : D.bendL (x + y) = D.bendL x + D.bendL y := by
  simp [bendL, Preadditive.add_comp]

/-- `unbendL` is additive. -/
theorem unbendL_add {R Q : C} (x y : A' ⊗ Q ⟶ R) :
    D.unbendL (x + y) = D.unbendL x + D.unbendL y := by
  simp [unbendL, Preadditive.comp_add]

variable [MonoidalLinear k C]

/-- `bendR` commutes with scalars. -/
theorem bendR_smul {P Q : C} (c : k) (x : P ⟶ Q ⊗ A') : D.bendR (c • x) = c • D.bendR x := by
  simp [bendR, Linear.smul_comp]

/-- `unbendR` commutes with scalars. -/
theorem unbendR_smul {P Q : C} (c : k) (x : Q ⊗ A' ⟶ P) :
    D.unbendR (c • x) = c • D.unbendR x := by
  simp [unbendR, Linear.comp_smul]

/-- `bendL` commutes with scalars. -/
theorem bendL_smul {R Q : C} (c : k) (x : R ⟶ A' ⊗ Q) : D.bendL (c • x) = c • D.bendL x := by
  simp [bendL, Linear.smul_comp]

/-- `unbendL` commutes with scalars. -/
theorem unbendL_smul {R Q : C} (c : k) (x : A' ⊗ Q ⟶ R) :
    D.unbendL (c • x) = c • D.unbendL x := by
  simp [unbendL, Linear.comp_smul]

/-- `bendR` of a linear combination. -/
theorem bendR_sum_smul {P Q : C} {ι : Type*} (s : Finset ι) (c : ι → k) (x : ι → (P ⟶ Q ⊗ A')) :
    D.bendR (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • D.bendR (x i) := by
  have h := map_sum ((IsLinearMap.mk D.bendR_add D.bendR_smul).mk' _) (fun i => c i • x i) s
  simp only [IsLinearMap.mk'_apply, D.bendR_smul] at h
  exact h

/-- `unbendR` of a linear combination. -/
theorem unbendR_sum_smul {P Q : C} {ι : Type*} (s : Finset ι) (c : ι → k)
    (x : ι → (Q ⊗ A' ⟶ P)) :
    D.unbendR (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • D.unbendR (x i) := by
  have h := map_sum ((IsLinearMap.mk D.unbendR_add D.unbendR_smul).mk' _) (fun i => c i • x i) s
  simp only [IsLinearMap.mk'_apply, D.unbendR_smul] at h
  exact h

/-- `bendL` of a linear combination. -/
theorem bendL_sum_smul {R Q : C} {ι : Type*} (s : Finset ι) (c : ι → k) (x : ι → (R ⟶ A' ⊗ Q)) :
    D.bendL (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • D.bendL (x i) := by
  have h := map_sum ((IsLinearMap.mk D.bendL_add D.bendL_smul).mk' _) (fun i => c i • x i) s
  simp only [IsLinearMap.mk'_apply, D.bendL_smul] at h
  exact h

/-- `unbendL` of a linear combination. -/
theorem unbendL_sum_smul {R Q : C} {ι : Type*} (s : Finset ι) (c : ι → k)
    (x : ι → (A' ⊗ Q ⟶ R)) :
    D.unbendL (∑ i ∈ s, c i • x i) = ∑ i ∈ s, c i • D.unbendL (x i) := by
  have h := map_sum ((IsLinearMap.mk D.unbendL_add D.unbendL_smul).mk' _) (fun i => c i • x i) s
  simp only [IsLinearMap.mk'_apply, D.unbendL_smul] at h
  exact h

end Linear

section Adjoint

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
include hcyc

/-- For a cyclic trace, `bendR` is adjoint to `bendR` of the exchanged data. -/
theorem tr_comp_bendR {P Q : C} (x : Q ⟶ P ⊗ A) (x' : P ⟶ Q ⊗ A') :
    tr Q (x ≫ D.bendR x') = tr P (x' ≫ D.symm.bendR x) := by
  rw [hcyc, ← D.trace_right]
  congr 1
  conv_rhs => rw [← D.symm_unbendR_bendR x']
  simp [unbendR, bendR, symm]

/-- For a cyclic trace, `unbendR` is adjoint to `unbendR` of the exchanged data. -/
theorem tr_unbendR_comp {P Q : C} (y' : Q ⊗ A' ⟶ P) (y : P ⊗ A ⟶ Q) :
    tr Q (D.unbendR y' ≫ y) = tr P (D.symm.unbendR y ≫ y') := by
  have h := D.tr_comp_bendR hcyc (D.unbendR y') (D.symm.unbendR y)
  rwa [D.bendR_symm_unbendR, D.symm_bendR_unbendR] at h

/-- For a cyclic trace, `bendL` is adjoint to `bendL` of the exchanged data. -/
theorem tr_comp_bendL {R Q : C} (x : Q ⟶ A ⊗ R) (x' : R ⟶ A' ⊗ Q) :
    tr Q (x ≫ D.bendL x') = tr R (x' ≫ D.symm.bendL x) := by
  rw [hcyc, ← D.trace_left]
  congr 1
  conv_rhs => rw [← D.symm_unbendL_bendL x']
  simp [unbendL, bendL, symm]

/-- For a cyclic trace, `unbendL` is adjoint to `unbendL` of the exchanged data. -/
theorem tr_unbendL_comp {R Q : C} (y' : A' ⊗ Q ⟶ R) (y : A ⊗ R ⟶ Q) :
    tr Q (D.unbendL y' ≫ y) = tr R (D.symm.unbendL y ≫ y') := by
  have h := D.tr_comp_bendL hcyc (D.unbendL y') (D.symm.unbendL y)
  rwa [D.bendL_symm_unbendL, D.symm_bendL_unbendL] at h

include D in
/-- The two objects of duality data for a cyclic trace have the same dimension. -/
theorem tr_id_eq : tr A' (𝟙 A') = tr A (𝟙 A) := by
  have h1 := D.trace_right (𝟙_ C) (𝟙 _)
  have h2 := D.trace_left' (𝟙_ C) (𝟙 _)
  have e1 : tr (𝟙_ C ⊗ A) (𝟙 _) = tr A (𝟙 A) := by
    rw [← (λ_ A).hom_inv_id, hcyc, Iso.inv_hom_id]
  have e2 : tr (A' ⊗ 𝟙_ C) (𝟙 _) = tr A' (𝟙 A') := by
    rw [← (ρ_ A').hom_inv_id, hcyc, Iso.inv_hom_id]
  rw [← e1, ← e2, ← h1, ← h2]
  congr 1
  have l : (λ_ (𝟙_ C)).inv ≫ D.η ▷ 𝟙_ C ≫ (α_ A A' (𝟙_ C)).hom ≫ A ◁ 𝟙 (A' ⊗ 𝟙_ C) ≫
      (α_ A A' (𝟙_ C)).inv ≫ D.ε' ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = D.η ≫ D.ε' := by
    simp only [whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
    rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  have r : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ D.η ≫ (α_ (𝟙_ C) A A').inv ≫ 𝟙 (𝟙_ C ⊗ A) ▷ A' ≫
      (α_ (𝟙_ C) A A').hom ≫ 𝟙_ C ◁ D.ε' ≫ (ρ_ (𝟙_ C)).hom = D.η ≫ D.ε' := by
    simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  rw [l, r]

variable [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type*} [Fintype ι]

/-- Bending the last tensor factor carries a dual pair of families for the trace pairing of
`P` with `Q ⊗ A'` to a dual pair for the trace pairing of `Q` with `P ⊗ A`. -/
theorem isDualPair_unbendR_bendR {P Q : C} {b : ι → (P ⟶ Q ⊗ A')} {b' : ι → (Q ⊗ A' ⟶ P)}
    (h : IsDualPair (tracePairing tr P (Q ⊗ A')) b b') :
    IsDualPair (tracePairing tr Q (P ⊗ A)) (fun i => D.unbendR (b' i))
      (fun i => D.bendR (b i)) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · simp only [tracePairing_apply, D.tr_comp_bendR hcyc]
    rw [← D.unbendR_sum_smul]
    have := h.2 (D.symm.bendR x)
    simp only [tracePairing_apply] at this
    rw [this, D.unbendR_symm_bendR]
  · simp only [tracePairing_apply, D.tr_unbendR_comp hcyc]
    rw [← D.bendR_sum_smul]
    have := h.1 (D.symm.unbendR y)
    simp only [tracePairing_apply] at this
    rw [this, D.bendR_symm_unbendR]

/-- Bending the first tensor factor carries a dual pair of families for the trace pairing of
`R` with `A' ⊗ Q` to a dual pair for the trace pairing of `Q` with `A ⊗ R`. -/
theorem isDualPair_unbendL_bendL {R Q : C} {b : ι → (R ⟶ A' ⊗ Q)} {b' : ι → (A' ⊗ Q ⟶ R)}
    (h : IsDualPair (tracePairing tr R (A' ⊗ Q)) b b') :
    IsDualPair (tracePairing tr Q (A ⊗ R)) (fun i => D.unbendL (b' i))
      (fun i => D.bendL (b i)) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · simp only [tracePairing_apply, D.tr_comp_bendL hcyc]
    rw [← D.unbendL_sum_smul]
    have := h.2 (D.symm.bendL x)
    simp only [tracePairing_apply] at this
    rw [this, D.unbendL_symm_bendL]
  · simp only [tracePairing_apply, D.tr_unbendL_comp hcyc]
    rw [← D.bendL_sum_smul]
    have := h.1 (D.symm.unbendL y)
    simp only [tracePairing_apply] at this
    rw [this, D.bendL_symm_unbendL]

end Adjoint

end TraceDual

end StateSum
