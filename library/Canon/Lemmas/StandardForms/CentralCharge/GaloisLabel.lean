import Canon.Lemmas.NumberTheory.AlgebraicAutomorphism
import Canon.Lemmas.TensorCat.HigherGaussSum
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.TwistFiniteOrder
import Canon.StandardForms.CentralCharge

/-!
# The Galois permutation of the labels of a modular category

A field automorphism maps the characters of the fusion rules of a modular category, the
quotients `s i j / s 0 j` for a fixed label `j`, to characters, so it permutes the labels.  The
image of the unit label is the label of the conjugate of the dimensions.

* `StandardForms.CentralCharge.existsUnique_galois_perm`: the permutation exists and is unique;
* `StandardForms.CentralCharge.eq_apply_unit_iff`: its value at the unit label is the only label
  of the conjugate of the dimensions;
* `StandardForms.CentralCharge.isGaloisPermutation_iff`: over `ℂ`, the Galois permutation read
  through an extension of the automorphism to `ℂ`.
-/

universe w v u

namespace StandardForms.CentralCharge

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C] [Fintype (SimpleClass C)]

/-- A field automorphism permutes the characters `i ↦ s i j / s 0 j` of a modular category, in
exactly one way. -/
theorem existsUnique_galois_perm {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (σ : k ≃+* k) :
    ∃! π : Equiv.Perm (SimpleClass C), ∀ i j,
      σ (sMatrix k θ i j / sMatrix k θ (SimpleClass.unit k C) j) =
        sMatrix k θ i (π j) / sMatrix k θ (SimpleClass.unit k C) (π j) := by
  classical
  have hpre := h.1.2.isPremodularData k
  have hdet := h.isUnit_det_sMatrix k
  have hc : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero hdet hpre.hdual hpre.hN1 hpre.hfrob hpre.hcomm hpre.hS
      hpre.hsymm hpre.hone hpre.hSdual hpre.hd hpre.hddual hpre.hd1
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2) two_pos
  have hD0 : D ≠ 0 := fun h0 => hc (by rw [← hD, h0, zero_pow two_ne_zero])
  obtain ⟨π, ε, hε, hS⟩ := hpre.exists_perm_sign_map_div hdet hD σ
  have hε0 : ∀ x, ε x ≠ 0 := fun x => by rcases hε x with e | e <;> rw [e] <;> norm_num
  have key : ∀ i j, σ (sMatrix k θ i j / sMatrix k θ (SimpleClass.unit k C) j) =
      sMatrix k θ i (π j) / sMatrix k θ (SimpleClass.unit k C) (π j) := by
    intro i j
    rw [hpre.hsymm i j, hpre.hsymm (SimpleClass.unit k C) j,
      ← div_div_div_cancel_right₀ hD0, map_div₀, hS, hS,
      mul_div_mul_left _ _ (hε0 j), div_div_div_cancel_right₀ hD0, hpre.hsymm i (π j),
      hpre.hsymm (SimpleClass.unit k C) (π j)]
  exact ⟨π, key, fun π' hπ' =>
    Equiv.ext fun j => h.eq_of_sMatrix_div_eq k fun i => by rw [← hπ' i j, key i j]⟩

/-- The image of the unit label under the Galois permutation is the only label whose character
is the conjugate of the dimensions. -/
theorem eq_apply_unit_iff {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (σ : k ≃+* k)
    {π : Equiv.Perm (SimpleClass C)}
    (hπ : ∀ i j, σ (sMatrix k θ i j / sMatrix k θ (SimpleClass.unit k C) j) =
      sMatrix k θ i (π j) / sMatrix k θ (SimpleClass.unit k C) (π j))
    (c : SimpleClass C) :
    c = π (SimpleClass.unit k C) ↔ ∀ i, σ (ribbonScalarDim k θ i.out) =
      sMatrix k θ i c / sMatrix k θ (SimpleClass.unit k C) c := by
  have hpre := h.1.2.isPremodularData k
  have hu : ∀ i, σ (ribbonScalarDim k θ i.out) =
      sMatrix k θ i (π (SimpleClass.unit k C)) /
        sMatrix k θ (SimpleClass.unit k C) (π (SimpleClass.unit k C)) := fun i => by
    rw [← hπ, hpre.hone, hpre.hone, hpre.hd1, div_one]
  exact ⟨fun e => e ▸ hu, fun hc => h.eq_of_sMatrix_div_eq k fun i => by rw [← hc, ← hu]⟩

/-- The Galois permutation of an automorphism of the algebraic numbers, read through an
automorphism of `ℂ` that extends it, on the S-matrix without the dual. -/
theorem isGaloisPermutation_iff {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D]
    {θ : 𝟭 D ≅ 𝟭 D} (hmod : IsModular ℂ θ) {σ : Gal(algebraicClosure ℚ ℂ/ℚ)} {σ' : ℂ ≃+* ℂ}
    (hσ : ∀ a : algebraicClosure ℚ ℂ, σ' a = σ a) (π : Equiv.Perm (SimpleClass D)) :
    IsGaloisPermutation θ σ π ↔
      ∀ i j, σ' (sMatrix ℂ θ i j / sMatrix ℂ θ (SimpleClass.unit ℂ D) j) =
        sMatrix ℂ θ i (π j) / sMatrix ℂ θ (SimpleClass.unit ℂ D) (π j) := by
  have hS : ∀ i j, dualSMatrix ℂ θ i j = sMatrix ℂ θ (SimpleClass.dual ℂ i) j :=
    fun i j => dualSMatrix_apply_eq_sMatrix ℂ θ i j
  have hsm : ∀ i j, sMatrix ℂ θ i j ∈ algebraicClosure ℚ ℂ := fun i j =>
    mem_algebraicClosure_iff.mpr (hmod.1.isAlgebraic_sMatrix ℂ i j)
  simp only [IsGaloisPermutation, and_iff_right hmod, ← hσ, hS, SimpleClass.dual_unit]
  refine ⟨fun H i j => ?_, fun H i j => ⟨div_mem (hsm _ _) (hsm _ _), H _ j⟩⟩
  obtain ⟨_, h1⟩ := H (SimpleClass.dual ℂ i) j
  simpa only [SimpleClass.dual_dual] using h1

end StandardForms.CentralCharge
