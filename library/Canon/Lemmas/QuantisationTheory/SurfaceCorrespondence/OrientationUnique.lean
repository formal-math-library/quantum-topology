/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.Spinors.Irreducible
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Spinors and characters

A matrix that commutes with Clifford multiplication is a scalar, and a simply connected compact
group of matrices has no character but the trivial one.

## Main results

* `QuantisationTheory.SurfaceCorrespondence.exists_smul_one_of_commute_clifford`: Clifford
  multiplication is irreducible.
* `QuantisationTheory.SurfaceCorrespondence.monoidHom_circle_eq_one`: a power of a simply connected
  compact group of matrices has no non-trivial character.
-/

noncomputable section

open Matrix Module Topology
open KTheory KTheory.ConjugationTwisting

namespace QuantisationTheory.SurfaceCorrespondence

section intertwiner

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ}

/-- The Clifford multiplication of a module of spinors is the standard one in suitable orthonormal
coordinates and a unitary basis. -/
theorem exists_standard_form (S : SpinorModule G V q) :
    ∃ e : V ≃ₗ[ℝ] (Fin (2 * S.m) → ℝ), ∀ v, q v = e v ⬝ᵥ e v := by
  have := S.finiteDimensional
  set N : ℝ := ((2 ^ S.m : ℕ) : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 (Nat.two_pow_pos _)
  let T : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (2 ^ S.m) × Fin (2 ^ S.m)) :=
    { toFun := fun v => WithLp.toLp 2 fun ij => (Real.sqrt N)⁻¹ • S.clifford v ij.1 ij.2
      map_add' := fun v w => by ext ij; simp
      map_smul' := fun r v => by ext ij; simp [mul_left_comm] }
  have hrow : ∀ v i, ∑ j, Complex.normSq (S.clifford v i j) = q v := fun v i => by
    have h := congrFun (congrFun (S.clifford_mul_self v) i) i
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_apply] at h
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    conv_rhs => rw [← congrFun (congrFun (S.clifford_conjTranspose v) j) i]
    rfl
  have hT : ∀ v, ‖T v‖ ^ 2 = q v := fun v => by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    have h : ∀ i j, ‖T v (i, j)‖ ^ 2 = N⁻¹ * Complex.normSq (S.clifford v i j) := fun i j => by
      change ‖(Real.sqrt N)⁻¹ • S.clifford v i j‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hN0.le,
        Complex.normSq_eq_norm_sq]
    simp only [h, ← Finset.mul_sum, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← hN]
    rw [← mul_assoc, inv_mul_cancel₀ hN0.ne', one_mul]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    by_contra hne
    have h := S.form_pos v hne
    rw [← hT, hv] at h
    simp at h
  obtain ⟨e, he⟩ := KTheory.Spinors.exists_coordinates T hinj S.finrank_eq
  exact ⟨e, fun v => ((he v).trans (hT v)).symm⟩

/-- A matrix commuting with the Clifford multiplication of a module of spinors is a scalar. -/
theorem exists_smul_one_of_commute_clifford (S : SpinorModule G V q)
    {X : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ} (hX : ∀ v, Commute X (S.clifford v)) :
    ∃ r : ℂ, X = r • 1 := by
  obtain ⟨e, he⟩ := exists_standard_form S
  obtain ⟨U, hU, hcU⟩ := KTheory.Spinors.exists_unitary_complexGamma
    (S.clifford ∘ₗ e.symm.toLinearMap)
    (fun v => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, S.clifford_mul_self, he,
        LinearEquiv.apply_symm_apply, Complex.coe_smul])
    fun v => S.clifford_conjTranspose _
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hUU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
  obtain ⟨r, hr⟩ := exists_smul_one_of_commute_complexGamma (X := Uᴴ * X * U) fun v => by
    have h : complexGamma S.m v = Uᴴ * S.clifford (e.symm v) * U := by
      rw [mul_assoc, show S.clifford (e.symm v) * U = U * complexGamma S.m v from hcU v,
        ← mul_assoc, hUU, one_mul]
    rw [Commute, SemiconjBy, h]
    calc Uᴴ * X * U * (Uᴴ * S.clifford (e.symm v) * U)
        = Uᴴ * X * (U * Uᴴ) * S.clifford (e.symm v) * U := by simp only [mul_assoc]
      _ = Uᴴ * (S.clifford (e.symm v) * X) * U := by
          rw [hUU', mul_one, mul_assoc Uᴴ X, (hX _).eq]
      _ = Uᴴ * S.clifford (e.symm v) * (U * Uᴴ) * X * U := by
          rw [hUU', mul_one]
          simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  refine ⟨r, ?_⟩
  calc X = U * (Uᴴ * X * U) * Uᴴ := by
        rw [← mul_assoc, ← mul_assoc, hUU', one_mul, mul_assoc, hUU', mul_one]
    _ = r • 1 := by rw [hr, mul_smul_comm, mul_one, smul_mul_assoc, hUU']

end intertwiner

section characters

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] [SimplyConnectedSpace (matrixSubmonoid G)]

open scoped Matrix.Norms.L2Operator in
/-- **A simply connected compact group of matrices has no non-trivial character.** -/
theorem character_eq_one (χ : G →* Circle) (hχ : Continuous χ) : χ = 1 := by
  let ε : G ≃* matrixSubmonoid G :=
    G.toSubmonoid.equivMapOfInjective _ Subtype.val_injective
  have hcε : Continuous ε.toEquiv := Topology.IsInducing.subtypeVal.continuous_iff.2
    (continuous_subtype_val.comp continuous_subtype_val : Continuous fun g : G => toMatrix G g)
  have hsym : Continuous ε.symm := hcε.homeoOfEquivCompactToT2.symm.continuous
  have : CompactSpace (matrixSubmonoid G) := hcε.homeoOfEquivCompactToT2.compactSpace
  have hcl : IsClosed (matrixSubmonoid G : Set (Matrix n n ℂ)) :=
    (isCompact_iff_compactSpace.2 ‹_›).isClosed
  have hinv : ∀ g ∈ matrixSubmonoid G, ∃ h ∈ matrixSubmonoid G, g * h = 1 := fun g hg => by
    obtain ⟨a, ha⟩ := ε.surjective ⟨g, hg⟩
    have h : (⟨g, hg⟩ : matrixSubmonoid G) * ε a⁻¹ = 1 := by
      rw [← ha, ← map_mul, mul_inv_cancel, map_one]
    exact ⟨_, (ε a⁻¹).2, congrArg Subtype.val h⟩
  have := Gauge.locallyPathConnectedSpace hcl hinv
  let f : C(matrixSubmonoid G, Circle) := ⟨fun x => χ (ε.symm x), hχ.comp hsym⟩
  obtain ⟨φ, ⟨hφ1, hφ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 1 0
    (by simp [f])
  have hlift : ∀ x, Circle.exp (φ x) = χ (ε.symm x) := congrFun hφ
  have hadd : ∀ x y, φ (x * y) = φ x + φ y := fun x => congrFun
    (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun y => φ (x * y)) (g₂ := fun y => φ x + φ y)
      (φ.continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.add φ.continuous)
      (funext fun y => by simp [hlift, Circle.exp_add]) 1 (by simp [hφ1]))
  have hpow : ∀ x (k : ℕ), φ (x ^ k) = k * φ x := fun x k => by
    induction k with
    | zero => simp [hφ1]
    | succ k ih => rw [pow_succ, hadd, ih]; push_cast; ring
  obtain ⟨C, hC⟩ := (isCompact_range φ.continuous).isBounded.exists_norm_le
  refine MonoidHom.ext fun g => ?_
  have h0 : φ (ε g) = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_gt (C / |φ (ε g)|)
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hk
    have h := hC _ ⟨ε g ^ k, rfl⟩
    rw [hpow, Real.norm_eq_abs, abs_mul, Nat.abs_cast] at h
    linarith
  simpa [h0] using (hlift (ε g)).symm

/-- A finite power of such a group has none either. -/
theorem monoidHom_circle_eq_one {ι : Type*} [Finite ι] [DecidableEq ι] (χ : (ι → G) →* Circle)
    (hχ : Continuous χ) : χ = 1 := by
  have h : ∀ u, u ∈ χ.ker := fun u => Subgroup.pi_mem_of_mulSingle_mem u fun k => by
    rw [MonoidHom.mem_ker]
    exact DFunLike.congr_fun (character_eq_one (χ.comp (MonoidHom.mulSingle (fun _ : ι => G) k))
      (hχ.comp (continuous_mulSingle (A := fun _ : ι => G) k))) (u k)
  exact MonoidHom.ext fun u => h u

end characters

end QuantisationTheory.SurfaceCorrespondence

end
