/-
The poles of the currents of a finite-dimensional module over the quantum loop algebra.
-/
import Canon.Lemmas.QuantumGroup.GTL.InversePoles
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.QuantumAffine.FieldRational
import Canon.QuantumGroup.QuantumAffine.DrinfeldTensor
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Poles of the loop currents

On a finite-dimensional module on which `c^{1/2}` is the identity the functions `Ψ_i(z)^{±1}` and
`X^±_i(z)` are rational and regular at `0`: the recurrences of the modes run in both directions, and
`Ψ_i(0) = φ^-_{i,0}` is invertible.

## Main statements

* `QuantumGroup.QuantumAffine.finite_poles_xModeOp`, `finite_poles_phiOp`,
  `finite_poles_phiOp_inv`: finitely many poles, none at `0`.
* `QuantumGroup.QuantumAffine.eventually_disjoint_cycExp_smul`.
-/

noncomputable section

open Polynomial LinearRecurrence Filter Finset
open scoped Pointwise

namespace QuantumGroup.QuantumAffine

/-- The poles of a sequence with a recurrence without the root `0` are finitely many nonzero
numbers. -/
theorem finite_poles_and_zero_notMem {M : Type*} [AddCommGroup M] [Module ℂ M] {a : ℕ → M}
    (h : ∃ g : ℂ[X], g.coeff 0 ≠ 0 ∧ IsGeneratingPoly g a) :
    (RationalSeries.poles a).Finite ∧ (0 : ℂ) ∉ RationalSeries.poles a := by
  obtain ⟨g, hg, hgen⟩ := h
  exact ⟨GTL.finite_poles ⟨g, fun h0 => hg (by simp [h0]), hgen⟩,
    fun h0 => hg ((coeff_zero_eq_eval_zero g).trans (h0 g hgen))⟩

/-- A rotation of a finite set without `0` misses another finite set off a discrete set. -/
theorem eventually_disjoint_cycExp_smul {A B : Set ℂ} (hA : A.Finite) (hA0 : (0 : ℂ) ∉ A)
    (hB : B.Finite) :
    ∀ᶠ s in codiscrete ℂ, Disjoint (Complex.exp (2 * Real.pi * Complex.I * s) • A) B := by
  filter_upwards [GTL.tendsto_cycExp_codiscrete.eventually
    (hA.image2 (fun a b => b / a) hB).compl_mem_codiscrete] with s hs
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ hb
  refine hs ⟨a, ha, _, hb, ?_⟩
  simp [smul_eq_mul, GTL.cycExp, mul_div_assoc, div_self (show a ≠ 0 from fun h => hA0 (h ▸ ha))]

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]
  (hc : ∀ v : V, cHalf C q 1 • v = v) {i : I} (hv : (qPow C q i : ℂ) ^ 4 ≠ 1)
include hc hv

/-- **`X^±_i(z)` has finitely many poles, none at `0`.** -/
theorem finite_poles_xModeOp (s : ℤˣ) :
    (RationalSeries.poles (xModeOp C q V s i)).Finite ∧
      (0 : ℂ) ∉ RationalSeries.poles (xModeOp C q V s i) := by
  obtain ⟨g, hg, hgen⟩ := exists_isGeneratingPoly_x hc hv s 1
  refine finite_poles_and_zero_notMem ⟨g, hg, ?_⟩
  refine Eq.mp (congrArg (IsGeneratingPoly g) (funext fun n => ?_)) (hgen 0)
  simp [xModeOp]

/-- The recurrence of the coefficients of `Ψ_i(z)` at `∞`, with the value at `0`. -/
theorem exists_isGeneratingPoly_phiOp :
    ∃ g : ℂ[X], g.coeff 0 ≠ 0 ∧ IsGeneratingPoly g (fun n => phiOp C q V 1 i (n + 1)) ∧
      GTL.evalSeq (phiOp C q V 1 i) g =
        g.coeff 0 • Algebra.lsmul ℂ ℂ V (k C q (-1) i) := by
  obtain ⟨g, hg, hgen⟩ := exists_isGeneratingPoly_x hc hv 1 1
  set X := Algebra.lsmul ℂ ℂ V (x C q (-1) i 0)
  set d : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  set L := d • (LinearMap.mulRight ℂ X - LinearMap.mulLeft ℂ X) with hL
  set D : ℕ → Module.End ℂ V := fun n => Algebra.lsmul ℂ ℂ V (phi C q (-1) i n)
  have hD : ∀ n, D (n + 1) = 0 := fun n => by
    have : ¬ (0 : ℤ) ≤ ((-1 : ℤˣ) : ℤ) * ((n + 1 : ℕ) : ℤ) := by simp; omega
    simp only [D, phi, freePhi, if_neg this, map_zero]
  have hCD : ∀ r : ℕ, L (Algebra.lsmul ℂ ℂ V (x C q 1 i r)) = phiOp C q V 1 i r - D r := fun r => by
    simp only [hL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, X]
    rw [lsmul_x_commutator_zero hc, smul_smul,
      mul_inv_cancel₀ (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hv).2, one_smul]
    simp [phiOp, D]
  have hC : ∀ r : ℕ, IsGeneratingPoly g fun n => phiOp C q V 1 i (r + n) - D (r + n) := fun r =>
    GTL.isGeneratingPoly_iff.2 fun p => by
      have := GTL.map_evalSeq L
        (fun n : ℕ => Algebra.lsmul ℂ ℂ V (x C q 1 i ((r : ℤ) + ((1 : ℤˣ) : ℤ) * n))) (p * g)
      rw [GTL.isGeneratingPoly_iff.1 (hgen r) p, map_zero] at this
      refine Eq.trans (congrArg (fun a => GTL.evalSeq a (p * g)) (funext fun n => ?_)) this.symm
      simp [← hCD]
  refine ⟨g, hg, ?_, ?_⟩
  · refine Eq.mp (congrArg (IsGeneratingPoly g) (funext fun n => ?_)) (hC 1)
    rw [add_comm 1 n, hD, sub_zero]
  · have h0 := GTL.isGeneratingPoly_iff.1 (hC 0) 1
    rw [one_mul, g.as_sum_range' (g.natDegree + 1) (by omega)] at h0
    rw [show GTL.evalSeq (phiOp C q V 1 i) g = GTL.evalSeq (phiOp C q V 1 i)
      (∑ k ∈ range (g.natDegree + 1), monomial k (g.coeff k))
          by rw [← g.as_sum_range' _ (by omega)]]
    simp only [map_sum, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, GTL.evalSeq_X_pow,
      zero_add, smul_sub, sum_sub_distrib, sub_eq_zero] at h0 ⊢
    rw [h0, sum_range_succ', sum_eq_zero fun k _ => by rw [hD, smul_zero], zero_add]
    simp [D, phi_zero]

/-- **`Ψ_i(z)` has finitely many poles, none at `0`.** -/
theorem finite_poles_phiOp :
    (RationalSeries.poles fun n => phiOp C q V 1 i (n + 1)).Finite ∧
      (0 : ℂ) ∉ RationalSeries.poles fun n => phiOp C q V 1 i (n + 1) := by
  obtain ⟨g, hg, hgen, -⟩ := exists_isGeneratingPoly_phiOp hc hv
  exact finite_poles_and_zero_notMem ⟨g, hg, hgen⟩

/-- **`Ψ_i(z)⁻¹` has finitely many poles, none at `0`.** -/
theorem finite_poles_phiOp_inv :
    let c := fun n => PowerSeries.coeff (n + 1) (PowerSeries.invOfUnit
      (PowerSeries.mk (phiOp C q V 1 i))
      (Units.map (Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) (kUnit C q i)))
    (RationalSeries.poles c).Finite ∧ (0 : ℂ) ∉ RationalSeries.poles c := by
  obtain ⟨g, hg, hgen, hval⟩ := exists_isGeneratingPoly_phiOp hc hv
  obtain ⟨h, -, hh, hh0⟩ := GTL.exists_isGeneratingPoly_invOfUnit (S := phiOp C q V 1 i)
    (Units.map (Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V) (kUnit C q i))
    (by simp [phiOp, phi_zero, kUnit]) (fun a b => commute_lsmul_phi_phi hc 1 1 i i _ _)
    (fun h0 => hg (by simp [h0])) hgen
  refine finite_poles_and_zero_notMem ⟨h, hh0 hg ?_, hh⟩
  rw [hval, Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.2 hg).map (algebraMap ℂ _)).mul
    ((kUnit C q i)⁻¹.isUnit.map (Algebra.lsmul ℂ ℂ V : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V))

end QuantumGroup.QuantumAffine

end
