/-
Nondegenerate roots of integer systems are bounded by a tower of height three.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.RootBound.Elimination
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nondegenerate roots

A root of `n` integer polynomials in `n` variables with invertible Jacobian is isolated. With one
more variable for the inverse of the Jacobian determinant times a further polynomial the system has
a countable zero set, so the roots are bounded, and so are the inverses of the values there of the
further polynomial, by a tower of height three in the numbers of variables and the sizes.

## Main results

* `LowDimensionalTopology.RootBound.norm_le_of_det_ne_zero`
-/

open MvPolynomial Finset Set Filter Topology

noncomputable section

namespace LowDimensionalTopology.RootBound

variable {n : ℕ}

/-- The derivative of the values of a polynomial. -/
theorem hasFDerivAt_aeval (p : MvPolynomial (Fin n) ℤ) (x : Fin n → ℂ) :
    HasFDerivAt (fun z => MvPolynomial.aeval z p)
      (∑ j, MvPolynomial.aeval x (MvPolynomial.pderiv j p) •
        (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ)) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    refine (hasFDerivAt_const (𝕜 := ℂ) (a : ℂ) x).congr_fderiv ?_
    ext v
    simp
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_fderiv ?_
    ext v
    simp [add_mul, sum_add_distrib]
  | mul_X p i hp =>
    have hi : HasFDerivAt (fun z : Fin n → ℂ => z i)
        (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ) x :=
      (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt
    have h := hp.mul hi
    simp only [map_mul, aeval_X]
    refine h.congr_fderiv ?_
    ext v
    simp [pderiv_X, Pi.single_apply, add_mul, sum_add_distrib, apply_ite, Finset.mul_sum,
      mul_assoc]

/-- The roots with invertible Jacobian are countable. -/
theorem countable_nondegenerate (f : Fin n → MvPolynomial (Fin n) ℤ) :
    {x : Fin n → ℂ | (∀ i, MvPolynomial.aeval x (f i) = 0) ∧
      (Matrix.of fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (f i))).det ≠ 0}.Countable
    := by
  set Z := {x : Fin n → ℂ | (∀ i, MvPolynomial.aeval x (f i) = 0) ∧
    (Matrix.of fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (f i))).det ≠ 0}
  have hZ : DiscreteTopology Z := discreteTopology_subtype_iff.2 fun x hx => by
    set A : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (f i))
    set L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.pi fun i =>
      ∑ j, MvPolynomial.aeval x (MvPolynomial.pderiv j (f i)) •
        (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ)
    have hinj : Function.Injective L := by
      have : ⇑L = A.mulVec := by
        funext v i
        simp [L, A, Matrix.mulVec, dotProduct]
      rw [this]
      exact Matrix.mulVec_injective_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hx.2))
    have hL : ∃ C, AntilipschitzWith C L := by
      obtain ⟨C, -, hC⟩ :=
        (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
      exact ⟨C, hC⟩
    have hne := (hasFDerivAt_pi.2 fun i => hasFDerivAt_aeval (f i) x).eventually_ne
      (c := fun _ => (0 : ℂ)) hL
    refine empty_mem_iff_bot.1 ?_
    filter_upwards [inter_mem_inf hne (mem_principal_self Z)] with z hz
    exact hz.1 (funext hz.2.1)
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- The arithmetic of the bound. -/
private theorem arith {n K : ℕ} (hK : 2 ≤ K) :
    2 ≤ (n + K + 1) ^ 3 ∧ n + 1 ≤ (n + K + 1) ^ 3 ∧ K ≤ (n + K + 1) ^ 3 ∧
      1 + (n * K + K) ≤ (n + K + 1) ^ 3 ∧
      n * n + 2 * K * n + K + 1 ≤ (n + K + 1) ^ 3 ∧
      2 ^ (((n + K + 1) ^ 3) ^ (11 ^ (n + 1) + 2)) ≤ Diagram.iteratedExp 3 (8 * (n + K + 1)) := by
  have h1 : (n + K + 1) * 1 ≤ (n + K + 1) * (n + K + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (n + K + 1) ^ 2 ≤ (n + K + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [pow_two] at h2
  refine ⟨by omega, by omega, by omega, by nlinarith, by nlinarith, ?_⟩
  rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set s := n + K + 1
  have hs : s ^ 3 ≤ 2 ^ (3 * s) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 3
  refine (Nat.pow_le_pow_left hs _).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hm : 11 ^ (n + 1) + 2 ≤ 2 ^ (4 * (n + 1) + 1) := by
    rw [pow_succ 2, pow_mul]
    have : 11 ^ (n + 1) ≤ (2 ^ 4) ^ (n + 1) := Nat.pow_le_pow_left (by norm_num) _
    have : 2 ≤ (2 ^ 4) ^ (n + 1) := (by norm_num : 2 ≤ 2 ^ 4).trans (Nat.le_self_pow (by omega) _)
    omega
  have h3 : 3 * s ≤ 2 ^ (s + 2) := by
    rw [pow_add]
    have := (Nat.lt_two_pow_self : s < 2 ^ s)
    omega
  refine (Nat.mul_le_mul h3 hm).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Nondegenerate roots are bounded.** At a root of `n` integer polynomials of degree at most `K`
and size at most `2 ^ K` with invertible Jacobian the coordinates, and the inverse of any such
polynomial that does not vanish there, are at most a tower of height three. -/
theorem norm_le_of_det_ne_zero {K : ℕ} (hK : 2 ≤ K) {f : Fin n → MvPolynomial (Fin n) ℤ}
    (hf : ∀ i, IsSized (f i) K (2 ^ K)) {q : MvPolynomial (Fin n) ℤ} (hq : IsSized q K (2 ^ K))
    {x : Fin n → ℂ} (hx : ∀ i, MvPolynomial.aeval x (f i) = 0)
    (hdet : (Matrix.of fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (f i))).det ≠ 0)
    (hqx : MvPolynomial.aeval x q ≠ 0) :
    (∀ i, ‖x i‖ ≤ Diagram.iteratedExp 3 (8 * (n + K + 1))) ∧
      ‖MvPolynomial.aeval x q‖⁻¹ ≤ Diagram.iteratedExp 3 (8 * (n + K + 1)) := by
  obtain ⟨h2, hJ, hKK, hdeg, hsize, htower⟩ := arith (n := n) hK
  set K' := (n + K + 1) ^ 3
  set det : MvPolynomial (Fin n) ℤ :=
    (Matrix.of fun i j => MvPolynomial.pderiv j (f i)).det
  have hdetev : ∀ z : Fin n → ℂ, MvPolynomial.aeval z det =
      (Matrix.of fun i j => MvPolynomial.aeval z (MvPolynomial.pderiv j (f i))).det := fun z => by
    rw [AlgHom.map_det]
    rfl
  have hdetS : IsSized det (n * K) (2 ^ (n * n + 2 * K * n)) := by
    have h := IsSized.det (A := Matrix.of fun i j => MvPolynomial.pderiv j (f i)) (d := K)
      (S := 2 ^ (2 * K)) fun i j => ((hf i).pderiv j).mono le_rfl (by
        rw [two_mul, pow_add]
        exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    rw [Fintype.card_fin] at h
    refine h.mono le_rfl ?_
    rw [pow_add, ← pow_mul, pow_mul 2 n n]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  set up : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin (n + 1)) ℤ :=
    MvPolynomial.aeval fun i => X i.succ
  have hup : ∀ {p : MvPolynomial (Fin n) ℤ} {d S : ℕ}, IsSized p d S → IsSized (up p) d S :=
    fun {p d S} h => by
      simpa [up] using h.aeval (g := fun i : Fin n => X i.succ) (fun i => IsSized.var i.succ) le_rfl
  have hupev : ∀ (p : MvPolynomial (Fin n) ℤ) (v : Fin (n + 1) → ℂ),
      MvPolynomial.aeval v (up p) = MvPolynomial.aeval (fun i => v i.succ) p := fun p v => by
    rw [← AlgHom.comp_apply (MvPolynomial.aeval v) up]
    congr 1
    exact algHom_ext fun i => by simp [up]
  set g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ :=
    Fin.cons (X 0 * up (det * q) - 1) fun i => up (f i)
  have hg : ∀ t, IsSized (g t) K' (2 ^ K') := Fin.cases (by
    have h := ((IsSized.var (0 : Fin (n + 1))).mul (hup (hdetS.mul hq))).sub
      ((IsSized.one).mono (Nat.zero_le _) le_rfl)
    refine h.mono hdeg ?_
    rw [one_mul, ← pow_add]
    calc 2 ^ (n * n + 2 * K * n + K) + 1 ≤ 2 ^ (n * n + 2 * K * n + K + 1) := by
          rw [pow_succ, mul_two]
          exact Nat.add_le_add_left Nat.one_le_two_pow _
      _ ≤ 2 ^ K' := Nat.pow_le_pow_right (by norm_num) hsize) fun i =>
    (hup (hf i)).mono hKK (Nat.pow_le_pow_right (by norm_num) hKK)
  have hV : {v : Fin (n + 1) → ℂ | ∀ t, MvPolynomial.aeval v (g t) = 0}.Countable := by
    refine ((countable_nondegenerate f).image fun z : Fin n → ℂ =>
      (Fin.cons (MvPolynomial.aeval z (det * q))⁻¹ z : Fin (n + 1) → ℂ)).mono fun v hv => ?_
    have h0 := hv 0
    simp only [g, Fin.cons_zero, map_sub, map_mul, map_one, aeval_X, hupev] at h0
    rw [sub_eq_zero] at h0
    have hne : MvPolynomial.aeval (fun i => v i.succ) det ≠ 0 := fun h => by
      rw [h, zero_mul, mul_zero] at h0
      exact zero_ne_one h0
    refine ⟨fun i => v i.succ, ⟨fun i => ?_, by rwa [← hdetev]⟩, ?_⟩
    · simpa [g, hupev] using hv i.succ
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, map_mul]
        exact inv_eq_of_mul_eq_one_left h0
      · simp
  set y : ℂ := (MvPolynomial.aeval x (det * q))⁻¹
  have hy : MvPolynomial.aeval x (det * q) ≠ 0 := by
    rw [map_mul, hdetev]
    exact mul_ne_zero hdet hqx
  have hzero : ∀ t, MvPolynomial.aeval (Fin.cons y x : Fin (n + 1) → ℂ) (g t) = 0 := by
    refine Fin.cases ?_ fun i => ?_
    · simp only [g, Fin.cons_zero, map_sub, map_one]
      rw [map_mul, aeval_X, hupev, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [inv_mul_cancel₀ hy, sub_self]
    · simpa [g, hupev] using hx i
  have hbound := norm_le_of_countable h2 hJ g hg hV _ hzero
  set B : ℝ := 2 ^ K' ^ 11 ^ (n + 1) with hB
  have hB1 : 1 ≤ B := one_le_pow₀ one_le_two
  have htower' : (2 : ℝ) ^ K' ^ (11 ^ (n + 1) + 2) ≤
      (Diagram.iteratedExp 3 (8 * (n + K + 1)) : ℝ) := by exact_mod_cast htower
  have hBle : B ≤ 2 ^ K' ^ (11 ^ (n + 1) + 2) :=
    pow_le_pow_right₀ one_le_two (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨fun i => (by simpa using hbound i.succ : ‖x i‖ ≤ B).trans (hBle.trans htower'), ?_⟩
  have hyB : ‖y‖ ≤ B := by simpa using hbound 0
  have hxB : ∀ i, ‖x i‖ ≤ B := fun i => by simpa using hbound i.succ
  have hd := hdetS.norm_aeval_le hB1 hxB
  rw [show ‖MvPolynomial.aeval x q‖⁻¹ = ‖y‖ * ‖MvPolynomial.aeval x det‖ by
    have hd0 : MvPolynomial.aeval x det ≠ 0 := by rwa [hdetev]
    simp only [y, map_mul, norm_inv, norm_mul, mul_inv]
    field_simp [norm_ne_zero_iff.2 hd0]]
  refine (mul_le_mul hyB hd (norm_nonneg _) (by positivity)).trans (le_trans ?_ htower')
  push_cast
  rw [hB, ← pow_mul (2 : ℝ), ← pow_add, ← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have hm : K' ≤ K' ^ 11 ^ (n + 1) := Nat.le_self_pow (by positivity) K'
  rw [pow_add K' (11 ^ (n + 1)) 2, pow_two]
  set P := K' ^ 11 ^ (n + 1)
  have : P * (n * K + 2) ≤ P * (K' * K') := Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith

end LowDimensionalTopology.RootBound

end
