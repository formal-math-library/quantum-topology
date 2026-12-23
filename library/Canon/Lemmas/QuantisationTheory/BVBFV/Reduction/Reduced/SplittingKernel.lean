/-
The kernel of a splitting and its fibre integral.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Exponential
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.State

/-!
# Fibre integrals with the state of the reduced space

A splitting along a reduction gives a kernel: the inverse of the differential between the
complement and its differentials.  The contraction tensor of the lines of the splitting is the
tensor of this kernel, hence the fibre integral of the state along these lines is the state of
the reduced space.

## Main definitions

* `QuantisationTheory.BVBFV.Splitting.kernel`: the kernel.

## Main results

* `QuantisationTheory.BVBFV.Splitting.isReducedKernel_kernel`: it is a kernel.
* `QuantisationTheory.BVBFV.Splitting.contractionTensor_line`: the tensor of the lines.
* `QuantisationTheory.BVBFV.Splitting.exists_isFibreIntegral_state`: the fibre integral over them.
* `QuantisationTheory.BVBFV.exists_isFibreIntegral_state_reducedSpace`: every reduction has one.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ}

/-- The sign of the pairing alternates with the number of boundary dimensions. -/
theorem pairingSign_succ_mul (n p : ℕ) : pairingSign n (p + 1) * (-1) ^ n = pairingSign n p := by
  simp only [pairingSign, koszulSign, ← Int.cast_negOnePow_natCast, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  exact ⟨0, by push_cast; ring⟩

/-- The sign of a line among the `B`-fields against one among the `A`-fields. -/
theorem line_sign_false (n p : ℕ) :
    (-1) ^ (p + 1) * actionSign n p = (-1) ^ (n + 1) * pairingSign n (p + 1) := by
  simp only [pairingSign, actionSign, koszulSign, ← Int.cast_negOnePow_natCast, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  obtain ⟨u, hu⟩ := Int.even_mul_succ_self (p : ℤ)
  refine ⟨u - p, ?_⟩
  push_cast
  linear_combination hu

/-- The sign of a line among the `A`-fields against one among the `B`-fields. -/
theorem line_sign_true (n p : ℕ) :
    actionSign n p = (-1) ^ (n + 1) * (-1) ^ (p + 1) * pairingSign n (p + 1) := by
  simp only [pairingSign, actionSign, koszulSign, ← Int.cast_negOnePow_natCast, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff]
  obtain ⟨u, hu⟩ := Int.even_mul_succ_self (p : ℤ)
  refine ⟨u - 2 * p - 1, ?_⟩
  push_cast
  linear_combination hu

namespace Splitting

variable (S : Splitting W W' M)

/-- The kernel of a splitting. -/
def kernel (r r' : W.Res) : ℝ :=
  ∑ u, pairingSign n (S.degree u + 1) *
    (S.basis (Sum.inr (Sum.inl u)) r * S.dual (Sum.inr (Sum.inr u)) r')

/-- The basis and its dual are complete. -/
theorem sum_basis_mul_dual_index (a b : W.Res) :
    ∑ g, S.basis g a * S.dual g b = if a = b then 1 else 0 := by
  conv_rhs => rw [← Pi.single_apply, ← S.basis.sum_repr (Pi.single b (1 : ℝ))]
  simp [dual, Finset.sum_apply, mul_comm]

variable (hM : IsResidualReduction W W' M)
include hM

/-- The pairing with the dual of a differential after the differential. -/
theorem differentialB_dual (u : S.Index) :
    differentialB W (S.dual (Sum.inr (Sum.inr u))) = S.dual (Sum.inr (Sum.inl u)) := by
  have hpair : ∀ g, ∑ b, S.basis g b * differentialB W (S.dual (Sum.inr (Sum.inr u))) b =
      ∑ b, S.basis g b * S.dual (Sum.inr (Sum.inl u)) b := by
    intro g
    have hflip : ∑ b, S.basis g b * differentialB W (S.dual (Sum.inr (Sum.inr u))) b =
        ∑ r, differentialA W (S.basis g) r * S.dual (Sum.inr (Sum.inr u)) r := by
      simp only [differentialA_apply, differentialB_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hflip, S.sum_basis_mul_dual]
    rcases g with t | v | v
    · rw [S.basis_inl, differentialA_image_single hM, if_neg (by simp)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [← Finset.mul_sum, ← S.basis_inl, S.sum_basis_mul_dual, if_neg (by simp), mul_zero]
    · rw [S.differential_basis, S.sum_basis_mul_dual]
      exact if_congr (by simp) rfl rfl
    · have h0 : differentialA W (S.basis (Sum.inr (Sum.inr v))) = 0 := by
        rw [← S.differential_basis]
        funext s
        simp only [differentialA_apply, Finset.sum_mul, mul_assoc, Pi.zero_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun r _ => by
          rw [← Finset.mul_sum, differential_comp W r s, mul_zero]
      rw [h0, if_neg (by simp)]
      simp
  funext b
  have key : ∀ v : W.Res → ℝ, ∑ g, S.dual g b * ∑ x, S.basis g x * v x = v b := fun v => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ => show ∑ g, S.dual g b * (S.basis g x * v x) =
      (∑ g, S.basis g x * S.dual g b) * v x by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by ring]
    simp [S.sum_basis_mul_dual_index]
  rw [← key (differentialB W (S.dual (Sum.inr (Sum.inr u)))), Finset.sum_congr rfl fun g _ => by
    rw [hpair g], key]

/-- **The kernel of a splitting is a kernel of the reduction.** -/
theorem isReducedKernel_kernel : IsReducedKernel W W' M S.kernel := by
  have hb := S.isHomogeneous_basis hM
  have hd := S.isHomogeneous_dual hM
  refine ⟨fun r r' h => ?_, fun a b hab => ?_, fun t a => ?_, fun t b => ?_⟩
  · obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_contra hne
    refine hu ?_
    by_cases hr : W.deg r = S.degree u
    · rw [hd (Sum.inr (Sum.inr u)) r' fun e => hne (by simpa [basisDegree, hr] using e),
        mul_zero, mul_zero]
    · rw [S.homogeneous u r hr, zero_mul, mul_zero]
  · have h₁ : ∑ s, W.differential s a * S.kernel s b =
        ∑ u, pairingSign n (W.deg a) *
          (S.basis (Sum.inr (Sum.inr u)) a * S.dual (Sum.inr (Sum.inr u)) b) := by
      simp only [kernel, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      have e : S.basis (Sum.inr (Sum.inr u)) a =
          ∑ s, S.basis (Sum.inr (Sum.inl u)) s * W.differential s a := by
        rw [← S.differential_basis, differentialA_apply]
      by_cases ha : W.deg a = S.degree u + 1
      · rw [ha, e, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      · have h0 : S.basis (Sum.inr (Sum.inr u)) a = 0 :=
          hb _ a (by simpa [basisDegree] using ha)
        rw [h0, zero_mul, mul_zero, ← zero_mul (pairingSign n (S.degree u + 1) *
          S.dual (Sum.inr (Sum.inr u)) b), ← h0, e, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    have h₂ : (-1) ^ n * ∑ r, S.kernel a r * W.differential b r =
        ∑ u, pairingSign n (W.deg a) *
          (S.basis (Sum.inr (Sum.inl u)) a * S.dual (Sum.inr (Sum.inl u)) b) := by
      simp only [kernel, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← congrFun (S.differentialB_dual hM u) b, differentialB_apply]
      by_cases ha : W.deg a = S.degree u
      · rw [ha, ← pairingSign_succ_mul n (S.degree u)]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      · simp [S.homogeneous u a ha]
    rw [h₁, h₂, ← Finset.sum_add_distrib]
    simp only [← mul_add, ← Finset.mul_sum]
    congr 1
    rw [eq_sub_iff_add_eq, ← S.sum_basis_mul_dual_index a b, Fintype.sum_sum_type,
      Fintype.sum_sum_type, add_comm, Finset.sum_add_distrib]
    simp only [S.basis_inl, show ∀ t, S.dual (Sum.inl t) b = M false t b from
      fun t => S.coord_inl t b]
    ring
  · simp only [kernel, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h := S.sum_basis_mul_dual (Sum.inl t) (Sum.inr (Sum.inr u))
    rw [if_neg (by simp), S.basis_inl] at h
    rw [show (0 : ℝ) = pairingSign n (S.degree u + 1) * S.basis (Sum.inr (Sum.inl u)) a * 0 by ring,
      ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · simp only [kernel, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h := S.sum_dual_mul_basis (Sum.inl t) (Sum.inr (Sum.inl u))
    rw [if_neg (by simp)] at h
    rw [show (0 : ℝ) = pairingSign n (S.degree u + 1) * S.dual (Sum.inr (Sum.inr u)) b * 0 by ring,
      ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show S.dual (Sum.inl t) r = M false t r from S.coord_inl t r]
    ring

variable {ι : Type} [Fintype ι]

/-- The action on two lines. -/
theorem actionValue_line [DecidableEq ι] (l l' : Bool × ι × S.Index) :
    actionValue W (S.line l) (S.line l') =
      if l.1 ≠ l'.1 ∧ l.2 = l'.2 then
        if l.1 then (-1) ^ (S.degree l.2.2 + 1) * actionSign n (S.degree l.2.2)
        else actionSign n (S.degree l.2.2)
      else 0 := by
  have key : ∀ (i j : ι) (u v : S.Index),
      actionValue W (S.line (false, i, u)) (S.line (true, j, v)) =
      if (i, u) = (j, v) then actionSign n (S.degree u) else 0 := fun i j u v => by
    rw [line, line, actionValue_false_true W i j (S.homogeneous v), S.differential_basis,
      S.sum_dual_mul_basis]
    by_cases hu : u = v
    · subst hu
      simp
    · simp [hu]
  obtain ⟨k, i, u⟩ := l
  obtain ⟨k', j, v⟩ := l'
  cases k <;> cases k'
  · rw [line, line, actionValue_same, if_neg (by simp)]
  · rw [key]
    simp
  · have hsym := actionValue_symm W (S.line (true, i, u)) (S.line (false, j, v))
      (c := 1 - (S.degree u : ℤ)) (d := (S.degree v : ℤ) + 1 - 2)
      (fun y hy => componentVector_eq_zero true i (S.homogeneous u) y (by simpa using hy))
      (fun y hy => componentVector_eq_zero false j (S.isHomogeneous_dual hM _) y (by
        simpa [basisDegree] using hy))
    rw [hsym, key]
    by_cases h : (i, u) = (j, v)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hsign : koszulSign ℝ (1 - (S.degree u : ℤ)) ((S.degree u : ℤ) + 1 - 2) =
          (-1) ^ (S.degree u + 1) := by
        simp only [koszulSign, ← Int.cast_negOnePow_natCast]
        congr 2
        rw [Int.negOnePow_eq_iff]
        obtain ⟨w, hw⟩ := Int.even_mul_succ_self (S.degree u : ℤ)
        refine ⟨(S.degree u : ℤ) - 1 - w, ?_⟩
        push_cast
        linear_combination -hw
      simp [hsign]
    · rw [if_neg fun e => h e.symm, if_neg fun e => h e.2, mul_zero]
  · rw [line, line, actionValue_same, if_neg (by simp)]

/-- **The contraction tensor of the lines of a splitting is that of its kernel.** -/
theorem contractionTensor_line
    (hq : (Matrix.of fun r s => actionValue W (S.line (S.lineEquiv (ι := ι) r))
        (S.line (S.lineEquiv s))) *
      (Matrix.of fun r s => actionValue W (S.line (S.lineEquiv (ι := ι) r))
        (S.line (S.lineEquiv s)))ᵀ = 1) :
    contractionTensor (fun r => S.line (S.lineEquiv (ι := ι) r))
        (Matrix.of fun r s => actionValue W (S.line (S.lineEquiv (ι := ι) r))
          (S.line (S.lineEquiv s))) =
      kernelTensor ι W S.kernel := by
  ext y z
  rw [contractionTensor_apply, Matrix.inv_eq_right_inv hq]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [S.lineEquiv.sum_comp fun l => ∑ s, actionValue W (S.line (S.lineEquiv s)) (S.line l) *
      (S.line l y * S.line (S.lineEquiv s) z),
    Finset.sum_congr rfl fun l _ => S.lineEquiv.sum_comp fun l' =>
      actionValue W (S.line l') (S.line l) * (S.line l y * S.line l' z)]
  obtain ⟨k, i, a⟩ := y
  obtain ⟨k', j, b⟩ := z
  simp only [S.actionValue_line hM, Fintype.sum_prod_type, Fintype.sum_bool]
  cases k <;> cases k' <;>
    simp [kernelTensor, line, componentVector_apply, Prod.ext_iff, ite_and, kernel,
      Finset.mul_sum]
  all_goals
    by_cases h : i = j
    swap
    · simp [h, Ne.symm h]
    subst h
    simp only [if_true]
    refine Finset.sum_congr rfl fun u _ => ?_
  · linear_combination
      (S.dual (Sum.inr (Sum.inr u)) a * S.basis (Sum.inr (Sum.inl u)) b) *
        line_sign_false n (S.degree u)
  · by_cases ha : W.deg a = S.degree u
    · rw [ha]
      linear_combination
        (S.basis (Sum.inr (Sum.inl u)) a * S.dual (Sum.inr (Sum.inr u)) b) *
          line_sign_true n (S.degree u)
    · simp [S.homogeneous u a ha]

end Splitting

variable {ι : Type} [Fintype ι]

/-- **The fibre integral of the state over the lines of a splitting** is the state of the reduced
space of its kernel. -/
theorem Splitting.exists_isFibreIntegral_state [hd : DecidableEq ι] {V : Interaction n P.M ι}
    (hV : V.IsUnimodular) (hM : IsResidualReduction W W' M) (S : Splitting W W' M) :
    ∃ κ, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M)
      (Submodule.span ℝ (Set.range (S.line (ι := ι)))) (W.state V)
      ((reducedSpace hM (S.isReducedKernel_kernel hM)).state V) κ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨σ, hdeg, horth, hdual, hspan, hpar, heven, hq, hrad⟩ := S.exists_frame (ι := ι) hM
  have hF := feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V)
  obtain ⟨A, hA⟩ :=
    exists_forall_coeff_feynmanState_eq_zero V W.gaugeData P.orientation P.boundaryOrientation
  obtain ⟨Ψ₀, h, hΨ⟩ := exists_isFibreIntegral_of_frame hM σ hdeg horth hdual hspan hpar heven
    (fun h0 => by
      have h := congrArg Matrix.det hq
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h
      exact zero_ne_one h)
    hrad hF (fun y y' => hA 0 [y, y'] [] (by simp)) fun K l => ⟨_, fun res hres => hA K res l hres⟩
  rw [show (fun r => S.line (S.lineEquiv (ι := ι) r)) = S.line ∘ S.lineEquiv from rfl,
    S.lineEquiv.surjective.range_comp] at h
  suffices he : (reducedSpace hM (S.isReducedKernel_kernel hM)).state V = Ψ₀ from ⟨_, he ▸ h⟩
  funext l
  refine PowerSeries.ext fun k => ?_
  obtain ⟨N, h₁, h₂⟩ :=
    ((eventually_coeff_state_reducedSpace hM (S.isReducedKernel_kernel hM) hV l k).and
      (eventually_coeff_truncatedExpectation hΨ l k)).exists
  rw [h₁, h₂, truncatedExpectation_mul_comap (fun r y => (hdeg r y).1)
    (fun b => twist_exp (twist_residualAction W') b) hF, S.contractionTensor_line hM hq]

/-- **Along every reduction the state has a fibre integral which is the state of a reduced
space.** -/
theorem exists_isFibreIntegral_state_reducedSpace [DecidableEq ι] {V : Interaction n P.M ι}
    (hV : V.IsUnimodular) (hM : IsResidualReduction W W' M) :
    ∃ (K : W.Res → W.Res → ℝ) (hK : IsReducedKernel W W' M K) (κ : LaurentSeries ℂ),
      ∃ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L (W.state V)
        ((reducedSpace hM hK).state V) κ := by
  obtain ⟨S⟩ := exists_splitting hM
  obtain ⟨κ, h⟩ := S.exists_isFibreIntegral_state (ι := ι) hV hM
  exact ⟨S.kernel, S.isReducedKernel_kernel hM, κ, _, h⟩

end QuantisationTheory.BVBFV

end
