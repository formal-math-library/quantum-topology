/-
The norms of the derivatives of a function up to a given order.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The size of a jet

* `Published3.Riemannian.jetNorm k f y`: the sum of the norms of the derivatives of `f` at the point
  `y` up to the order `k`.
* `Published3.Riemannian.jetNorm_mul_le`: products.
* `Published3.Riemannian.jetNorm_fderiv_apply_le`, `Published3.Riemannian.jetNorm_succ_le`: the
  partial derivatives.
-/

open Finset
open scoped Topology

namespace Published3.Riemannian

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g : E → F} {y : E} {k l : ℕ}

/-- The sum of the norms of the derivatives of `f` at the point `y` up to the order `k`. -/
noncomputable def jetNorm (k : ℕ) (f : E → F) (y : E) : ℝ :=
  ∑ i ∈ range (k + 1), ‖iteratedFDeriv ℝ i f y‖

/-- The size of a jet is not negative. -/
theorem jetNorm_nonneg (k : ℕ) (f : E → F) (y : E) : 0 ≤ jetNorm k f y :=
  sum_nonneg fun _ _ => norm_nonneg _

/-- The size of a jet bounds the derivatives. -/
theorem norm_iteratedFDeriv_le_jetNorm (h : l ≤ k) : ‖iteratedFDeriv ℝ l f y‖ ≤ jetNorm k f y :=
  single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f y‖) (fun _ _ => norm_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le h))

/-- Higher jets are larger. -/
theorem jetNorm_mono (h : l ≤ k) : jetNorm l f y ≤ jetNorm k f y :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.succ_le_succ h)) fun _ _ _ =>
    norm_nonneg _

/-- The size of a jet that is bounded in each order. -/
theorem jetNorm_le {C : ℝ} (h : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f y‖ ≤ C) :
    jetNorm k f y ≤ (k + 1) * C := by
  refine (sum_le_card_nsmul _ _ C fun i hi => h i (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans_eq ?_
  simp

/-- The jet of a sum. -/
theorem jetNorm_add_le (hf : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g y) :
    jetNorm k (fun z => f z + g z) y ≤ jetNorm k f y + jetNorm k g y := by
  rw [jetNorm, jetNorm, jetNorm, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [show (fun z => f z + g z) = f + g from rfl,
    iteratedFDeriv_add_apply (hf.of_le hi) (hg.of_le hi)]
  exact norm_add_le _ _

/-- The jet of the negative. -/
theorem jetNorm_neg : jetNorm k (fun z => -f z) y = jetNorm k f y :=
  sum_congr rfl fun i _ => by
    rw [show (fun z => -f z) = -f from rfl, iteratedFDeriv_neg_apply, norm_neg]

/-- The jet of a difference. -/
theorem jetNorm_sub_le (hf : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g y) :
    jetNorm k (fun z => f z - g z) y ≤ jetNorm k f y + jetNorm k g y := by
  simpa only [sub_eq_add_neg, jetNorm_neg] using jetNorm_add_le hf hg.neg

/-- The jet of a finite sum. -/
theorem jetNorm_sum_le {ι : Type*} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) y) :
    jetNorm k (fun z => ∑ i ∈ s, f i z) y ≤ ∑ i ∈ s, jetNorm k (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jetNorm]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    have h1 := fun i hi => hf i (mem_insert_of_mem hi)
    exact (jetNorm_add_le (hf a (mem_insert_self a s)) (ContDiffAt.sum h1)).trans
      (add_le_add_right (ih h1) _)

/-- Near a point at which it is `k` times continuously differentiable, a function is so on an open
set. -/
private theorem exists_isOpen_contDiffOn (hf : ContDiffAt ℝ k f y) :
    ∃ u, IsOpen u ∧ y ∈ u ∧ ContDiffOn ℝ k f u := by
  obtain ⟨u, hu, h⟩ := eventually_nhds_iff.1 (hf.eventually (by simp))
  exact ⟨u, h.1, h.2, fun z hz => (hu z hz).contDiffWithinAt⟩

/-- The jet of a product. -/
theorem jetNorm_mul_le {f g : E → ℝ} (hf : ContDiffAt ℝ k f y) (hg : ContDiffAt ℝ k g y) :
    jetNorm k (fun z => f z * g z) y ≤ (k + 1) * 2 ^ k * (jetNorm k f y * jetNorm k g y) := by
  obtain ⟨u, hu, hyu, hfu⟩ := exists_isOpen_contDiffOn hf
  obtain ⟨v, hv, hyv, hgv⟩ := exists_isOpen_contDiffOn hg
  have h0 := mul_nonneg (jetNorm_nonneg k f y) (jetNorm_nonneg k g y)
  rw [mul_assoc]
  refine jetNorm_le fun i hi => ?_
  have h1 := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (hfu.mono Set.inter_subset_left)
    (hgv.mono Set.inter_subset_right) (hu.inter hv).uniqueDiffOn ⟨hyu, hyv⟩ (n := i)
    (by exact_mod_cast hi)
  have e {h : E → ℝ} {j : ℕ} : iteratedFDerivWithin ℝ j h (u ∩ v) y = iteratedFDeriv ℝ j h y :=
    iteratedFDerivWithin_of_isOpen j (hu.inter hv) ⟨hyu, hyv⟩
  simp only [e] at h1
  refine h1.trans (le_trans (b := ∑ j ∈ range (i + 1), (i.choose j : ℝ) *
    (jetNorm k f y * jetNorm k g y)) (sum_le_sum fun j hj => ?_) ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (norm_iteratedFDeriv_le_jetNorm ((Nat.lt_succ_iff.1 (mem_range.1 hj)).trans hi))
      (norm_iteratedFDeriv_le_jetNorm ((Nat.sub_le i j).trans hi)) (norm_nonneg _)
      (jetNorm_nonneg _ _ _)) (Nat.cast_nonneg _)
  · rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    gcongr
    norm_num

/-- The jet of a function consists of its value and the jet of its derivative. -/
theorem jetNorm_succ : jetNorm (k + 1) f y = ‖f y‖ + jetNorm k (fderiv ℝ f) y := by
  rw [jetNorm, sum_range_succ', norm_iteratedFDeriv_zero, add_comm]
  exact congrArg _ (sum_congr rfl fun i _ => norm_iteratedFDeriv_fderiv.symm)

/-- The jet of a partial derivative. -/
theorem jetNorm_fderiv_apply_le (hf : ContDiffAt ℝ (k + 1 : ℕ) f y) (e : E) :
    jetNorm k (fun z => fderiv ℝ f z e) y ≤ ‖e‖ * jetNorm (k + 1) f y := by
  have h := hf.fderiv_right (m := k) (by exact_mod_cast le_rfl)
  refine le_trans (b := ‖e‖ * jetNorm k (fderiv ℝ f) y) ?_ ?_
  · rw [jetNorm, jetNorm, mul_sum]
    exact sum_le_sum fun i hi => norm_iteratedFDeriv_clm_apply_const h
      (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi))
  · rw [jetNorm_succ]
    gcongr
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- The jets of a smooth function are bounded on compact sets. -/
theorem exists_jetNorm_le {K : Set E} (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ k f z) :
    ∃ C, ∀ z ∈ K, jetNorm k f z ≤ C := by
  have h (z) (hz : z ∈ K) : ContinuousAt (jetNorm k f) z :=
    tendsto_finsetSum _ fun i hi => ((hf z hz).continuousAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi))).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn fun z hz => (h z hz).continuousWithinAt
  exact ⟨C, fun z hz => (le_abs_self _).trans (hC z hz)⟩

end General

/-- The jet of a function on a Euclidean space consists of its value and the jets of its partial
derivatives. -/
theorem jetNorm_succ_le {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ (k + 1 : ℕ) f y) : jetNorm (k + 1) f y ≤
      |f y| + ∑ a, jetNorm k (fun z => fderiv ℝ f z (EuclideanSpace.single a 1)) y := by
  have h := hf.fderiv_right (m := k) (by exact_mod_cast le_rfl)
  let L (a : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj a)
  have hL (a : Fin n) : ‖L a‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using PiLp.norm_apply_le v a
  have hd (a : Fin n) :
      ContDiffAt ℝ k (fun z => fderiv ℝ f z (EuclideanSpace.single a 1)) y :=
    h.clm_apply contDiffAt_const
  have e : fderiv ℝ f = fun z => ∑ a, L a (fderiv ℝ f z (EuclideanSpace.single a 1)) := by
    funext z
    ext v
    have hv : ∑ a, v a • EuclideanSpace.single a (1 : ℝ) = v := by
      simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    conv_lhs => rw [← hv]
    simp [L, mul_comm]
  rw [jetNorm_succ, Real.norm_eq_abs]
  refine add_le_add_right ((congrArg (jetNorm k · y) e).trans_le ?_) _
  refine (jetNorm_sum_le univ fun a _ => (L a).contDiff.contDiffAt.comp y (hd a)).trans
    (sum_le_sum fun a _ => sum_le_sum fun i hi => ?_)
  have h1 := (L a).norm_iteratedFDeriv_comp_left (hd a) (n := i)
    (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi))
  exact h1.trans ((mul_le_mul_of_nonneg_right (hL a) (norm_nonneg _)).trans_eq (one_mul _))

end Published3.Riemannian
