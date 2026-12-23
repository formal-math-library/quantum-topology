/-
The extra coefficients of interpolating data form a bounded smooth path of perturbations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CoefficientElement
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The path of extra coefficients

The bounds of every order of the coefficients in the weighted sum of absolute values make the path
of perturbations differentiable in that norm, with the derivative coefficient by coefficient: the
remainder of order one is bounded by the bound of order two times the square of the step.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isBddSmooth_coeffElement`: the path is bounded smooth.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A weighted sum of absolute changes is bounded by that of the absolute derivatives. -/
theorem sum_mul_abs_sub_le {ι : Type*} (F : Finset ι) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {f f' : ι → ℝ → ℝ} {D : ℝ} {s t : ℝ} (hf : ∀ i, ∀ r, HasDerivAt (f i) (f' i r) r)
    (hD : ∀ r ∈ uIcc s t, ∑ i ∈ F, w i * |f' i r| ≤ D) :
    ∑ i ∈ F, w i * |f i t - f i s| ≤ D * |t - s| := by
  set σ : ι → ℝ := fun i => if f i s ≤ f i t then 1 else -1
  have hσ : ∀ i, |σ i| = 1 := fun i => by by_cases h : f i s ≤ f i t <;> simp [σ, h]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => ∑ i ∈ F, w i * (σ i * f i r)) (C := D) (s := uIcc s t)
    (fun r _ => (HasDerivAt.fun_sum fun i _ =>
      ((hf i r).const_mul (σ i)).const_mul (w i)).hasDerivWithinAt)
    (fun r hr => ?_) (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Finset.sum_sub_distrib] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) ((le_abs_self _).trans h)
    by_cases hi : f i s ≤ f i t
    · simp only [σ, if_pos hi, abs_of_nonneg (sub_nonneg.2 hi)]
      ring
    · simp only [σ, if_neg hi, abs_of_neg (sub_neg.2 (lt_of_not_ge hi))]
      ring
  · refine (norm_sum_le _ _).trans (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      (hD r hr))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg (hw i)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **The path of extra coefficients is bounded smooth** in the norm of the perturbations. -/
theorem isBddSmooth_coeffElement (j : ℕ) : IsBddSmooth j (coeffElement H) := by
  choose N hN using H.coeff_bound
  let c : ℕ → ℝ → P.Element := fun k t => ⟨fun i => iteratedDeriv k (H.coeff · i) t,
    show Summable fun i => P.weight i * |iteratedDeriv k (H.coeff · i) t| from (hN k t).1⟩
  have hc0 : c 0 = coeffElement H := funext fun t => Subtype.ext <| funext fun i => by
    simp [c, coeffElement]
  have hd : ∀ k i r, HasDerivAt (fun s => iteratedDeriv k (H.coeff · i) s)
      (iteratedDeriv (k + 1) (H.coeff · i) r) r := fun k i r => by
    rw [iteratedDeriv_succ]
    exact ((H.smooth_coeff i).differentiable_iteratedDeriv k
      (by exact_mod_cast ENat.natCast_lt_top k) r).hasDerivAt
  have hw : ∀ i, 0 ≤ P.weight i := fun i => (P.weight_pos i).le
  have hle : ∀ k r (F : Finset ℕ),
      ∑ i ∈ F, P.weight i * |iteratedDeriv k (H.coeff · i) r| ≤ N k := fun k r F =>
    ((hN k r).1.sum_le_tsum F fun i _ => mul_nonneg (hw i) (abs_nonneg _)).trans (hN k r).2
  have hbd : ∀ k t, ‖c k t‖ ≤ N k := fun k t => (hN k t).2
  have hN0 : ∀ k, 0 ≤ N k := fun k => (norm_nonneg _).trans (hbd k 0)
  have htaylor : ∀ k s t, ‖c k t - c k s - (t - s) • c (k + 1) s‖ ≤ N (k + 2) * |t - s| ^ 2 := by
    intro k s t
    refine Real.tsum_le_of_sum_le (fun i => mul_nonneg (hw i) (abs_nonneg _)) fun F => ?_
    have h := sum_mul_abs_sub_le F hw
      (f := fun i r => iteratedDeriv k (H.coeff · i) r - r * iteratedDeriv (k + 1) (H.coeff · i) s)
      (f' := fun i r => iteratedDeriv (k + 1) (H.coeff · i) r -
        iteratedDeriv (k + 1) (H.coeff · i) s) (D := N (k + 2) * |t - s|) (s := s) (t := t)
      (fun i r => ((hd k i r).sub ((hasDerivAt_id r).mul_const _)).congr_deriv (by simp))
      fun r hr => by
        refine (sum_mul_abs_sub_le F hw (f := fun i r => iteratedDeriv (k + 1) (H.coeff · i) r)
          (fun i r => hd (k + 1) i r) fun q _ => hle (k + 2) q F).trans ?_
        exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hr) (hN0 _)
    rw [pow_two, ← mul_assoc]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
    refine congrArg (fun x => P.weight i * |x|) ?_
    show iteratedDeriv k (H.coeff · i) t - iteratedDeriv k (H.coeff · i) s -
      (t - s) * iteratedDeriv (k + 1) (H.coeff · i) s = _
    ring
  have hderiv : ∀ k s, HasDerivAt (c k) (c (k + 1) s) s := fun k s => by
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t => (t - s) ^ 2)
      (.of_bound (N (k + 2)) (.of_forall fun t => ?_)) ?_
    · simpa [Real.norm_eq_abs] using htaylor k s t
    · simpa using Asymptotics.isLittleO_pow_sub_sub s one_lt_two
  suffices h : ∀ k, IsBddSmooth j (c k) by simpa [hc0] using h 0
  induction j with
  | zero => exact fun k => ⟨continuous_iff_continuousAt.2 fun s => (hderiv k s).continuousAt,
      N k, hbd k⟩
  | succ j ih => exact fun k => ⟨⟨N k, hbd k⟩, _, hderiv k, ih (k + 1)⟩

end FarTopology.InstantonClosed.Cylinder
