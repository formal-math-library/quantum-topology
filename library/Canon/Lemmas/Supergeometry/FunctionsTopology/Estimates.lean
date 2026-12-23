/-
The estimates behind the topology of the functions on a supermanifold.
-/
import Canon.Lemmas.Supergeometry.FunctionsSheaf.Topology
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Estimates for the topology of functions

The topology of the functions of a supermanifold is tested on the derivatives of coefficients on
compact pieces of coordinate patches, and these derivatives behave well under composition with a
smooth map and multiplication by a smooth weight.

## Main results

* `Supermanifold.eventually_norm_iteratedFDeriv_coefficient_lt`
* `exists_forall_norm_iteratedFDeriv_mul_comp_le`
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

/-- The derivatives of a derivative along given vectors are bounded by the higher derivatives. -/
theorem norm_iteratedFDeriv_iteratedFDeriv_apply_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} (hW : IsOpen W) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f W) {m : ℕ}
    (v : Fin m → E) (j : ℕ) {x : E} (hx : x ∈ W) :
    ‖iteratedFDeriv ℝ j (fun y => iteratedFDeriv ℝ m f y v) x‖ ≤
      (∏ i, ‖v i‖) * ‖iteratedFDeriv ℝ (j + m) f x‖ := by
  induction m generalizing f with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    let a := v (Fin.last m)
    let A : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ a
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) W :=
      hf.fderiv_of_isOpen hW (by simp)
    have hA : ∀ (n : ℕ) {y : E}, y ∈ W → ContDiffAt ℝ n (fderiv ℝ f) y := fun n y hy =>
      (hd.contDiffAt (hW.mem_nhds hy)).of_le (by exact_mod_cast le_top)
    have e : (fun y => iteratedFDeriv ℝ (m + 1) f y v) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ m (A ∘ fderiv ℝ f) y (Fin.init v) := by
      filter_upwards [hW.mem_nhds hx] with y hy
      rw [iteratedFDeriv_succ_apply_right, A.iteratedFDeriv_comp_left (hA m hy) le_rfl]
      rfl
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (ih (A.contDiff.comp_contDiffOn hd) (Fin.init v)).trans ?_
    have hle : ‖A‖ ≤ ‖a‖ := A.opNorm_le_bound (norm_nonneg a) fun l =>
      (l.le_opNorm a).trans (mul_comm _ _).le
    calc (∏ i, ‖Fin.init v i‖) * ‖iteratedFDeriv ℝ (j + m) (A ∘ fderiv ℝ f) x‖
        ≤ (∏ i, ‖Fin.init v i‖) * (‖a‖ * ‖iteratedFDeriv ℝ (j + m + 1) f x‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          rw [← norm_iteratedFDeriv_fderiv]
          exact (A.norm_iteratedFDeriv_comp_left (hA _ hx) le_rfl).trans
            (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      _ = (∏ i, ‖v i‖) * ‖iteratedFDeriv ℝ (j + (m + 1)) f x‖ := by
          rw [Fin.prod_univ_castSucc (f := fun i => ‖v i‖), ← mul_assoc, add_assoc]
          rfl

/-- On a compact set a smooth weight times the composite with a smooth map is bounded, with all
derivatives up to a given order, by those of the function composed. -/
theorem exists_forall_norm_iteratedFDeriv_mul_comp_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} {W : Set F}
    (hV : IsOpen V) (hW : IsOpen W) {c : E → ℝ} {φ : E → F} (hc : ContDiffOn ℝ ∞ c V)
    (hφ : ContDiffOn ℝ ∞ φ V) (hφV : MapsTo φ V W) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V)
    (k : ℕ) :
    ∃ C : ℝ, ∀ (H : F → ℝ), ContDiffOn ℝ ∞ H W → ∀ δ : ℝ,
      (∀ i ≤ k, ∀ y ∈ φ '' K, ‖iteratedFDeriv ℝ i H y‖ ≤ δ) →
        ∀ z ∈ K, ‖iteratedFDeriv ℝ k (fun z => c z * H (φ z)) z‖ ≤ C * δ := by
  choose Bφ hBφ using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hφ.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hV.uniqueDiffOn).mono
      hKV)
  choose Bc hBc using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hc.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) hV.uniqueDiffOn).mono
      hKV)
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Bφ i|
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |Bc i| * ((k - i).factorial * D ^ (k - i)),
    fun H hH δ hδ z hz => ?_⟩
  have hzV := hKV hz
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (Nat.zero_le _) _ (mem_image_of_mem φ hz))
  have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Bφ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD1 : 1 ≤ D := le_add_of_nonneg_right hsum
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i φ V z‖ ≤ D ^ i := fun i hi hik =>
    ((hBφ i z hz).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (fun j _ => abs_nonneg (Bφ j)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hik))).trans
        (le_add_of_nonneg_left zero_le_one)))).trans (le_self_pow₀ hD1 (by omega))
  have hcomp : ∀ n ≤ k, ‖iteratedFDerivWithin ℝ n (H ∘ φ) V z‖ ≤ n.factorial * δ * D ^ n :=
    fun n hn =>
    norm_iteratedFDerivWithin_comp_le hH hφ (by exact_mod_cast le_top) hW.uniqueDiffOn
      hV.uniqueDiffOn hφV hzV
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i hW (hφV hzV)]
        exact hδ i (hi.trans hn) _ (mem_image_of_mem φ hz))
      (fun i hi hin => hD i hi (hin.trans hn))
  rw [← iteratedFDerivWithin_of_isOpen k hV hzV, Finset.sum_mul]
  refine (norm_iteratedFDerivWithin_mul_le hc (hH.comp hφ hφV) hV.uniqueDiffOn hzV
    (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i _ => ?_)
  calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i c V z‖ *
        ‖iteratedFDerivWithin ℝ (k - i) (H ∘ φ) V z‖
      ≤ (k.choose i : ℝ) * |Bc i| * ((k - i).factorial * δ * D ^ (k - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ((hBc i z hz).trans (le_abs_self _))
          (Nat.cast_nonneg _)) (hcomp _ (Nat.sub_le k i)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    _ = (k.choose i : ℝ) * |Bc i| * ((k - i).factorial * D ^ (k - i)) * δ := by ring

namespace Supermanifold

variable {S : Supermanifold.{u}} {U : Opens S.space} (t : Trivialization S)
  {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image)
  (hU : chartPreimage t.chart V ≤ U)

/-- Near a function the derivatives of the coefficients of the difference are uniformly small on
compact sets. -/
theorem eventually_norm_iteratedFDeriv_coefficient_lt (s : Finset (Fin S.oddDim)) (k : ℕ)
    {K : Set (EuclideanSpace ℝ (Fin S.evenDim))} (hK : IsCompact K) (hKV : K ⊆ V)
    (a₀ : S.functions U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in @nhds _ (functionsTopology S U) a₀,
      ∀ z ∈ K, ‖iteratedFDeriv ℝ k (t.coefficient hV hU s (a - a₀)) z‖ < ε := by
  let i : DerivIndex S U := ⟨t, V, hV, hU, s, k, K, hK, hKV⟩
  have h : Tendsto i.deriv (@nhds _ (functionsTopology S U) a₀) (𝓝 (i.deriv a₀)) :=
    tendsto_functions_iff.1 tendsto_id i
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with a ha z hz
  have hb := (i.deriv (a - a₀)).norm_coe_le_norm ⟨z, hz⟩
  rw [DerivIndex.deriv_apply] at hb
  refine lt_of_le_of_lt hb ?_
  rw [map_sub]
  exact lt_of_eq_of_lt (dist_eq_norm (i.deriv a) (i.deriv a₀)).symm ha

end Supermanifold

end
