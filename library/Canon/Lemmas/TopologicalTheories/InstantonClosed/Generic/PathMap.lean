/-
Smooth maps on bounded continuous paths given time by time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.SmoothExtension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Smooth maps on paths

Let `N t` be smooth maps between Banach spaces whose derivatives depend continuously on time and
point and are bounded on bounded sets uniformly in the time.  Composed with bounded linear
evaluations that depend continuously on the time they give a smooth map to the bounded continuous
paths, whose derivative is that of `N t` at each time.

## Main results

* `FarTopology.InstantonClosed.exists_contDiff_pathMap`: the map.
-/

open Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

variable {τ W Z Y : Type*} [TopologicalSpace τ] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ev : τ → W →L[ℝ] Z} {N : τ → Z → Y}

omit [TopologicalSpace τ] in
/-- The derivative of the iterated derivative in fixed directions along a line. -/
theorem hasDerivAt_iteratedFDeriv_line (hN : ∀ t, ContDiff ℝ ∞ (N t)) (t : τ) (n : ℕ) (w b : W)
    (m : Fin n → W) (s : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n (N t) (ev t (w + s • b)) fun i => ev t (m i))
      (iteratedFDeriv ℝ (n + 1) (N t) (ev t (w + s • b))
        fun i => ev t (Fin.cons (α := fun _ => W) b m i)) s := by
  have hline : HasDerivAt (fun s : ℝ => w + s • b) b s := by
    simpa using ((hasDerivAt_id s).smul_const b).const_add w
  have h1 : HasFDerivAt (iteratedFDeriv ℝ n (N t))
      (fderiv ℝ (iteratedFDeriv ℝ n (N t)) (ev t (w + s • b))) (ev t (w + s • b)) :=
    (((hN t).differentiable_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top n)).differentiableAt).hasFDerivAt
  refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Z) Y
    fun i => ev t (m i)).hasFDerivAt.comp_hasDerivAt s
      (h1.comp_hasDerivAt s ((ev t).hasFDerivAt.comp_hasDerivAt s hline))).congr_deriv ?_
  rw [iteratedFDeriv_succ_apply_left]
  rfl

variable [CompleteSpace Y]

/-- **Smooth maps on paths.**  Maps given time by time, smooth with derivatives continuous in time
and point and bounded on bounded sets uniformly in the time, act smoothly on paths. -/
theorem exists_contDiff_pathMap {c : ℝ} (hev : ∀ t w, ‖ev t w‖ ≤ c * ‖w‖)
    (hevc : ∀ w, Continuous fun t => ev t w) (hN : ∀ t, ContDiff ℝ ∞ (N t))
    (hNc : ∀ n, Continuous fun p : τ × Z => iteratedFDeriv ℝ n (N p.1) p.2)
    (hNb : ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ t z, ‖z‖ ≤ R → ‖iteratedFDeriv ℝ n (N t) z‖ ≤ C) :
    ∃ F : W → (τ →ᵇ Y), ContDiff ℝ ∞ F ∧ (∀ w t, F w t = N t (ev t w)) ∧
      (∀ w v t, fderiv ℝ F w v t = fderiv ℝ (N t) (ev t w) (ev t v)) ∧
      ∀ (n : ℕ) (R : ℝ), ∃ C, ∀ w, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ n F w‖ ≤ C := by
  set c' := |c|
  have hc : 0 ≤ c' := abs_nonneg c
  have hev' : ∀ t w, ‖ev t w‖ ≤ c' * ‖w‖ := fun t w =>
    (hev t w).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg w))
  choose C hC using hNb
  have hbd : ∀ (n : ℕ) (R : ℝ) (w : W), ‖w‖ ≤ R → ∀ (m : Fin n → W) t,
      ‖iteratedFDeriv ℝ n (N t) (ev t w) fun i => ev t (m i)‖ ≤
        |C n (c' * R)| * c' ^ n * ∏ i, ‖m i‖ := by
    intro n R w hw m t
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul ((hC n (c' * R) t _ ((hev' t w).trans
      (mul_le_mul_of_nonneg_left hw hc))).trans (le_abs_self _))
      (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hev' t (m i))
      (Finset.prod_nonneg fun i _ => norm_nonneg _) (abs_nonneg _)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have hcont : ∀ (n : ℕ) (w : W) (m : Fin n → W),
      Continuous fun t => iteratedFDeriv ℝ n (N t) (ev t w) fun i => ev t (m i) := fun n w m =>
    ContinuousEval.continuous_eval.comp
      (((hNc n).comp (continuous_id.prodMk (hevc w))).prodMk (continuous_pi fun i => hevc (m i)))
  let D : ∀ n, W → MultilinearMap ℝ (fun _ : Fin n => W) (τ →ᵇ Y) := fun n w =>
    { toFun := fun m => BoundedContinuousFunction.ofNormedAddCommGroup _ (hcont n w m)
        (|C n (c' * ‖w‖)| * c' ^ n * ∏ i, ‖m i‖) (hbd n ‖w‖ w le_rfl m)
      map_update_add' := fun m i x y => by
        refine BoundedContinuousFunction.ext fun t => ?_
        rw [BoundedContinuousFunction.coe_add, Pi.add_apply]
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        simp only [Function.apply_update (fun _ => ev t), map_add]
        exact ContinuousMultilinearMap.map_update_add _ _ _ _ _
      map_update_smul' := fun m i r x => by
        refine BoundedContinuousFunction.ext fun t => ?_
        rw [BoundedContinuousFunction.coe_smul]
        simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
        simp only [Function.apply_update (fun _ => ev t), map_smul]
        exact ContinuousMultilinearMap.map_update_smul _ _ _ _ _ }
  have hDt : ∀ n w (m : Fin n → W) t,
      D n w m t = iteratedFDeriv ℝ n (N t) (ev t w) fun i => ev t (m i) := fun n w m t => rfl
  -- the derivative is uniform in the time
  have hderiv : ∀ n (w b : W) (m : Fin n → W),
      HasDerivAt (fun s : ℝ => D n (w + s • b) m) (D (n + 1) w (Fin.cons b m)) 0 := by
    intro n w b m
    set R := ‖w‖ + ‖b‖
    set K := |C (n + 2) (c' * R)| * c' ^ (n + 2) * (‖b‖ * (‖b‖ * ∏ i, ‖m i‖))
    have hK : 0 ≤ K := by positivity
    set φ : τ → ℝ → Y := fun t s =>
      iteratedFDeriv ℝ n (N t) (ev t (w + s • b)) fun i => ev t (m i)
    set φ' : τ → ℝ → Y := fun t s =>
      iteratedFDeriv ℝ (n + 1) (N t) (ev t (w + s • b))
        fun i => ev t (Fin.cons (α := fun _ => W) b m i)
    have h2 : ∀ t, ∀ s ∈ Icc (-1 : ℝ) 1, ‖φ' t s - φ' t 0‖ ≤ K * |s| := by
      intro t s hs
      have hr : ∀ r ∈ Icc (-1 : ℝ) 1, ‖w + r • b‖ ≤ R := fun r hr =>
        (norm_add_le _ _).trans (add_le_add le_rfl (by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨hr.1, hr.2⟩)))
      simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (-1 : ℝ) 1) (f := φ' t)
        (fun r _ => (hasDerivAt_iteratedFDeriv_line hN t (n + 1) w b (Fin.cons b m)
          r).hasDerivWithinAt)
        (fun r hr' => (hbd (n + 2) R _ (hr r hr') _ t).trans_eq (by
          simp [K, Fin.prod_univ_succ])) (convex_Icc _ _)
          (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hs
    have h1 : ∀ t, ∀ s ∈ Icc (-1 : ℝ) 1, ‖φ t s - φ t 0 - s • φ' t 0‖ ≤ K * |s| * |s| := by
      intro t s hs
      have hsub : uIcc 0 s ⊆ Icc (-1 : ℝ) 1 :=
        uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hs
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := uIcc 0 s) (f := fun r => φ t r - r • φ' t 0) (C := K * |s|)
        (f' := fun r => φ' t r - φ' t 0)
        (fun r _ => (((hasDerivAt_iteratedFDeriv_line hN t n w b m r).sub
          ((hasDerivAt_id r).smul_const (φ' t 0))).congr_deriv (by simp [φ'])).hasDerivWithinAt)
        (fun r hr => (h2 t r (hsub hr)).trans (mul_le_mul_of_nonneg_left (by
          simpa using abs_sub_left_of_mem_uIcc hr) hK))
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      rwa [zero_smul, sub_zero, sub_right_comm, sub_zero, Real.norm_eq_abs] at h
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos (show 0 < ε / (K + 1) by
      positivity))] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hs
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
    have h := h1 t s (abs_le.1 hs.1.le)
    simp only [φ, φ', zero_smul, add_zero] at h
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
      Pi.sub_apply, hDt, sub_zero, zero_smul, add_zero, Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg s))
    have := (lt_div_iff₀ (by positivity)).1 hs.2
    nlinarith [abs_nonneg s]
  obtain ⟨g, hg, hgf, hgd, hgb⟩ := exists_contDiff_extension (X := W) (V := ⊤)
    (by simp [dense_univ]) (fun w => D 0 w.1 Fin.elim0)
    (fun n w => (D n w.1).compLinearMap fun _ => Submodule.subtype ⊤)
    (fun w m => congrArg (D 0 w.1) (funext fun i => i.elim0))
    (fun n w b m => by
      refine (hderiv n w.1 b.1 fun i => (m i).1).congr_deriv ?_
      show D (n + 1) w.1 _ = D (n + 1) w.1 _
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
    fun n R => ⟨|C n (c' * R)| * c' ^ n, fun w hw m =>
      (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2 fun t =>
          hbd n R w.1 hw (fun i => (m i).1) t⟩
  refine ⟨g, hg, fun w t => ?_, fun w v t => ?_, hgb⟩
  · rw [show g w = D 0 w Fin.elim0 from hgf ⟨w, trivial⟩, hDt, iteratedFDeriv_zero_apply]
  · have h := hgd 1 ⟨w, trivial⟩ fun _ => ⟨v, trivial⟩
    rw [iteratedFDeriv_one_apply] at h
    refine (congrArg (fun u : τ →ᵇ Y => u t) h).trans ?_
    rw [MultilinearMap.compLinearMap_apply, hDt]
    rw [iteratedFDeriv_one_apply]
    rfl

end FarTopology.InstantonClosed
