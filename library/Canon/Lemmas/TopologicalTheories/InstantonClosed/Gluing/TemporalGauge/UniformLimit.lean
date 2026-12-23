/-
Uniform limits of all derivatives along a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SmoothFamilyJets
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Uniform limits in every order

If every derivative along the frame of a sequence of smooth functions converges uniformly, the
limit is smooth and its derivatives along the frame are the limits.

* `FarTopology.InstantonClosed.contMDiff_of_tendstoUniformly_iteratedDeriv`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The linear map of given values on the frame, read in a chart. -/
private def chartValues (x₀ : M) (y : EuclideanSpace ℝ (Fin 3)) (q : Fin 3 → ℍ[ℝ]) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  (∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight (q a)).comp
    (Cylinder.chartFrameMap e x₀ y).inverse

/-- The value of the linear map at a vector is bounded by the values. -/
private theorem norm_chartValues_sub_le (x₀ : M) (y : EuclideanSpace ℝ (Fin 3))
    {q q' : Fin 3 → ℍ[ℝ]} {d : ℝ} (hd : ∀ a, ‖q a - q' a‖ ≤ d) :
    ‖chartValues e x₀ y q - chartValues e x₀ y q'‖ ≤
      3 * d * ‖(Cylinder.chartFrameMap e x₀ y).inverse‖ := by
  rw [chartValues, chartValues, ← ContinuousLinearMap.sub_comp, ← Finset.sum_sub_distrib]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (norm_sum_le_of_le _ (n := fun _ => d) fun a _ => ?_).trans_eq (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hd 0)) fun c => ?_
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  rw [← smul_sub, norm_smul, mul_comm]
  exact mul_le_mul (hd a) (norm_le_pi_norm c a) (norm_nonneg _) ((norm_nonneg _).trans (hd 0))

/-- **Uniform limits in every order are smooth.** -/
theorem contMDiff_of_tendstoUniformly_iteratedDeriv {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → M → ℍ[ℝ]} (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f n))
    {L : List (Fin 3) → M → ℍ[ℝ]}
    (hL : ∀ w, TendstoUniformly (fun n => e.iteratedDeriv w (f n)) (L w) l) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (L []) ∧ ∀ w, e.iteratedDeriv w (L []) = L w := by
  set G : M → List (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] :=
    fun x₀ w y => L w ((extChartAt (𝓡 3) x₀).symm y) with hG
  -- the differential of a limit in a chart
  have hd : ∀ x₀ w, ∀ y ∈ (extChartAt (𝓡 3) x₀).target,
      HasFDerivAt (G x₀ w) (chartValues e x₀ y fun a => G x₀ (a :: w) y) y := by
    intro x₀ w y hy
    have hinv := (Cylinder.contDiffOn_inverse_chartFrameMap e x₀).1.continuousOn
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (isOpen_extChartAt_target x₀)
      (f := fun n z => e.iteratedDeriv w (f n) ((extChartAt (𝓡 3) x₀).symm z))
      (f' := fun n z => chartValues e x₀ z fun a =>
        e.iteratedDeriv (a :: w) (f n) ((extChartAt (𝓡 3) x₀).symm z))
      (g' := fun z => chartValues e x₀ z fun a => G x₀ (a :: w) z) ?_
      (fun n z hz =>
        Cylinder.hasFDerivAt_chart e (e.contMDiff_iteratedDeriv w (hf n)) x₀ hz)
      (fun z _ => (hL w).tendsto_at _) hy
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    set D := ‖(Cylinder.chartFrameMap e x₀ z).inverse‖ + 1
    refine ⟨{u | ‖(Cylinder.chartFrameMap e x₀ u).inverse‖ < D}, (hinv z hz).norm
      (isOpen_Iio.mem_nhds (show ‖_‖ < D by simp [D])), ?_⟩
    have hev : ∀ᶠ n in l, ∀ a, ∀ x, dist (L (a :: w) x) (e.iteratedDeriv (a :: w) (f n) x) <
        ε / (3 * D + 1) :=
      eventually_all.2 fun a => Metric.tendstoUniformly_iff.1 (hL (a :: w)) _ (by positivity)
    filter_upwards [hev] with n hn u hu
    rw [dist_eq_norm]
    refine (norm_chartValues_sub_le e x₀ u (d := ε / (3 * D + 1)) fun a => ?_).trans_lt ?_
    · rw [← dist_eq_norm]; exact (hn a _).le
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hu) (by positivity)) ?_
      rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  have hsm : ∀ x₀ (n : ℕ) w, ContDiffOn ℝ n (G x₀ w) (extChartAt (𝓡 3) x₀).target := by
    intro x₀ n
    induction n with
    | zero =>
      exact fun w => contDiffOn_zero.2 fun y hy => (hd x₀ w y hy).continuousAt.continuousWithinAt
    | succ n ih =>
      intro w
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_extChartAt_target x₀)]
      refine ⟨fun y hy => (hd x₀ w y hy).differentiableAt.differentiableWithinAt, by simp,
        ContDiffOn.congr ?_ fun y hy => (hd x₀ w y hy).fderiv⟩
      exact (ContDiffOn.sum fun a _ => contDiffOn_const.smulRight (ih (a :: w))).clm_comp
        ((Cylinder.contDiffOn_inverse_chartFrameMap e x₀).1.of_le (by exact_mod_cast le_top))
  have hLsm : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (L w) := fun w x₀ => by
    have h := ((contDiffOn_infty.2 fun n => hsm x₀ n w).contMDiffOn.comp
      (contMDiffOn_extChartAt (I := 𝓡 3) (x := x₀)) fun x hx =>
        (extChartAt (𝓡 3) x₀).map_source (by rwa [extChartAt_source])).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).open_source.mem_nhds (mem_chart_source _ x₀))
    refine h.congr_of_eventuallyEq (eventually_of_mem
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).open_source.mem_nhds (mem_chart_source _ x₀))
      fun x hx => ?_)
    simp only [Function.comp_apply, hG]
    rw [(extChartAt (𝓡 3) x₀).left_inv (by rwa [extChartAt_source])]
  refine ⟨hLsm [], fun w => ?_⟩
  induction w with
  | nil => rfl
  | cons a w ih =>
    show e.deriv a (e.iteratedDeriv w (L [])) = _
    rw [ih]
    funext x
    have hy := (extChartAt (𝓡 3) x).map_source (mem_extChartAt_source (I := 𝓡 3) x)
    set v := Manifold.chartVectorField (e.toFun a) x (extChartAt (𝓡 3) x x)
    -- both values are the limit of the derivatives of the sequence
    have h1 : ∀ (g : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g → e.deriv a g x =
        fderiv ℝ (fun z => g ((extChartAt (𝓡 3) x).symm z)) (extChartAt (𝓡 3) x x) v :=
      fun g hg => by
        have h := frameDeriv_eq_fderiv_chart e hg a x hy
        rwa [(extChartAt (𝓡 3) x).left_inv (mem_extChartAt_source (I := 𝓡 3) x)] at h
    have hlim : Tendsto (fun n => e.deriv a (e.iteratedDeriv w (f n)) x) l
        (𝓝 (e.deriv a (L w) x)) := by
      simp only [h1 _ (hLsm w), h1 _ (e.contMDiff_iteratedDeriv w (hf _)),
        show (fun z => L w ((extChartAt (𝓡 3) x).symm z)) = G x w from rfl, (hd x w _ hy).fderiv,
        (Cylinder.hasFDerivAt_chart e (e.contMDiff_iteratedDeriv w (hf _)) x hy).fderiv]
      simp only [chartValues, ContinuousLinearMap.comp_apply, _root_.sum_apply,
        ContinuousLinearMap.smulRight_apply]
      exact tendsto_finsetSum _ fun b _ => ((hL (b :: w)).tendsto_at _).const_smul _
    exact tendsto_nhds_unique hlim ((hL (a :: w)).tendsto_at x)

end FarTopology.InstantonClosed

end
