/-
Connections at zero gauge distance are gauge equivalent.
-/
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance

/-!
# Connections at zero gauge distance are gauge equivalent

If `g n · A` tends uniformly to `B`, the derivatives `g n (g n · A) - A g n` of the gauge
transformations along the frame are bounded.  So a subsequence of `g n` tends uniformly, with
these derivatives, to a continuous `g` with derivatives `g B - A g`; hence `g` is smooth and
`g · A = B`.

## Main results

* `FarTopology.InstantonClosed.exists_ball_fderiv_chart`: derivatives in a chart from those along
  the frame.
* `FarTopology.InstantonClosed.exists_subseq_gauge_tendstoUniformly`: the limit gauge.
* `FarTopology.InstantonClosed.exists_gauge_of_point_eq`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The derivative in a chart with the coefficients `c` of the coordinate vectors in the frame and
the values `D` of the derivatives along the frame. -/
def chartLinear (c : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  ∑ j, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
    (∑ i, c j i y • D i)

/-- Near each point a chart has a ball on which the derivatives of smooth functions are bounded
linear combinations, with smooth coefficients, of the derivatives along the frame. -/
theorem exists_ball_fderiv_chart (x₀ : M) :
    ∃ (r : ℝ) (R : ℝ) (c : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ), 0 < r ∧ 0 ≤ R ∧
      Metric.closedBall (extChartAt (𝓡 3) x₀ x₀) r ⊆ (extChartAt (𝓡 3) x₀).target ∧
      (∀ j i, ContDiffOn ℝ ∞ (c j i) (extChartAt (𝓡 3) x₀).target) ∧
      (∀ y ∈ Metric.closedBall (extChartAt (𝓡 3) x₀ x₀) r, ∀ D : Fin 3 → ℍ[ℝ], ∀ d,
        (∀ i, ‖D i‖ ≤ d) → ‖chartLinear c y D‖ ≤ R * d) ∧
      ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        ∀ y ∈ (extChartAt (𝓡 3) x₀).target,
          fderiv ℝ (fun z => f ((extChartAt (𝓡 3) x₀).symm z)) y =
            chartLinear c y fun i => e.deriv i f ((extChartAt (𝓡 3) x₀).symm y) := by
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₀))
  choose c hcs hcv using fun j => Manifold.SobolevEmbedding.exists_coordinates e.isFrame x₀
    (EuclideanSpace.single (j : Fin 3) (1 : ℝ))
  choose R hR using fun j i => (isCompact_closedBall (extChartAt (𝓡 3) x₀ x₀)
    r).exists_bound_of_continuousOn ((hcs j i).continuousOn.mono hrT)
  refine ⟨r, ∑ j, ∑ i, |R j i|, c, hr, by positivity, hrT, hcs, fun y hy D d hD => ?_,
    fun f hf y hy => ?_⟩
  · have hd : 0 ≤ d := (norm_nonneg _).trans (hD 0)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [chartLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
      (by rw [Finset.sum_mul, Finset.sum_mul]))
    rw [norm_smul, mul_comm]
    refine mul_le_mul ((norm_sum_le _ _).trans ?_) (PiLp.norm_apply_le w j) (norm_nonneg _)
      (by positivity)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (norm_smul_le _ _).trans
      (mul_le_mul ((hR j i y hy).trans (le_abs_self _)) (hD i) (norm_nonneg _) (abs_nonneg _))
  · ext1 w
    simp only [chartLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    congr 1
    conv_lhs => rw [← hcv j y hy, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, OrientedFrame.deriv, frameDeriv_eq_fderiv_chart e hf i x₀ hy]

variable {e}

/-- The derivative of a gauge transformation from the transformed connection. -/
theorem deriv_eq_of_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (A : Form M) (a : Fin 3)
    (x : M) : e.deriv a g x = g x * gaugeTransform e g A a x - A a x * g x := by
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, mul_add, ← mul_assoc,
    mul_star_of_mem_gaugeGroup hg, one_mul]
  abel

variable [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
/-- **A limit gauge transformation.**  If transforms of a connection tend uniformly to a connection,
a subsequence of the gauge transformations tends uniformly to one which carries the first
connection to the second. -/
theorem exists_subseq_gauge_tendstoUniformly {A B : Form M} (hA : IsConnection A)
    (hB : IsConnection B) {g' : ℕ → M → ℍ[ℝ]} (hg' : ∀ n, g' n ∈ gaugeGroup M)
    (hto : ∀ a, TendstoUniformly (fun n => gaugeTransform e (g' n) A a) (B a) atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g₀ ∈ gaugeGroup M,
      TendstoUniformly (fun n => g' (ψ n)) g₀ atTop ∧ gaugeTransform e g₀ A = B := by
  obtain ⟨η, hη, hgd⟩ := extraction_forall_of_eventually
    (P := fun n m => ∀ a x, ‖gaugeTransform e (g' m) A a x - B a x‖ < 1 / ((n : ℝ) + 1)) fun n =>
      eventually_all.2 fun a => by
        filter_upwards [Metric.tendstoUniformly_iff.1 (hto a) (1 / ((n : ℝ) + 1))
          Nat.one_div_pos_of_nat] with m hm x
        rw [← dist_eq_norm, dist_comm]
        exact hm x
  set g : ℕ → M → ℍ[ℝ] := fun n => g' (η n)
  have hg : ∀ n, g n ∈ gaugeGroup M := fun n => hg' _
  -- the derivatives are bounded
  set C := 2 * supNorm A + supNorm B + 1
  have hgC : ∀ n a x, ‖e.deriv a (g n) x‖ ≤ C := fun n a x => by
    rw [deriv_eq_of_gaugeTransform (hg n) A]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, (hg n).2 x, one_mul, mul_one]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left n.cast_nonneg
    have h2 := norm_le_supNorm (fun a => (hA a).1.continuous) a x
    have h3 := norm_le_supNorm (fun a => (hB a).1.continuous) a x
    have h4 := norm_le_norm_add_norm_sub' (gaugeTransform e (g n) A a x) (B a x)
    linarith [hgd n a x, supNorm_nonneg A, norm_sub_rev (gaugeTransform e (g n) A a x) (B a x)]
  -- a uniformly convergent subsequence
  set G : ℕ → M →ᵇ ℍ[ℝ] := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨g n, (hg n).1.continuous⟩
  have heq : Equicontinuous ((↑) : range G → M → ℍ[ℝ]) := by
    intro x₀
    refine Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
    obtain ⟨r, R, c, hr, hR, hrT, -, hcR, hcd⟩ := exists_ball_fderiv_chart e x₀
    set φ := extChartAt (𝓡 3) x₀
    have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ φ.source ∧ φ x ∈ Metric.closedBall (φ x₀) r ∧
        R * C * ‖φ x - φ x₀‖ < ε := by
      refine Filter.Eventually.and (extChartAt_source_mem_nhds (I := 𝓡 3) x₀)
        (((continuousAt_extChartAt x₀).eventually (Metric.closedBall_mem_nhds _ hr)).and ?_)
      have ht : Tendsto (fun x => R * C * ‖φ x - φ x₀‖) (𝓝 x₀) (𝓝 0) := by
        have h' := (((continuousAt_extChartAt (I := 𝓡 3) x₀).tendsto.sub
          (tendsto_const_nhds (x := φ x₀))).norm).const_mul (R * C)
        rwa [sub_self, norm_zero, mul_zero] at h'
      exact ht.eventually (gt_mem_nhds hε)
    filter_upwards [hnear] with x hx
    rintro ⟨_, n, rfl⟩
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt ?_ hx.2.2
    have hd : ∀ y ∈ Metric.closedBall (φ x₀) r, HasFDerivWithinAt (fun z => g n (φ.symm z))
        (fderiv ℝ (fun z => g n (φ.symm z)) y) (Metric.closedBall (φ x₀) r) y := fun y hy =>
      (((contMDiffOn_iff_contDiffOn.1 ((hg n).1.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (n := ∞) x₀))).differentiableOn (by simp)).differentiableAt
          ((isOpen_extChartAt_target x₀).mem_nhds (hrT hy))).hasFDerivAt.hasFDerivWithinAt
    have hb := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd
      (fun y hy => by
        rw [hcd _ (hg n).1 y (hrT hy)]
        exact hcR y hy _ C fun i => hgC n i _)
      (convex_closedBall _ _) (Metric.mem_closedBall_self hr.le) hx.2.1
    rw [φ.left_inv hx.1, φ.left_inv (mem_extChartAt_source x₀)] at hb
    simpa [G] using hb
  obtain ⟨g₀, -, ψ, hψ, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : ℍ[ℝ]) 1) (isCompact_closedBall _ _) (range G)
    (by rintro f x ⟨n, rfl⟩; simpa [G] using ((hg n).2 x).le) heq).tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hlim
  have hlimpt : ∀ x, Tendsto (fun n => g (ψ n) x) atTop (𝓝 (g₀ x)) := fun x => hlim.tendsto_at x
  set D : Fin 3 → M → ℍ[ℝ] := fun a x => g₀ x * B a x - A a x * g₀ x
  have hDlim : ∀ a, TendstoUniformly (fun n x => e.deriv a (g (ψ n)) x) (D a) atTop := fun a => by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    set K := supNorm A + supNorm B + 1
    have hK : 0 < K := by have := supNorm_nonneg A; have := supNorm_nonneg B; positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 hlim (ε / (2 * K)) (by positivity),
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop).eventually
        (gt_mem_nhds (half_pos hε))] with n hn hn' x
    replace hn : ∀ x, dist (g₀ x) (g (ψ n) x) < ε / (2 * K) := hn
    rw [dist_eq_norm, deriv_eq_of_gaugeTransform (hg _) A]
    have hsplit : D a x - (g (ψ n) x * gaugeTransform e (g (ψ n)) A a x - A a x * g (ψ n) x) =
        (g₀ x - g (ψ n) x) * B a x - A a x * (g₀ x - g (ψ n) x) +
          g (ψ n) x * (B a x - gaugeTransform e (g (ψ n)) A a x) := by
      simp only [D]; noncomm_ring
    rw [hsplit]
    have hd := hn x
    simp only [Function.comp_apply, dist_eq_norm] at hd hn'
    have h1 := norm_le_supNorm (fun a => (hA a).1.continuous) a x
    have h2 := norm_le_supNorm (fun a => (hB a).1.continuous) a x
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))) ?_
    rw [(hg _).2 x, one_mul, norm_sub_rev (B a x)]
    have hd' : ε / (2 * K) * (supNorm A + supNorm B) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [supNorm_nonneg A, supNorm_nonneg B]
    nlinarith [hgd (ψ n) a x, norm_nonneg (g₀ x - g (ψ n) x), norm_nonneg (A a x),
      norm_nonneg (B a x), mul_le_mul hd.le h1 (norm_nonneg _) (by positivity),
      mul_le_mul hd.le h2 (norm_nonneg _) (by positivity)]
  -- the limit is smooth, with the limit derivatives
  have hlocal : ∀ x₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g₀ x₀ ∧
      ∀ a, e.deriv a g₀ x₀ = D a x₀ := by
    intro x₀
    obtain ⟨r, R, c, hr, hR, hrT, hcs, hcR, hcd⟩ := exists_ball_fderiv_chart e x₀
    set φ := extChartAt (𝓡 3) x₀
    set U := Metric.ball (φ x₀) r
    have hUT : U ⊆ φ.target := Metric.ball_subset_closedBall.trans hrT
    set u : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun z => g₀ (φ.symm z)
    have hlimU : TendstoUniformlyOn
        (fun n y => chartLinear c y fun i => e.deriv i (g (ψ n)) (φ.symm y))
        (fun y => chartLinear c y fun i => D i (φ.symm y)) atTop U := by
      refine (Metric.tendstoUniformlyOn_iff
        (α := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ])).2 fun ε hε => ?_
      filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hDlim i)
        (ε / (R + 1)) (by positivity)] with n hn y hy
      refine lt_of_eq_of_lt (dist_eq_norm (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]) _ _) ?_
      have hsub : (chartLinear c y fun i => D i (φ.symm y)) -
          (chartLinear c y fun i => e.deriv i (g (ψ n)) (φ.symm y)) =
          chartLinear c y fun i => D i (φ.symm y) - e.deriv i (g (ψ n)) (φ.symm y) := by
        ext1 w
        simp [chartLinear, smul_sub, Finset.sum_sub_distrib]
      rw [hsub]
      refine lt_of_le_of_lt (hcR y (Metric.ball_subset_closedBall hy) _ (ε / (R + 1))
        fun i => ?_) ?_
      · rw [← dist_eq_norm]
        exact (hn i _).le
      · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
    have hu : ∀ y ∈ U, HasFDerivAt u (chartLinear c y fun i => D i (φ.symm y)) y := fun y hy =>
      hasFDerivAt_of_tendstoUniformlyOn (f := fun n z => g (ψ n) (φ.symm z)) Metric.isOpen_ball
        hlimU (fun n z hz => by
          rw [← hcd _ (hg _).1 z (hUT hz)]
          exact (((contMDiffOn_iff_contDiffOn.1 ((hg _).1.comp_contMDiffOn
            (contMDiffOn_extChartAt_symm (n := ∞) x₀))).differentiableOn
              (by simp)).differentiableAt
                ((isOpen_extChartAt_target x₀).mem_nhds (hUT hz))).hasFDerivAt)
        (fun z _ => hlimpt _) hy
    have hsm : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        ContDiffOn ℝ ∞ (fun z => f (φ.symm z)) U := fun hf =>
      (contMDiffOn_iff_contDiffOn.1
        (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x₀))).mono hUT
    have hCn : ∀ n : ℕ, ContDiffOn ℝ n u U := by
      intro n
      induction n with
      | zero => exact contDiffOn_zero.2 fun y hy => (hu y hy).continuousAt.continuousWithinAt
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl,
          contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
        refine ⟨fun y hy => (hu y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        refine ContDiffOn.congr ?_ fun y hy => (hu y hy).fderiv
        refine ContDiffOn.sum fun j _ => ((ContinuousLinearMap.smulRightL ℝ
          (EuclideanSpace ℝ (Fin 3)) ℍ[ℝ] (EuclideanSpace.proj j))).contDiff.comp_contDiffOn ?_
        refine ContDiffOn.sum fun i _ =>
          (((hcs j i).mono hUT).of_le (WithTop.coe_le_coe.2 le_top)).smul ?_
        exact (ih.mul ((hsm (hB i).1).of_le (WithTop.coe_le_coe.2 le_top))).sub
          (((hsm (hA i).1).of_le (WithTop.coe_le_coe.2 le_top)).mul ih)
    have hUn : U ∈ 𝓝 (φ x₀) := Metric.ball_mem_nhds _ hr
    have hcm : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g₀ x₀ := by
      rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
      exact ((contDiffOn_infty.2 hCn).contDiffAt hUn).contDiffWithinAt
    refine ⟨hcm, fun a => ?_⟩
    · have hmd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g₀ x₀ := hcm.mdifferentiableAt (by simp)
      have hy : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
      have hx : φ.symm (φ x₀) = x₀ := φ.left_inv (mem_extChartAt_source x₀)
      have hvec := Manifold.fderiv_comp_extChartAt_symm_chartVectorField (e.toFun a) x₀ hy
        (by rw [hx]; exact hmd)
      have h1 : e.deriv a g₀ x₀ = fderiv ℝ u (φ x₀)
          (Manifold.chartVectorField (e.toFun a) x₀ (φ x₀)) := by
        conv_lhs => rw [← hx]
        exact hvec.symm
      rw [h1]
      refine tendsto_nhds_unique ?_ ((hDlim a).tendsto_at x₀)
      have h2 : ∀ n, fderiv ℝ (fun z => g (ψ n) (φ.symm z)) (φ x₀)
          (Manifold.chartVectorField (e.toFun a) x₀ (φ x₀)) = e.deriv a (g (ψ n)) x₀ := fun n => by
        rw [← frameDeriv_eq_fderiv_chart e (hg _).1 a x₀ hy, hx]
        rfl
      simp only [← h2, (hu _ (Metric.mem_ball_self hr)).fderiv,
        hcd _ (hg _).1 _ hy]
      exact (((ContinuousLinearMap.apply ℝ ℍ[ℝ]) _).continuous.tendsto _).comp
        (hlimU.tendsto_at (Metric.mem_ball_self hr))
  have hg₀ : (g₀ : M → ℍ[ℝ]) ∈ gaugeGroup M := ⟨fun x => (hlocal x).1, fun x =>
    tendsto_nhds_unique (hlimpt x).norm
      (by simpa only [(hg _).2 x] using tendsto_const_nhds)⟩
  refine ⟨fun n => η (ψ n), hη.comp hψ, g₀, hg₀, hlim, funext fun a => funext fun x => ?_⟩
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg₀, (hlocal x).2 a, D, mul_sub,
    ← mul_assoc, star_mul_of_mem_gaugeGroup hg₀, one_mul]
  abel

/-- **Connections at zero gauge distance are gauge equivalent.** -/
theorem exists_gauge_of_point_eq {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
    (h : GaugeSpace.point (e := e) A hA = GaugeSpace.point B hB) :
    ∃ g ∈ gaugeGroup M, gaugeTransform e g A = B := by
  have hsmall : ∀ n : ℕ, dist (GaugeSpace.point (e := e) A hA) (GaugeSpace.point B hB) <
      1 / ((n : ℝ) + 1) := fun n => by rw [h, dist_self]; exact Nat.one_div_pos_of_nat
  choose g hg hgd using fun n => GaugeSpace.exists_gauge_of_dist_lt hA hB (hsmall n)
  have hto : ∀ a, TendstoUniformly (fun n => gaugeTransform e (g n) A a) (B a) atTop := fun a =>
    Metric.tendstoUniformly_iff.2 fun ε hε => by
      filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hε)] with n hn x
      rw [dist_eq_norm, norm_sub_rev]
      exact (hgd n a x).trans hn
  obtain ⟨-, -, g₀, hg₀, -, hfix⟩ := exists_subseq_gauge_tendstoUniformly hA hB hg hto
  exact ⟨g₀, hg₀, hfix⟩

end FarTopology.InstantonClosed

end
