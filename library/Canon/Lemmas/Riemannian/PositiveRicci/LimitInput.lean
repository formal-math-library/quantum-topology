/-
The hypotheses of the chartwise limit of a pinched Ricci flow.
-/
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBootstrap
import Canon.Lemmas.Riemannian.PositiveRicci.ChartBounds
import Canon.Lemmas.Riemannian.PositiveRicci.ChartInvariance
import Canon.Lemmas.Riemannian.PositiveRicci.IsotropicLimit
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions

/-!
# What the limit in a chart needs

For a pinched flow on `[0, T)` whose scalar curvature `R` is comparable with `ψ(t) = R(t, x₀)`,
which tends to infinity, with `R g` comparable with `g 0` and `|∇^k Rm|² ≤ C R^(k+2-d)`, in each
chart and near each of its points as `t → T`:

* `Riemannian.Global.IsPinchedFlow.tendstoUniformlyOn_logDeriv`: `dR/R` tends to zero;
* `Riemannian.Global.IsPinchedFlow.uniformCauchySeqOn_gamma`: all derivatives of the Christoffel
  symbols converge uniformly;
* `Riemannian.Global.IsPinchedFlow.tendsto_curvature_sub_isotropic`: the curvature differs from
  the isotropic one by a quantity that tends to zero.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter MeasureTheory
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

open Coord

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {T ρ d C L : ℝ}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- The scalar curvature and the metric of a pinched flow in a chart, against `ψ(t) = R(t, x₀)`
and the Euclidean product. -/
theorem Global.IsPinchedFlow.chart_bounds (h : Global.IsPinchedFlow g T ρ d C) (hL : 0 < L) (x₀ : M)
    (hcmp : ∀ t ∈ Ico 0 T, ∀ x, L⁻¹ * Global.scal (g t) x₀ ≤ Global.scal (g t) x ∧
      Global.scal (g t) x ≤ L * Global.scal (g t) x₀ ∧
      ∀ v, L⁻¹ * (g 0).inner x v v ≤ Global.scal (g t) x * (g t).inner x v v ∧
        Global.scal (g t) x * (g t).inner x v v ≤ L * (g 0).inner x v v)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) :
    (∀ t, ∀ y ∈ e.target,
      Coord.scal (chartMetric (g t).inner e) y = Global.scal (g t) (e.symm y)) ∧
    (∀ t ∈ Ico 0 T, ∀ y ∈ e.target, 0 < Coord.scal (chartMetric (g t).inner e) y) ∧
    (∀ K ⊆ e.target, IsCompact K → ∃ c > 0, ∀ t ∈ Ico 0 T, ∀ y ∈ K, ∀ v,
      c * ‖v‖ ^ 2 ≤ Coord.scal (chartMetric (g t).inner e) y * chartMetric (g t).inner e y v v ∧
        Coord.scal (chartMetric (g t).inner e) y * chartMetric (g t).inner e y v v ≤
          c⁻¹ * ‖v‖ ^ 2) ∧
    ∀ t ∈ Ico 0 T, ∀ y ∈ e.target, Coord.scal (chartMetric (g t).inner e) y ^ (-d) ≤
      L ^ d * Global.scal (g t) x₀ ^ (-d) := by
  set U := e.target
  set ψ := fun t => Global.scal (g t) x₀ with hψdef
  have hm : ∀ t, IsMetricOn (chartMetric (g t).inner e) U := fun t =>
    isMetricOn_chartMetric (g t) he
  have hsc : ∀ t, ∀ y ∈ U,
      Coord.scal (chartMetric (g t).inner e) y = Global.scal (g t) (e.symm y) := fun t y hy => by
    rw [Global.scal_eq (g t) he (e.map_target hy), e.right_inv hy]
  have hψpos : ∀ t ∈ Ico 0 T, 0 < ψ t := fun t ht => h.rho_pos.trans_le (h.rho_le_scal t ht x₀)
  have hscpos : ∀ t ∈ Ico 0 T, ∀ y ∈ U,
      0 < Coord.scal (chartMetric (g t).inner e) y := fun t ht y hy => by
    rw [hsc t y hy]; exact h.rho_pos.trans_le (h.rho_le_scal t ht _)
  -- bounds on a compact set of coordinates
  have hK : ∀ K ⊆ U, IsCompact K → ∃ c > 0, ∀ t ∈ Ico 0 T, ∀ y ∈ K, ∀ v,
      c * ‖v‖ ^ 2 ≤ Coord.scal (chartMetric (g t).inner e) y * chartMetric (g t).inner e y v v ∧
        Coord.scal (chartMetric (g t).inner e) y * chartMetric (g t).inner e y v v ≤
          c⁻¹ * ‖v‖ ^ 2 := by
    intro K hKU hKc
    obtain ⟨c, hc, hcb⟩ := exists_bounds_of_isMetricOn (isMetricOn_chartMetric (g 0) he) hKc hKU
    refine ⟨c / L, div_pos hc hL, fun t ht y hy v => ?_⟩
    obtain ⟨-, -, hv⟩ := hcmp t ht (e.symm y)
    have hv' := hv (mfderiv (𝓡 3) (𝓡 3) e.symm y v)
    have hg0 := hcb y hy v
    rw [hsc t y (hKU hy)]
    exact ⟨le_trans (by rw [div_mul_eq_mul_div, div_eq_inv_mul]
                        exact mul_le_mul_of_nonneg_left hg0.1 (inv_nonneg.2 hL.le)) hv'.1,
      hv'.2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hg0.2 hL.le) (by field_simp))⟩
  have hpow : ∀ t ∈ Ico 0 T, ∀ y ∈ U,
      Coord.scal (chartMetric (g t).inner e) y ^ (-d) ≤ L ^ d * ψ t ^ (-d) := by
    intro t ht y hy
    have h1 : L⁻¹ * ψ t ≤ Coord.scal (chartMetric (g t).inner e) y :=
      hsc t y hy ▸ (hcmp t ht (e.symm y)).1
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hL) (hψpos t ht)) h1
      (neg_nonpos.2 h.exponent_pos.le)).trans_eq ?_
    rw [Real.mul_rpow (inv_nonneg.2 hL.le) (hψpos t ht).le, Real.inv_rpow hL.le,
      Real.rpow_neg hL.le, inv_inv]
  exact ⟨hsc, hscpos, hK, hpow⟩

/-- The logarithmic derivative of the scalar curvature tends to zero uniformly near each point. -/
theorem Global.IsPinchedFlow.tendstoUniformlyOn_logDeriv (h : Global.IsPinchedFlow g T ρ d C)
    (hT : 0 < T) (hL : 0 < L) (x₀ : M)
    (hψ : Tendsto (fun t => Global.scal (g t) x₀) (𝓝[<] T) atTop)
    (hcmp : ∀ t ∈ Ico 0 T, ∀ x, L⁻¹ * Global.scal (g t) x₀ ≤ Global.scal (g t) x ∧
      Global.scal (g t) x ≤ L * Global.scal (g t) x₀ ∧
      ∀ v, L⁻¹ * (g 0).inner x v v ≤ Global.scal (g t) x * (g t).inner x v v ∧
        Global.scal (g t) x * (g t).inner x v v ≤ L * (g 0).inner x v v)
    (hD : ∀ k : ℕ, 1 ≤ k → ∃ C', ∀ t ∈ Ico 0 T, ∀ x,
      Global.derivSq (g t) k x ≤ C' * Global.scal (g t) x ^ (k + 2 - d))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) :
    ∀ y ∈ e.target, ∃ V ∈ 𝓝 y, TendstoUniformlyOn
      (fun t z => (Coord.scal (chartMetric (g t).inner e) z)⁻¹ •
        fderiv ℝ (Coord.scal (chartMetric (g t).inner e)) z) 0 (𝓝[<] T) V := by
  obtain ⟨hsc, hscpos, hK, hpow⟩ := h.chart_bounds hL x₀ hcmp he
  set U := e.target
  set ψ := fun t => Global.scal (g t) x₀ with hψdef
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using ⟨ht.1.le, ht.2⟩
  have hm : ∀ t, IsMetricOn (chartMetric (g t).inner e) U := fun t =>
    isMetricOn_chartMetric (g t) he
  have hψpos : ∀ t ∈ Ico 0 T, 0 < ψ t := fun t ht => h.rho_pos.trans_le (h.rho_le_scal t ht x₀)
  have hdecay : Tendsto (fun t => ψ t ^ (-d)) (𝓝[<] T) (𝓝 0) :=
    (tendsto_rpow_neg_atTop h.exponent_pos).comp hψ
  obtain ⟨A₁, hA₁⟩ := hD 1 le_rfl
  set Cg : ℝ := ((3 : ℕ) : ℝ) ^ 4
  intro y hy
  obtain ⟨K, hKy, hKU, hKc⟩ := local_compact_nhds (e.open_target.mem_nhds hy)
  obtain ⟨c, hc, hcb⟩ := hK K hKU hKc
  refine ⟨K, hKy, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  set B := max (max Cg 0 * max A₁ 0 * c⁻¹ * L ^ d) 0 with hB
  have hlim : Tendsto (fun t => 3 * √(B * ψ t ^ (-d))) (𝓝[<] T) (𝓝 0) := by
    simpa using ((hdecay.const_mul B).sqrt).const_mul (3 : ℝ)
  filter_upwards [hev, hlim.eventually_lt_const hε] with t ht hlt z hz
  rw [Pi.zero_apply, dist_zero_left]
  refine (norm_inv_smul_fderiv_le fun i => Real.abs_le_sqrt ?_).trans_lt hlt
  have hR := hscpos t ht z (hKU hz)
  have h1 : Coord.derivSq (chartMetric (g t).inner e) 1 z ≤
      max A₁ 0 * Coord.scal (chartMetric (g t).inner e) z ^ (3 - d) := by
    have h2 := hA₁ t ht (e.symm z)
    rw [Global.derivSq_eq _ he (e.map_target (hKU hz)), e.right_inv (hKU hz),
      ← hsc t z (hKU hz)] at h2
    refine h2.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hR.le _)))
    norm_num
  have h3 : Coord.gradInner (chartMetric (g t).inner e) (Coord.scal (chartMetric (g t).inner e))
      (Coord.scal (chartMetric (g t).inner e)) z ≤
      max Cg 0 * max A₁ 0 * Coord.scal (chartMetric (g t).inner e) z ^ (3 - d) :=
    ((gradInner_scal_le_derivSq_one (hm t) (hKU hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (compSq_nonneg (hm t) (hKU hz) _))).trans
      (le_of_le_of_eq (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) (by ring))
  refine (sq_pd_div_le (hm t) (hKU hz) hR h3 (fun v => (hcb t ht z hz v).2) i).trans ?_
  calc _ ≤ max Cg 0 * max A₁ 0 * c⁻¹ * (L ^ d * ψ t ^ (-d)) :=
        mul_le_mul_of_nonneg_left (hpow t ht z (hKU hz)) (by positivity)
    _ ≤ B * ψ t ^ (-d) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (hψpos t ht).le _)

/-- All derivatives of the Christoffel symbols converge uniformly near each point. -/
theorem Global.IsPinchedFlow.uniformCauchySeqOn_gamma (h : Global.IsPinchedFlow g T ρ d C)
    (hT : 0 < T) (hL : 0 < L) (x₀ : M)
    (hψ : Tendsto (fun t => Global.scal (g t) x₀) (𝓝[<] T) atTop)
    (hcmp : ∀ t ∈ Ico 0 T, ∀ x, L⁻¹ * Global.scal (g t) x₀ ≤ Global.scal (g t) x ∧
      Global.scal (g t) x ≤ L * Global.scal (g t) x₀ ∧
      ∀ v, L⁻¹ * (g 0).inner x v v ≤ Global.scal (g t) x * (g t).inner x v v ∧
        Global.scal (g t) x * (g t).inner x v v ≤ L * (g 0).inner x v v)
    (hψi : IntegrableOn (fun t => Global.scal (g t) x₀ ^ (1 - d / 2)) (Ico 0 T))
    (hD : ∀ k : ℕ, 1 ≤ k → ∃ C', ∀ t ∈ Ico 0 T, ∀ x,
      Global.derivSq (g t) k x ≤ C' * Global.scal (g t) x ^ (k + 2 - d))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) :
    ∀ y ∈ e.target, ∃ V ∈ 𝓝 y, ∀ k a b c, UniformCauchySeqOn
      (fun t => iteratedFDeriv ℝ k (Coord.gamma (chartMetric (g t).inner e) a b c)) (𝓝[<] T) V := by
  obtain ⟨hsc, hscpos, hK, hpow⟩ := h.chart_bounds hL x₀ hcmp he
  set U := e.target
  set ψ := fun t => Global.scal (g t) x₀ with hψdef
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using ⟨ht.1.le, ht.2⟩
  have hm : ∀ t, IsMetricOn (chartMetric (g t).inner e) U := fun t =>
    isMetricOn_chartMetric (g t) he
  have hψpos : ∀ t ∈ Ico 0 T, 0 < ψ t := fun t ht => h.rho_pos.trans_le (h.rho_le_scal t ht x₀)
  have hdecay : Tendsto (fun t => ψ t ^ (-d)) (𝓝[<] T) (𝓝 0) :=
    (tendsto_rpow_neg_atTop h.exponent_pos).comp hψ
  intro y hy
  obtain ⟨K, hKy, hKU, hKc⟩ := local_compact_nhds (e.open_target.mem_nhds hy)
  obtain ⟨c, hc, hcb⟩ := hK K hKU hKc
  have hBk : ∀ k, 1 ≤ k → ∃ B, ∀ t ∈ Ico 0 T, ∀ z ∈ K,
      Coord.derivSq (chartMetric (g t).inner e) k z ≤ B * ψ t ^ (k + 2 - d) := by
    intro k hk
    obtain ⟨A, hA⟩ := hD k hk
    refine ⟨max A 0 * L ^ (k + 2 - d), fun t ht z hz => ?_⟩
    have h2 := hA t ht (e.symm z)
    rw [Global.derivSq_eq _ he (e.map_target (hKU hz)), e.right_inv (hKU hz),
      ← hsc t z (hKU hz)] at h2
    have hR := hscpos t ht z (hKU hz)
    refine h2.trans ((mul_le_mul_of_nonneg_right (le_max_left _ 0)
      (Real.rpow_nonneg hR.le _)).trans ?_)
    rw [mul_assoc, ← Real.mul_rpow hL.le (hψpos t ht).le]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le ?_ ?_) (le_max_right _ _)
    · exact hsc t z (hKU hz) ▸ (hcmp t ht _).2.1
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [h.exponent_le]
  choose B hB using hBk
  set C₀ := max (L * c⁻¹) (max L⁻¹ 1 + ρ⁻¹) with hC₀
  have hC₁ : L * c⁻¹ ≤ C₀ := le_max_left _ _
  have hC₀pos : 0 < C₀ := (mul_pos hL (inv_pos.2 hc)).trans_le hC₁
  refine ⟨K, hKy, fun k a b c' => ?_⟩
  refine Coord.uniformCauchySeqOn_gamma (ψ := ψ) (C₀ := C₀) (B := fun k => if hk : 1 ≤ k then B k hk
    else 0) hT hC₀pos (by linarith [h.exponent_le]) (h.flow.isFlowOn_chart he) hKc hKU ?_ hψi ?_
    ?_ ?_
    k a b c'
  · intro t ht
    refine le_trans ?_ (h.rho_le_scal t ht x₀)
    exact inv_le_of_inv_le₀ h.rho_pos
      (le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _))
  · intro t ht z hz v
    have h1 : Coord.scal (chartMetric (g t).inner e) z ≤ L * ψ t :=
      hsc t z (hKU hz) ▸ (hcmp t ht _).2.1
    have h2 := (hcb t ht z hz v).1
    have h3 : 0 ≤ chartMetric (g t).inner e z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((hm t).pos z (hKU hz) v hv).le
    calc C₀⁻¹ * ‖v‖ ^ 2 ≤ (L * c⁻¹)⁻¹ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hL (inv_pos.2 hc)) hC₁) (sq_nonneg _)
      _ = L⁻¹ * (c * ‖v‖ ^ 2) := by rw [mul_inv, inv_inv]; ring
      _ ≤ L⁻¹ * (L * ψ t * chartMetric (g t).inner e z v v) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h1 h3))
            (inv_nonneg.2 hL.le)
      _ = ψ t * chartMetric (g t).inner e z v v := by field_simp
  · intro t ht z hz v
    have h1 : ψ t ≤ L * Coord.scal (chartMetric (g t).inner e) z := by
      rw [hsc t z (hKU hz), ← inv_mul_le_iff₀ hL]; exact (hcmp t ht _).1
    have h3 : 0 ≤ chartMetric (g t).inner e z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      · exact ((hm t).pos z (hKU hz) v hv).le
    calc ψ t * chartMetric (g t).inner e z v v ≤
          L * Coord.scal (chartMetric (g t).inner e) z * chartMetric (g t).inner e z v v :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ L * (c⁻¹ * ‖v‖ ^ 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcb t ht z hz v).2 hL.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _)
  · intro k hk t ht z hz
    simp only [dif_pos hk]
    exact hB k hk t ht z hz

/-- The curvature differs from the isotropic one by a quantity that tends to zero. -/
theorem Global.IsPinchedFlow.tendsto_curvature_sub_isotropic (h : Global.IsPinchedFlow g T ρ d C)
    (hT : 0 < T) (hL : 0 < L) (x₀ : M)
    (hψ : Tendsto (fun t => Global.scal (g t) x₀) (𝓝[<] T) atTop)
    (hcmp : ∀ t ∈ Ico 0 T, ∀ x, L⁻¹ * Global.scal (g t) x₀ ≤ Global.scal (g t) x ∧
      Global.scal (g t) x ≤ L * Global.scal (g t) x₀ ∧
      ∀ v, L⁻¹ * (g 0).inner x v v ≤ Global.scal (g t) x * (g t).inner x v v ∧
        Global.scal (g t) x * (g t).inner x v v ≤ L * (g 0).inner x v v)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M) :
    ∀ y ∈ e.target, ∀ u v w, Tendsto (fun t => curvature (chartMetric (g t).inner e) y u v w -
      (1 / 6 * Coord.scal (chartMetric (g t).inner e) y) •
        (chartMetric (g t).inner e y v w • u - chartMetric (g t).inner e y u w • v))
      (𝓝[<] T) (𝓝 0) := by
  obtain ⟨hsc, hscpos, hK, hpow⟩ := h.chart_bounds hL x₀ hcmp he
  set U := e.target
  set ψ := fun t => Global.scal (g t) x₀ with hψdef
  have hev : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using ⟨ht.1.le, ht.2⟩
  have hm : ∀ t, IsMetricOn (chartMetric (g t).inner e) U := fun t =>
    isMetricOn_chartMetric (g t) he
  have hψpos : ∀ t ∈ Ico 0 T, 0 < ψ t := fun t ht => h.rho_pos.trans_le (h.rho_le_scal t ht x₀)
  have hdecay : Tendsto (fun t => ψ t ^ (-d)) (𝓝[<] T) (𝓝 0) :=
    (tendsto_rpow_neg_atTop h.exponent_pos).comp hψ
  intro y hy u v w
  obtain ⟨c, hc, hcb⟩ := hK {y} (singleton_subset_iff.2 hy) isCompact_singleton
  refine squeeze_zero_norm'
    (a := fun t => √(16 * max C 0 / c ^ 4 * (‖u‖ * ‖v‖ * ‖w‖) ^ 2 * L ^ d * ψ t ^ (-d))) ?_ ?_
  · filter_upwards [hev] with t ht
    rw [show (1 / 6 : ℝ) * Coord.scal (chartMetric (g t).inner e) y =
      Coord.scal (chartMetric (g t).inner e) y / 6 by ring]
    refine Real.le_sqrt_of_sq_le ?_
    have hP : Coord.tfSq (chartMetric (g t).inner e) y ≤
        max C 0 * Coord.scal (chartMetric (g t).inner e) y ^ (2 - d) := by
      have h2 := h.tfSq_le t ht (e.symm y)
      rw [Global.tfSq_eq _ he (e.map_target hy), e.right_inv hy, ← hsc t y hy] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (hscpos t ht y hy).le _))
    refine (norm_curvature_sub_isotropic_le (hm t) hy (hscpos t ht y hy) hc hP
      (fun z => (hcb t ht y rfl z).1) (fun z => (hcb t ht y rfl z).2) u v w).trans ?_
    rw [mul_assoc _ (L ^ d) (ψ t ^ (-d))]
    exact mul_le_mul_of_nonneg_left (hpow t ht y hy) (by positivity)
  · simpa using (hdecay.const_mul
      (16 * max C 0 / c ^ 4 * (‖u‖ * ‖v‖ * ‖w‖) ^ 2 * L ^ d)).sqrt

end Riemannian
