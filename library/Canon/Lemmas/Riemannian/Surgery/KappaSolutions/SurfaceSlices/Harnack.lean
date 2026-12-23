/-
The Harnack inequality of an ancient flow, integrated along a minimal geodesic.
-/
import Canon.Lemmas.Riemannian.Geodesic.Segment
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarBounds
import Canon.Lemmas.Riemannian.Surgery.Harnack.KappaSolution

/-!
# Comparing the curvature at two times

Let `g t`, `t ≤ 0`, be a kappa solution of dimension at most three on a connected manifold, so
that Hamilton's trace Harnack inequality holds.

* `Riemannian.KappaSolutions.IsKappaSolution.rate_nonneg`: `∂R/∂t ≥ 0`, the last time included.
* `Riemannian.KappaSolutions.IsKappaSolution.scal_le_mul_exp`: for `s < u ≤ 0`,
  `R(z, s) ≤ R(x, u) exp (L² / (4 (u - s)))` when `x` is within `L` of `z` at the time `s`.
* `Riemannian.KappaSolutions.IsKappaSolution.scal_pos_of_le_three`: `R` is positive everywhere.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace KappaSolutions

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The trace Harnack inequality, read at the zero vector: the scalar curvature does not
decrease. -/
theorem IsKappaSolution.rate_nonneg (h : IsKappaSolution κ g) (hn : n ≤ 3) {t : ℝ} (ht : t ≤ 0)
    (x : M) : 0 ≤ Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x := by
  simpa using h.trace_harnack hn ht x 0

/-- Up to dimension three the scalar curvature is nondecreasing in time. -/
theorem IsKappaSolution.monotoneOn_scal_of_le_three (h : IsKappaSolution κ g) (hn : n ≤ 3)
    (x : M) : MonotoneOn (fun t => Global.scal (g t) x) (Iic 0) :=
  h.monotoneOn_scal fun _ ht => h.rate_nonneg hn ht x

/-- The rate of the scalar curvature along a curve moving with speed at most `a`, against the
Harnack inequality: `R exp (a² τ / 4)` does not decrease. -/
theorem IsKappaSolution.hasDerivAt_scal_comp (h : IsKappaSolution κ g)
    (hn : n ≤ 3) {τ a : ℝ} (hτ : τ < 0) {φ : ℝ → M} {v : EuclideanSpace ℝ (Fin n)}
    (hc : ContinuousAt φ τ)
    (hv : HasDerivAt (chartAt (EuclideanSpace ℝ (Fin n)) (φ τ) ∘ φ) v τ)
    (hspeed : Global.chartG (g τ) (φ τ) (Global.chartPt (φ τ)) v v ≤ a ^ 2) :
    ∃ d, HasDerivAt (fun σ => Global.scal (g σ) (φ σ)) d τ ∧
      0 ≤ d + a ^ 2 / 4 * Global.scal (g τ) (φ τ) := by
  set x := φ τ with hx
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hca : c ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  set y := Global.chartPt (n := n) x with hy
  have hyc : y ∈ c.target := Global.chartPt_mem x
  set F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q => Coord.scal (chartMetric (g q.1).inner c) q.2 with hF
  have hFs : ContDiffOn ℝ ∞ F (Iic 0 ×ˢ c.target) :=
    ((h.flow.isFlowOn_chart hca).isMetricFamilyOn h.flow.ordConnected
      h.flow.nontrivial).contDiffOn_scal
  have hD : HasFDerivAt F (fderiv ℝ F (τ, y)) (τ, y) :=
    ((hFs.differentiableOn (by simp)).differentiableAt
      (prod_mem_nhds (Iic_mem_nhds hτ) (c.open_target.mem_nhds hyc))).hasFDerivAt
  set D := fderiv ℝ F (τ, y)
  have hspace : HasFDerivAt (Coord.scal (chartMetric (g τ).inner c))
      (D.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))) y :=
    hD.comp y (hasFDerivAt_prodMk_right τ y)
  have heq : Global.scal (g τ) ∘ c.symm =ᶠ[𝓝 y] Coord.scal (chartMetric (g τ).inner c) := by
    filter_upwards [c.open_target.mem_nhds hyc] with z hz
    rw [Function.comp_apply, Global.scal_eq (g τ) hca (c.map_target hz), c.right_inv hz]
  have htime : D (1, 0) =
      Global.lap (g τ) (Global.scal (g τ)) x + 2 * Global.ricNormSq (g τ) x := by
    have h1 : HasDerivAt (fun σ => Coord.scal (chartMetric (g σ).inner c) y) (D (1, 0)) τ :=
      hD.comp_hasDerivAt (f := fun σ => (σ, y)) τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ y))
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)).unique
      ((h.flow.hasDerivWithinAt_scal (mem_Iic.2 hτ.le) x).hasDerivAt (Iic_mem_nhds hτ))
    show Global.scal (g σ) x = _
    rw [Global.scal_eq (g σ) hca (mem_chart_source _ x)]
    rfl
  have hpd : fderiv ℝ (Global.scal (g τ) ∘ c.symm) y v = D (0, v) := by
    rw [heq.fderiv_eq, hspace.fderiv]
    rfl
  have hd : HasDerivAt (fun σ => Global.scal (g σ) (φ σ)) (D (1, v)) τ := by
    have h2 : HasDerivAt (fun σ => F (σ, (c ∘ φ) σ)) (D (1, v)) τ :=
      hD.comp_hasDerivAt (f := fun σ => (σ, (c ∘ φ) σ)) τ ((hasDerivAt_id τ).prodMk hv)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hc.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source _ x))]
      with σ hσ
    exact Global.scal_eq (g σ) hca hσ
  refine ⟨_, hd, ?_⟩
  have hsplit : D (1, v) = D (1, 0) + D (0, v) := by rw [← map_add]; simp
  have hR := (h.nonneg τ hτ.le).scal_nonneg x
  have hrate := h.rate_nonneg hn hτ.le x
  have hcs : D (0, v) ^ 2 ≤ Global.gradInner (g τ) (Global.scal (g τ)) (Global.scal (g τ)) x *
      Global.chartG (g τ) x y v v := by
    rw [← hpd]
    exact Coord.sq_fderiv_le (Global.isMetricOn_chartG (g τ) x) hyc _ v
  have hsq : D (0, v) ^ 2 ≤
      (D (1, 0) + a ^ 2 / 4 * Global.scal (g τ) x) ^ 2 := by
    refine hcs.trans ((mul_le_mul_of_nonneg_left hspeed ?_).trans ?_)
    · exact Coord.gradInner_self_nonneg (Global.isMetricOn_chartG (g τ) x) hyc _
    · refine (mul_le_mul_of_nonneg_right (h.gradInner_scal_le hn hτ.le x) (sq_nonneg a)).trans ?_
      rw [htime]
      nlinarith [sq_nonneg (Global.lap (g τ) (Global.scal (g τ)) x
        + 2 * Global.ricNormSq (g τ) x - a ^ 2 / 4 * Global.scal (g τ) x)]
  rw [← htime] at hrate
  have := abs_le_of_sq_le_sq hsq (add_nonneg hrate (mul_nonneg (by positivity) hR))
  rw [hsplit]
  linarith [(abs_le.1 this).1]

/-- **The integrated Harnack inequality**: at an earlier time the curvature at a point within `L`
is at most `exp (L² / (4 (u - s)))` times the later curvature. -/
theorem IsKappaSolution.scal_le_mul_exp (h : IsKappaSolution κ g)
    (hn : n ≤ 3) {s u L : ℝ} (hsu : s < u) (hu : u ≤ 0) (hL : 0 ≤ L) {z x : M}
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
        ⟨(g s).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) z x ≤ ENNReal.ofReal L) :
    Global.scal (g s) z ≤ Global.scal (g u) x * Real.exp (L ^ 2 / (4 * (u - s))) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g s).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle (g s)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hsu' : 0 < u - s := sub_pos.2 hsu
  have hmono := h.monotoneOn_scal_of_le_three hn
  have hone : 1 ≤ Real.exp (L ^ 2 / (4 * (u - s))) := Real.one_le_exp (by positivity)
  rcases eq_or_ne z x with rfl | hne
  · exact ((hmono z (mem_Iic.2 (hsu.le.trans hu)) (mem_Iic.2 hu) hsu.le)).trans
      (le_mul_of_one_le_right ((h.nonneg u hu).scal_nonneg z) hone)
  set ℓ := (Manifold.riemannianEDist (𝓡 n) z x).toReal
  have htop : Manifold.riemannianEDist (𝓡 n) z x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have hℓ : Manifold.riemannianEDist (𝓡 n) z x = ENNReal.ofReal ℓ :=
    (ENNReal.ofReal_toReal htop).symm
  have hℓL : ℓ ≤ L := (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).2 hd |>.trans_eq
    (ENNReal.toReal_ofReal hL)
  have hℓ0 : 0 < ℓ := by
    refine ENNReal.toReal_pos (fun h0 => hne ?_) htop
    let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    exact edist_eq_zero.1 h0
  obtain ⟨γ, δ, hδ, hγ0, hγL, hγ, -⟩ := exists_minimal_geodesic (g s) hℓ0 hℓ
    (isCompact_setOf_riemannianEDist_le (g s) (h.isComplete s (hsu.le.trans hu)) z ℓ)
  set a := ℓ / (u - s) with ha
  set φ : ℝ → M := fun τ => γ ((τ - s) * a) with hφ
  have hmem : ∀ τ ∈ Icc s u, (τ - s) * a ∈ Ioo (-δ) (ℓ + δ) := fun τ hτ => by
    refine ⟨(neg_lt_zero.2 hδ).trans_le (mul_nonneg (sub_nonneg.2 hτ.1) (by positivity)), ?_⟩
    have : (τ - s) * a ≤ (u - s) * a :=
      mul_le_mul_of_nonneg_right (by linarith [hτ.2]) (by positivity)
    rw [ha, mul_div_cancel₀ _ hsu'.ne'] at this
    linarith
  have hφc : ∀ τ ∈ Icc s u, ContinuousAt φ τ := fun τ hτ =>
    ContinuousAt.comp (f := fun σ : ℝ => (σ - s) * a) (hγ _ (hmem τ hτ)).1.continuousAt
      (by fun_prop)
  set w : ℝ → ℝ := fun τ => Global.scal (g τ) (φ τ) * Real.exp (a ^ 2 / 4 * τ) with hw
  have hwc : ContinuousOn w (Icc s u) := by
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.comp (g := Function.uncurry fun t => Global.scal (g t))
      (f := fun τ => (τ, φ τ)) h.flow.continuousOn_scal ?_
      fun τ hτ => ⟨mem_Iic.2 (hτ.2.trans hu), mem_univ _⟩
    exact continuousOn_id.prodMk fun τ hτ => (hφc τ hτ).continuousWithinAt
  have hwd : ∀ τ ∈ Ioo s u, ∃ d, HasDerivAt w d τ ∧ 0 ≤ d := fun τ hτ => by
    have hτI := Ioo_subset_Icc_self hτ
    have hτ0 : τ < 0 := hτ.2.trans_le hu
    set c := chartAt (EuclideanSpace ℝ (Fin n)) (φ τ)
    set θ := (τ - s) * a with hθ
    have hsrc : γ θ ∈ c.source := mem_chart_source _ (φ τ)
    have hgeo := hγ θ (hmem τ hτI)
    obtain ⟨-, -, -, -, J, hθJ, -, hJ⟩ := hgeo.1.exists_chart (chart_mem_atlas _ (φ τ)) hsrc
    have hlin : HasDerivAt (fun σ : ℝ => (σ - s) * a) a τ := by
      simpa using ((hasDerivAt_id τ).sub_const s).mul_const a
    have hv : HasDerivAt (c ∘ φ) (a • deriv (c ∘ γ) θ) τ :=
      ((hJ.hasDerivAt θ hθJ).differentiableAt.hasDerivAt).scomp τ hlin
    have hspeed : Global.chartG (g τ) (φ τ) (Global.chartPt (φ τ)) (a • deriv (c ∘ γ) θ)
        (a • deriv (c ∘ γ) θ) ≤ a ^ 2 := by
      have h1 : chartMetric (g s).inner c (c (γ θ)) (deriv (c ∘ γ) θ) (deriv (c ∘ γ) θ) = 1 :=
        hgeo.2 c (chart_mem_atlas _ (φ τ)) hsrc
      have h2 : chartMetric (g τ).inner c (c (γ θ)) (deriv (c ∘ γ) θ) (deriv (c ∘ γ) θ) ≤
          chartMetric (g s).inner c (c (γ θ)) (deriv (c ∘ γ) θ) (deriv (c ∘ γ) θ) :=
        h.inner_le hτ.1.le hτ0.le _ _
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc a * (a * _) ≤ a * (a * 1) := by
            have : (0 : ℝ) ≤ a := by positivity
            gcongr
            exact h2.trans h1.le
        _ = a ^ 2 := by ring
    obtain ⟨d, hd', hd0⟩ := h.hasDerivAt_scal_comp hn hτ0 (hφc τ hτI) hv hspeed
    have he : HasDerivAt (fun σ => Real.exp (a ^ 2 / 4 * σ))
        (Real.exp (a ^ 2 / 4 * τ) * (a ^ 2 / 4)) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (a ^ 2 / 4)).exp
    refine ⟨_, hd'.mul he, ?_⟩
    have h3 : (0 : ℝ) ≤ Real.exp (a ^ 2 / 4 * τ) * (d + a ^ 2 / 4 * Global.scal (g τ) (φ τ)) :=
      mul_nonneg (Real.exp_nonneg _) hd0
    linarith
  have hwm : w s ≤ w u :=
    monotoneOn_of_deriv_nonneg (convex_Icc s u) hwc
      (by rw [interior_Icc]; exact fun τ hτ => (hwd τ hτ).choose_spec.1.differentiableAt
        |>.differentiableWithinAt)
      (by
        rw [interior_Icc]
        intro τ hτ
        obtain ⟨d, hd1, hd2⟩ := hwd τ hτ
        rwa [hd1.deriv])
      (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu.le
  have hs0 : φ s = z := by simp [hφ, hγ0]
  have hu0 : φ u = x := by simp [hφ, ha, mul_div_cancel₀ _ hsu'.ne', hγL]
  simp only [hw, hs0, hu0] at hwm
  rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub] at hwm
  refine hwm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ((h.nonneg u hu).scal_nonneg x))
  have e : a ^ 2 / 4 * u - a ^ 2 / 4 * s = ℓ ^ 2 / (4 * (u - s)) := by
    rw [ha]
    field_simp
  rw [e]
  gcongr

/-- On a connected manifold the scalar curvature is positive everywhere. -/
theorem IsKappaSolution.scal_pos_of_le_three (h : IsKappaSolution κ g)
    (hn : n ≤ 3) {t : ℝ} (ht : t ≤ 0) (x : M) : 0 < Global.scal (g t) x := by
  obtain ⟨z, hz⟩ := h.scal_pos (t - 1) (by linarith)
  have hfin : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
      ⟨(g (t - 1)).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) z x ≠ ⊤ := by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
      ⟨(g (t - 1)).toRiemannianMetric⟩
    have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle (g (t - 1))
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    have hclopen : IsClopen (Metric.eball z ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
    have hx : x ∈ Metric.eball z ⊤ := by
      rw [hclopen.eq_univ ⟨z, Metric.mem_eball_self ENNReal.zero_lt_top⟩]
      exact mem_univ x
    rw [Metric.mem_eball, edist_comm] at hx
    exact hx.ne
  have hle := h.scal_le_mul_exp hn (sub_one_lt t) ht ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hfin).ge
  exact pos_of_mul_pos_left (hz.trans_le hle) (Real.exp_nonneg _)

end KappaSolutions

end Riemannian
