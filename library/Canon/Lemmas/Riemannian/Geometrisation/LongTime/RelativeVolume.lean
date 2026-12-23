/-
Volume of small balls near a thick point, across surgeries.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HyperbolicBall
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.History
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.UniformCoordinates
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Entropy.Local.Volume

/-!
# Relative bounds of the volume

Where, at a scale `r₀`, a small ball has definite volume and the derivatives of the curvature are
bounded backwards in time, normal coordinates carry metrics within the factor `2` of a multiple of
the inner product for a time backwards that is a definite multiple of `r₀²`, with bounded first
derivatives and scalar curvature.  The entropy is localised in these coordinates, so that every
ball of bounded curvature within a multiple of `r₀` has definite volume.

* `Riemannian.Surgery.exists_normalCoordinates`: normal coordinates at a scale.
* `Riemannian.Surgery.History.exists_coordinatesNearIdentity`: the coordinates.
* `Riemannian.Surgery.History.exists_le_volume_ball_near`: the volume of the balls near the point.

Route: the local entropy across surgeries in place of the reduced volume.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Bundle

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A form within `1/4` of the inner product is between `3/4` and `5/4` of it. -/
private theorem apply_bounds_of_dist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A I : E →L[ℝ] E →L[ℝ] ℝ} (hI : ∀ w, I w w = ‖w‖ ^ 2) (hA : ‖A - I‖ ≤ 1 / 4) (w : E) :
    3 / 4 * ‖w‖ ^ 2 ≤ A w w ∧ A w w ≤ 5 / 4 * ‖w‖ ^ 2 := by
  have h : |A w w - ‖w‖ ^ 2| ≤ 1 / 4 * ‖w‖ * ‖w‖ := by
    rw [← hI w, show A w w - I w w = (A - I) w w from rfl, ← Real.norm_eq_abs]
    exact ((A - I).le_opNorm₂ w w).trans (by gcongr)
  rw [mul_assoc, ← sq] at h
  constructor <;> linarith [abs_le.1 h]

/-- The pullback of a multiple of a metric. -/
private theorem smul_pullback_eq {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    {c : ℝ} (hc : 0 < c) (φ : Space 3 → M) (z : Space 3) :
    c • pullback g φ z = comapForm φ (scaleMetric g c) z := by
  ext u w
  exact (scaleMetric_inner hc (φ z) _ _).symm

/-- A map scaled to the unit ball. -/
private theorem exists_scaled_ball {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M] {ψ : Space 3 → M} {ρ : ℝ} (hρ : 0 < ρ)
    (hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ (Metric.ball 0 ρ))
    (hi : ∀ z ∈ Metric.ball (0 : Space 3) ρ, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ z)) :
    ∃ A : Space 3 → Space 3, ContDiff ℝ ∞ A ∧
      (∀ z, HasFDerivAt A (ρ • ContinuousLinearMap.id ℝ (Space 3)) z) ∧ A 0 = 0 ∧
      MapsTo A (Metric.ball 0 1) (Metric.ball 0 ρ) ∧ A '' Metric.ball 0 1 = Metric.ball 0 ρ ∧
      InjOn A (Metric.ball 0 1) ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ψ ∘ A) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : Space 3) 1, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ A) z) := by
  have hA : ContDiff ℝ ∞ (fun z : Space 3 => ρ • z) := contDiff_id.const_smul ρ
  have hA' : ∀ z, HasFDerivAt (fun z : Space 3 => ρ • z)
      (ρ • ContinuousLinearMap.id ℝ (Space 3)) z := fun z => (hasFDerivAt_id z).const_smul ρ
  have hAU : MapsTo (fun z : Space 3 => ρ • z) (Metric.ball 0 1) (Metric.ball 0 ρ) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hz
  refine ⟨_, hA, hA', smul_zero ρ, hAU, hAU.image_subset.antisymm fun x hx => ⟨ρ⁻¹ • x, ?_,
    smul_inv_smul₀ hρ.ne' x⟩, (smul_right_injective (Space 3) hρ.ne').injOn,
    hψ.comp hA.contMDiff.contMDiffOn hAU, fun z hz => ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
      inv_mul_lt_one₀ hρ]
    exact mem_ball_zero_iff.1 hx
  · rw [(((hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds (hAU hz))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp z (hasMFDerivAt_iff_hasFDerivAt.2 (hA' z))).mfderiv]
    exact (hi _ (hAU hz)).comp (smul_right_injective (Space 3) hρ.ne')

/-- The scalar curvature at the scale `c` from the square of the norm of the curvature. -/
private theorem mul_abs_scal_le {G : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)}
    (hG : IsMetricOn G U) {z : Space 3} (hz : z ∈ U) {c B : ℝ} (hc : 0 ≤ c)
    (hB : c ^ 2 * Coord.derivSq G 0 z ≤ B) : c * |Coord.scal G z| ≤ 9 * √B := by
  refine (mul_le_mul_of_nonneg_left (Coord.abs_scal_le hG hz) hc).trans ?_
  rw [Coord.curvatureNormSq_eq_derivSq_zero hG hz]
  have h := Real.sqrt_le_sqrt hB
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at h
  push_cast
  linarith

/-- Bounds of a form read through a scaling of the coordinates. -/
private theorem scaled_bounds {F G G₁ : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
    {A : Space 3 → Space 3} {ρ s C : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) {z : Space 3}
    (hA : HasFDerivAt A (ρ • ContinuousLinearMap.id ℝ (Space 3)) z)
    (hF : F =ᶠ[𝓝 z] fun x => s • G (A x)) (hd : DifferentiableAt ℝ G (A z))
    (hC : ‖fderiv ℝ G (A z)‖ ≤ C)
    (h1 : ∀ w, G₁ (A z) w w ≤ 4 / 3 * G (A z) w w) (h2 : ∀ w, G (A z) w w ≤ 4 / 3 * G₁ (A z) w w)
    (h3 : ∀ w, 3 / 4 * ‖w‖ ^ 2 ≤ G₁ (A z) w w ∧ G₁ (A z) w w ≤ 5 / 4 * ‖w‖ ^ 2) :
    (∀ w, s / 2 * ‖w‖ ^ 2 ≤ F z w w ∧ F z w w ≤ 2 * s * ‖w‖ ^ 2) ∧
      ‖fderiv ℝ F z‖ ≤ C * ρ * s := by
  refine ⟨fun w => ?_, ?_⟩
  · rw [hF.self_of_nhds]
    simp only [smul_apply, smul_eq_mul]
    have hsw : 0 ≤ s * ‖w‖ ^ 2 := by positivity
    constructor
    · linarith [mul_le_mul_of_nonneg_left (h1 w) hs, mul_le_mul_of_nonneg_left (h3 w).1 hs]
    · linarith [mul_le_mul_of_nonneg_left (h2 w) hs, mul_le_mul_of_nonneg_left (h3 w).2 hs]
  · have hD : HasFDerivAt (fun x => s • G (A x))
        (s • (fderiv ℝ G (A z)).comp (ρ • ContinuousLinearMap.id ℝ (Space 3))) z :=
      (hd.hasFDerivAt.comp z hA).fun_const_smul _
    rw [hF.fderiv_eq, hD.fderiv, norm_smul, Real.norm_of_nonneg hs, mul_comm (C * ρ)]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hC ?_ (norm_nonneg _) ((norm_nonneg _).trans hC))) hs
    rw [norm_smul, Real.norm_of_nonneg hρ]
    exact mul_le_of_le_one_right hρ ContinuousLinearMap.norm_id_le

set_option maxSynthPendingDepth 5 in
/-- Normal coordinates at a scale: near the centre the metric at that scale is within `1/4` of
the inner product and has bounded derivatives. -/
theorem exists_normalCoordinates : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {r v : ℝ} (B : ℕ → ℝ), 0 < r → 0 < v → B 0 * r ^ 4 ≤ c₀ →
    ∃ ρ > 0, ρ ≤ r ∧ ∃ k : ℕ → ℝ, ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (r₀ : ℝ), 0 < r₀ → ∀ y : M,
      ENNReal.ofReal (v * r₀ ^ 3) ≤
        Riemannian.volumeMeasure g (Riemannian.ball g y (r * r₀ / 8)) →
      (∀ m, ∀ x ∈ Riemannian.ball g y (r * r₀), (r₀ ^ 2) ^ (2 + m) * Global.derivSq g m x ≤ B m) →
      ∃ ψ : Space 3 → M, ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ (Metric.ball 0 ρ) ∧ ψ 0 = y ∧
        InjOn ψ (Metric.ball 0 ρ) ∧
        (∀ z ∈ Metric.ball (0 : Space 3) ρ, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ z)) ∧
        MapsTo ψ (Metric.ball 0 ρ) (Riemannian.ball g y (r * r₀)) ∧
        Riemannian.ball g y (ρ * r₀) ⊆ ψ '' Metric.ball 0 ρ ∧
        ∀ z ∈ Metric.ball (0 : Space 3) ρ,
          (∀ w, 3 / 4 * ‖w‖ ^ 2 ≤ ((r₀ ^ 2)⁻¹ • pullback g ψ z) w w ∧
            ((r₀ ^ 2)⁻¹ • pullback g ψ z) w w ≤ 5 / 4 * ‖w‖ ^ 2) ∧
          ∀ l, ‖iteratedFDeriv ℝ l (fun x => (r₀ ^ 2)⁻¹ • pullback g ψ x) z‖ ≤ k l := by
  obtain ⟨c₁, hc₁, hnormal⟩ := exists_isNormalMapOn_bounds 3
  obtain ⟨c₂, hc₂, hinjOn⟩ := exists_injOn_isNormalMapOn 3
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {r v} B hr hv hB => ?_⟩
  obtain ⟨k, hk⟩ := hnormal r B (hB.trans (min_le_left _ _))
  obtain ⟨ι, hι, hιr, hinj⟩ := hinjOn r B v hr hv (hB.trans (min_le_right _ _))
  set ρ := min ι (1 / (4 * (|k 1| + 1)))
  have hρ : 0 < ρ := lt_min hι (by positivity)
  have hρι : ρ ≤ ι := min_le_left _ _
  have hρr : ρ ≤ r := hρι.trans hιr
  have hρk : |k 1| * ρ ≤ 1 / 4 := by
    have h : ρ * (4 * (|k 1| + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  refine ⟨ρ, hρ, hρr, k, fun {M} _ _ _ _ _ _ _ g r₀ hr₀ y hvol hR => ?_⟩
  have hci : 0 < (r₀ ^ 2)⁻¹ := by positivity
  have hsc : √(r₀ ^ 2)⁻¹ = r₀⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hr₀.le]
  set g' := scaleMetric g (r₀ ^ 2)⁻¹
  have hball : ∀ s, Riemannian.ball g' y s = Riemannian.ball g y (s * r₀) := fun s => by
    rw [← ball_scaleMetric hci y (s * r₀), hsc]
    congr 1
    field_simp
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g'.toRiemannianMetric⟩
  have hlast : ∀ m x, Manifold.riemannianEDist (𝓡 3) y x < ENNReal.ofReal r →
      Global.derivSq g' m x ≤ B m := fun m x hx => by
    rw [Global.derivSq_scaleMetric hci, inv_pow, inv_inv]
    refine hR m x ?_
    rw [← hball r]
    exact hx
  have hK : IsCompact {x | Manifold.riemannianEDist (𝓡 3) y x ≤ ENNReal.ofReal r} := by
    have : IsContinuousRiemannianBundle (Space 3)
        (fun x : M => TangentSpace (𝓡 3) x) := isContinuousRiemannianBundle g'
    let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) _
    exact (isClosed_le (continuous_const.edist continuous_id) continuous_const).isCompact
  have hvol' : ENNReal.ofReal v ≤
      Riemannian.volumeMeasure g' (Riemannian.ball g' y (r / 8)) := by
    rw [hball, div_mul_eq_mul_div, volumeMeasure_scaleMetric hci, hsc,
      MeasureTheory.Measure.smul_apply, smul_eq_mul]
    refine le_trans ?_ (mul_le_mul_right hvol _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg _ (by field_simp))
  obtain ⟨ψ, hψ⟩ := exists_isNormalMapOn g' y hK
  obtain ⟨-, hb⟩ := hk g' y ψ hψ hlast
  have hsub := Metric.ball_subset_ball (x := (0 : Space 3)) hρr
  set G₁ : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := fun z => comapForm ψ g' z
  have hlastG : ∀ z ∈ Metric.ball (0 : Space 3) ρ, ∀ w,
      3 / 4 * ‖w‖ ^ 2 ≤ G₁ z w w ∧ G₁ z w w ≤ 5 / 4 * ‖w‖ ^ 2 := fun z hz w => by
    refine apply_bounds_of_dist_le (I := G₁ 0)
      (fun a => (hψ.isometry_zero a a).trans (real_inner_self_eq_norm_sq a)) ?_ w
    refine ((convex_ball (0 : Space 3) ρ).norm_image_sub_le_of_norm_fderiv_le (C := |k 1|)
      (fun x hx => ((hψ.contDiffOn_comapForm.contDiffAt
        (Metric.isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp)))
      (fun x hx => ?_) (Metric.mem_ball_self hρ) hz).trans ?_
    · refine le_trans ?_ (le_abs_self (k 1))
      exact le_of_eq_of_le (norm_iteratedFDeriv_one _).symm ((hb x (hsub hx)).2.2 1).1
    · rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hz).le (abs_nonneg _)).trans hρk
  refine ⟨ψ, hψ.contMDiffOn.mono hsub, hψ.map_zero,
    (hinj _ g' y ψ hψ hK hlast hvol').mono (Metric.ball_subset_ball hρι),
    fun z hz => (hb z (hsub hz)).1, fun z hz => ?_, ?_, fun z hz => ⟨fun w => ?_, fun l => ?_⟩⟩
  · rw [← hball r]
    exact (hψ.riemannianEDist_le (hsub hz)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr).2 ((mem_ball_zero_iff.1 hz).trans_le hρr))
  · rw [← hball ρ]
    exact hψ.ball_subset_image hK hρr
  · rw [smul_pullback_eq g hci]
    exact hlastG z hz w
  · rw [funext (smul_pullback_eq g hci ψ)]
    exact ((hb z (hsub hz)).2.2 l).1

/-- The family at the scale `c` about `t₀`, in the time of that scale. -/
private theorem exists_scaledFlow {P : SurgeryParams} {S : Stage.{u}} {H : History S}
    (h : H.IsBubblingOff P) {c τ t₀ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    (ht₀ : t₀ ∈ Icc S.start S.finish) {U : Set (Space 3)} (hU : IsOpen U)
    {ψ : Space 3 → S.space.carrier} (hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U)
    (hψi : ∀ z ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ z))
    (hun : ∀ z ∈ U, H.IsUnscathed (t₀ - τ * c) (ψ z)) {B : ℕ → ℝ}
    (hR : ∀ m, ∀ t ∈ Icc (t₀ - τ * c) t₀, ∀ z ∈ U,
      c ^ (2 + m) * Coord.derivSq (H.family ψ t) m z ≤ B m) :
    ∃ G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ,
      Coord.IsFlowOn G (Icc (0 - τ) 0) U ∧
      (∀ z, G 0 z = c⁻¹ • pullback (S.metric t₀) ψ z) ∧
      (∀ m, ∀ u ∈ Icc (0 - τ) 0, ∀ z ∈ U, Coord.derivSq (G u) m z ≤ B m) ∧
      ∀ u ∈ Icc (0 - τ) 0, G u = fun z => c⁻¹ • H.family ψ (c * u + t₀) z := by
  have hF := h.isFlowOn_family hU hψ hψi hun
  have hG := (hF.comp_add (d := t₀) (J := Icc (-(τ * c)) 0) fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht₀.2]⟩).scale (J := Icc (0 - τ) 0) hc
    fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  set G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ :=
    fun u z => c⁻¹ • H.family ψ (max (t₀ - τ * c) (c * u + t₀)) z with hG_def
  have hmax : ∀ u ∈ Icc (0 - τ) 0, max (t₀ - τ * c) (c * u + t₀) = c * u + t₀ := fun u hu =>
    max_eq_right (by nlinarith [hu.1])
  refine ⟨G, hG, fun z => ?_, fun m u hu z hz => ?_, fun u hu => ?_⟩
  · simp only [hG_def, mul_zero, zero_add, max_eq_right (sub_le_self t₀ (mul_nonneg hτ hc.le)),
      H.family_eq_of_start_le ht₀.1]
  · have hm := hF.isMetricOn (c * u + t₀)
    simp only [hG_def, hmax u hu] at hm ⊢
    rw [Coord.derivSq_smul (inv_pos.2 hc) hm hz, inv_pow, inv_inv]
    exact hR m _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩ z hz
  · funext z
    simp only [hG_def, hmax u hu]

/-- Backwards over a short time the forms of a flow with bounded curvature change by at most the
factor `4/3`. -/
private theorem exists_le_mul_backwards {τ : ℝ} (hτ : 0 < τ) (b : ℝ) : ∃ τ₁ ∈ Ioc 0 τ,
    ∀ {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)},
      Coord.IsFlowOn G (Icc (0 - τ) 0) U →
      (∀ u ∈ Icc (0 - τ) 0, ∀ z ∈ U, Coord.derivSq (G u) 0 z ≤ b) →
      ∀ z ∈ U, ∀ u ∈ Icc (0 - τ₁) 0, ∀ u' ∈ Icc (0 - τ₁) 0, ∀ w,
        G u' z w w ≤ 4 / 3 * G u z w w := by
  obtain ⟨q, hq, hqb⟩ := Coord.exists_compSq_covIter_ricComp_le 3 0
  set σ := √(q * |b|)
  set τ₁ := min τ (1 / (16 * (σ + 1)))
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hτ₁ : 0 < τ₁ := lt_min hτ (by positivity)
  have hτ₁τ : τ₁ ≤ τ := min_le_left _ _
  have he : Real.exp (2 * σ * τ₁) ≤ 4 / 3 := by
    have h : τ₁ * (16 * (σ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h1 : 2 * σ * τ₁ ≤ 1 / 8 := by linarith [hτ₁.le]
    refine (Real.exp_le_exp.2 h1).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num)
      (by norm_num)).trans ?_)
    norm_num
  refine ⟨τ₁, ⟨hτ₁, hτ₁τ⟩, fun {G U} hG hderiv z hz u hu u' hu' w => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 - τ) 0 := right_mem_Icc.2 (by linarith)
  have hI : Icc (0 - τ₁) 0 ⊆ Icc (0 - τ) 0 := Icc_subset_Icc_left (by linarith)
  have hric : ∀ s ∈ Icc (0 - τ₁) 0,
      Coord.compSq (G s) (Coord.ricComp (G s)) z ≤ q * |b| := fun s hs =>
    (hqb G _ _ hG ordConnected_Icc (nontrivial_of_mem_mem_ne
      (left_mem_Icc.2 (by linarith)) h0 (by linarith)) s (hI hs) z hz).trans
      (mul_le_mul_of_nonneg_left ((hderiv s (hI hs) z hz).trans (le_abs_self _)) hq)
  refine (hG.apply_le_exp_mul hI hz hric hu hu' w).trans ?_
  refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
    (abs_sub_le_iff.2 ⟨by linarith [hu.1, hu'.2], by linarith [hu.2, hu'.1]⟩)
    (by positivity))).trans he) ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact ((hG.isMetricOn u).pos z hz w hw).le

set_option maxSynthPendingDepth 5 in
/-- **Coordinates near the identity.** For `r`, `v`, `τ`, `B` there are `ρ`, `τ₁` and `K` such
that at every scale `r₀` and time `t₀` of the last stage: if the ball of radius `r r₀ / 8` about
`y` has volume at least `v r₀³`, no point of the ball of radius `r r₀` is touched back to
`t₀ - τ r₀²` and `r₀^(4 + 2 m) |∇^m Rm|² ≤ B m` along it, then normal coordinates of radius
`ρ r₀`, scaled to the unit ball, cover the ball of that radius and carry on `[t₀ - τ₁ r₀², t₀]`
metrics between half and twice `(ρ r₀)²` times the inner product with first derivatives at most
`K (ρ r₀)²`; there `r₀² |R| ≤ 9 √(B 0)`. -/
theorem History.exists_coordinatesNearIdentity : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {r v τ : ℝ} (B : ℕ → ℝ), 0 < r → 0 < v → 0 < τ → B 0 * r ^ 4 ≤ c₀ →
    ∃ ρ > 0, ρ ≤ r ∧ ∃ τ₁ ∈ Ioc 0 τ, ∃ K ≥ (0 : ℝ), ∀ {P : SurgeryParams} {S : Stage.{u}}
      {H : History S}, H.IsBubblingOff P → ∀ (r₀ : ℝ), 0 < r₀ → ∀ t₀ ∈ Icc S.start S.finish,
      ∀ (y : S.space.carrier) [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      ENNReal.ofReal (v * r₀ ^ 3) ≤ Riemannian.volumeMeasure (S.metric t₀)
        (Riemannian.ball (S.metric t₀) y (r * r₀ / 8)) →
      (∀ x ∈ Riemannian.ball (S.metric t₀) y (r * r₀), H.IsUnscathed (t₀ - τ * r₀ ^ 2) x) →
      (∀ (φ : Space 3 → S.space.carrier) (W : Set (Space 3)), IsOpen W →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W →
        (∀ z ∈ W, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) →
        MapsTo φ W (Riemannian.ball (S.metric t₀) y (r * r₀)) →
        ∀ m, ∀ t ∈ Icc (t₀ - τ * r₀ ^ 2) t₀, ∀ z ∈ W,
          (r₀ ^ 2) ^ (2 + m) * Coord.derivSq (H.family φ t) m z ≤ B m) →
      ∃ φ : Space 3 → S.space.carrier, ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (Metric.ball 0 1) ∧
        φ 0 = y ∧ InjOn φ (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : Space 3) 1, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) ∧
        MapsTo φ (Metric.ball 0 1) (Riemannian.ball (S.metric t₀) y (r * r₀)) ∧
        Riemannian.ball (S.metric t₀) y (ρ * r₀) ⊆ φ '' Metric.ball 0 1 ∧
        ∀ t ∈ Icc (t₀ - τ₁ * r₀ ^ 2) t₀, ∀ z ∈ Metric.ball (0 : Space 3) 1,
          (∀ w, (ρ * r₀) ^ 2 / 2 * ‖w‖ ^ 2 ≤ H.family φ t z w w ∧
            H.family φ t z w w ≤ 2 * (ρ * r₀) ^ 2 * ‖w‖ ^ 2) ∧
          ‖fderiv ℝ (H.family φ t) z‖ ≤ K * (ρ * r₀) ^ 2 ∧
          r₀ ^ 2 * |Coord.scal (H.family φ t) z| ≤ 9 * √(B 0) := by
  obtain ⟨c₀, hc₀, hcoord⟩ := exists_normalCoordinates.{u}
  refine ⟨c₀, hc₀, fun {r v τ} B hr hv hτ hB => ?_⟩
  obtain ⟨ρ, hρ, hρr, k, hψ⟩ := hcoord B hr hv hB
  obtain ⟨τ₁, hτ₁, hle⟩ := exists_le_mul_backwards hτ (B 0)
  obtain ⟨a, -, C, hC⟩ := Coord.exists_bound_backwards 3 hτ (c₀ := 1 / 2) (by norm_num)
    (U := Metric.ball (0 : Space 3) ρ) subset_rfl k B
  refine ⟨ρ, hρ, hρr, τ₁, hτ₁, |C 1| * ρ, by positivity,
    fun {P S H} h r₀ hr₀ t₀ ht₀ y _ _ hvol hun hR => ?_⟩
  set g := S.metric t₀
  set c := r₀ ^ 2
  have hc : 0 < c := pow_pos hr₀ 2
  have htend : t₀ ∈ Icc (t₀ - τ * c) t₀ := right_mem_Icc.2 (by linarith [mul_pos hτ hc])
  have hlast : ∀ m, ∀ x ∈ Riemannian.ball g y (r * r₀),
      c ^ (2 + m) * Global.derivSq g m x ≤ B m := fun m x hx => (le_div_iff₀' (pow_pos hc _)).1
    (History.derivSq_le_of_family (H := H) ht₀.1 (B := fun m => B m / c ^ (2 + m))
      (fun φ W hW hφ hi hm m z hz => (le_div_iff₀' (pow_pos hc _)).2
        (hR φ W hW hφ hi hm m t₀ htend z hz)) m x hx)
  obtain ⟨ψ, hψs, hψ0, hψinj, hψi, hmaps, hcov, hell⟩ := hψ g r₀ hr₀ y hvol hlast
  have hun' : ∀ z ∈ Metric.ball (0 : Space 3) ρ, H.IsUnscathed (t₀ - τ * c) (ψ z) := fun z hz =>
    hun _ (hmaps hz)
  obtain ⟨G, hG, hG0, hderiv, hGu⟩ := exists_scaledFlow h hc hτ.le ht₀ Metric.isOpen_ball hψs hψi
    hun' (hR ψ _ Metric.isOpen_ball hψs hψi hmaps)
  have hbound := hC G 0 hG
    (fun z hz w => by rw [hG0]; linarith [((hell z hz).1 w).1, sq_nonneg ‖w‖])
    (fun l z hz => by rw [funext hG0]; exact (hell z hz).2 l) hderiv
  obtain ⟨A, hA, hA', hA0, hAU, himg, hAinj, hφs, hφi⟩ := exists_scaled_ball hρ hψs hψi
  refine ⟨ψ ∘ A, hφs, by simp [hA0, hψ0], hψinj.comp hAinj hAU, hφi, hmaps.comp hAU, ?_, ?_⟩
  · rw [image_comp, himg]
    exact hcov
  intro t ht z hz
  set u := c⁻¹ * (t - t₀)
  have htu : c * u + t₀ = t := by
    simp only [u, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, sub_add_cancel]
  have hu₁ : u ∈ Icc (0 - τ₁) 0 :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have huI : u ∈ Icc (0 - τ) 0 := ⟨by linarith [hu₁.1, hτ₁.2], hu₁.2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 - τ₁) 0 := right_mem_Icc.2 (by linarith [hτ₁.1])
  have hAz := hAU hz
  have htI : t₀ - τ * c ≤ t := by nlinarith [ht.1, hτ₁.2]
  have hev : H.family (ψ ∘ A) t =ᶠ[𝓝 z] fun x => (ρ ^ 2 * c) • G u (A x) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun x hx => by
      ext a b
      rw [h.family_comp Metric.isOpen_ball hψs Metric.isOpen_ball hA.contDiffOn hAU
        hun' htI x hx, hGu u huI, htu]
      simp only [ContinuousLinearMap.bilinearComp_apply, (hA' x).fderiv,
        smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      field_simp
  obtain ⟨hquad, hder⟩ := scaled_bounds (G₁ := G 0) (C := |C 1|) hρ.le (by positivity) (hA' z) hev
    (((hG.isMetricOn u).contDiffAt hAz).differentiableAt (by simp))
    ((le_of_eq_of_le (norm_iteratedFDeriv_one _).symm ((hbound u huI _ hAz).2 1)).trans
      (le_abs_self _))
    (fun w => hle hG (hderiv 0) _ hAz u hu₁ 0 h0 w) (fun w => hle hG (hderiv 0) _ hAz 0 h0 u hu₁ w)
    (fun w => by rw [hG0]; exact (hell _ hAz).1 w)
  rw [mul_pow ρ r₀]
  refine ⟨hquad, hder, ?_⟩
  have hG' := (h.isFlowOn_family Metric.isOpen_ball hφs hφi
    fun a ha => hun' _ (hAU ha)).isMetricOn t
  rw [max_eq_right htI] at hG'
  exact mul_abs_scal_le hG' hz hc.le
    (hR _ _ Metric.isOpen_ball hφs hφi (hmaps.comp hAU) 0 t ⟨htI, ht.2⟩ z hz)

set_option maxSynthPendingDepth 5 in
/-- **Volume near a thick point, across surgeries.** For `r`, `v`, `τ`, `B`, `D` and the constant
`C` of the horns there is `κ` such that, for `h / r₀` small against the horizon, `r₀` at most
`rmax`: if at the scale `r₀` the ball of radius `r r₀ / 8` about `y` has volume at least
`v r₀³`, no surgery touched the ball of radius `r r₀` since `t₀ - τ r₀²` and
`r₀^(4 + 2 m) |∇^m Rm|² ≤ B m` along it, then every ball of radius `s ≤ r₀` within `D r₀` of `y`
on which `|Rm| ≤ s⁻²` has volume at least `κ s³`. -/
theorem History.exists_le_volume_ball_near : ∃ c₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ),
    ∀ {r v τ : ℝ} (B : ℕ → ℝ), 0 < r → r ≤ 1 → 0 < v → 0 < τ → B 0 * r ^ 4 ≤ c₀ →
    ∀ D C : ℝ, ∃ κ > (0 : ℝ), ∀ rmax μg Λ ρ R₀ DΘ : ℝ, 1 ≤ ρ → ρ ^ 3 ≤ 2 →
      0 ≤ R₀ → ∃ θ₀ > (0 : ℝ), ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S} {cN : ℝ},
        0 < P.h → 0 < P.δ → P.δ ≤ δ₀ → Real.exp 4 ≤ P.Θ →
        P.Θ ≤ DΘ / P.h ^ 2 → HasHornCoordinates.{u} P C Λ ρ R₀ (2 * rmax ^ 2) →
        H.IsBubblingOff P → H.CanonicalBefore P cN → S.start < cN →
        H.ForallTimes (fun S s => ∀ τ ∈ Ioc 0 (2 * rmax ^ 2), S.EntropyGe s τ μg) →
        ∀ t₀ ∈ Icc S.start S.finish, ∀ r₀ ∈ Ioc 0 rmax, P.h ≤ θ₀ * r₀ →
        ∀ (y : S.space.carrier) [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
        ENNReal.ofReal (v * r₀ ^ 3) ≤ Riemannian.volumeMeasure (S.metric t₀)
          (Riemannian.ball (S.metric t₀) y (r * r₀ / 8)) →
        (∀ x ∈ Riemannian.ball (S.metric t₀) y (r * r₀), H.IsUnscathed (t₀ - τ * r₀ ^ 2) x) →
        (∀ (φ : Space 3 → S.space.carrier) (W : Set (Space 3)), IsOpen W →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W →
          (∀ z ∈ W, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) →
          MapsTo φ W (Riemannian.ball (S.metric t₀) y (r * r₀)) →
          ∀ m, ∀ t ∈ Icc (t₀ - τ * r₀ ^ 2) t₀, ∀ z ∈ W,
            (r₀ ^ 2) ^ (2 + m) * Coord.derivSq (H.family φ t) m z ≤ B m) →
        ∀ z s, 0 < s → s ≤ r₀ →
          Riemannian.ball (S.metric t₀) z s ⊆ Riemannian.ball (S.metric t₀) y (D * r₀) →
          (∀ x ∈ Riemannian.ball (S.metric t₀) z s,
            curvatureNorm (S.metric t₀) x ≤ (s ^ 2)⁻¹) →
          κ * s ^ 3 ≤ (Riemannian.volumeMeasure (S.metric t₀)).real
            (Riemannian.ball (S.metric t₀) z s) := by
  obtain ⟨c₀, hc₀, hcoord⟩ := History.exists_coordinatesNearIdentity.{u}
  obtain ⟨δ₀, hδ₀, hent⟩ := History.exists_le_entropySq_near.{u}
  refine ⟨c₀, hc₀, δ₀, hδ₀, fun {r v τ} B hr hr1 hv hτ hB D C => ?_⟩
  obtain ⟨ρ', hρ', hρr, τc, hτc, K, hK, hφ⟩ := hcoord B hr hv hτ hB
  have hρ1 : ρ' ≤ 1 := hρr.trans hr1
  obtain ⟨τe, hτe, hent⟩ := hent K hK
  set θ := min τe (τc / ρ' ^ 2)
  have hθ : θ ∈ Ioc 0 τe := ⟨lt_min hτe.1 (div_pos hτc.1 (pow_pos hρ' 2)), min_le_left _ _⟩
  have hθc : θ * ρ' ^ 2 ≤ τc := (le_div_iff₀ (pow_pos hρ' 2)).1 (min_le_right _ _)
  obtain ⟨C', hent⟩ := hent θ hθ (D / ρ') (9 * √(B 0) * ρ' ^ 2) C
  refine ⟨Real.exp (-C' - Global.entropyUpperConst 3) * ρ' ^ 3, by positivity,
    fun rmax μg Λ ρ R₀ DΘ hρ hρ3 hR₀ => ?_⟩
  obtain ⟨θ₀, hθ₀, hent⟩ := hent rmax μg (9 * √(B 0) * ρ' ^ 2) Λ ρ R₀ DΘ hρ hρ3 hR₀
  refine ⟨θ₀ * ρ', mul_pos hθ₀ hρ', fun {P S H cN} hh hδ hδ' hΘ hΘD hdata hH hCN hcN hglob t₀ ht₀
    r₀ hr₀ hhr y _ _ hvol hun hR z s hs hsr hsub hRm => ?_⟩
  have hr₀0 : 0 < r₀ := hr₀.1
  obtain ⟨φ, hφs, hφ0, hφinj, -, hφmaps, -, hbd⟩ := hφ hH r₀ hr₀0 t₀ ht₀ y hvol hun hR
  set g := S.metric t₀
  have hρr₀ : 0 < ρ' * r₀ := mul_pos hρ' hr₀0
  have hIcc : Icc (t₀ - θ * (ρ' * r₀) ^ 2) t₀ ⊆ Icc (t₀ - τc * r₀ ^ 2) t₀ :=
    Icc_subset_Icc_left (by
      rw [mul_pow, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right hθc (sq_nonneg r₀)])
  have htθ : t₀ - θ * (ρ' * r₀) ^ 2 ∈ Icc (t₀ - θ * (ρ' * r₀) ^ 2) t₀ :=
    left_mem_Icc.2 (by linarith [mul_pos hθ.1 (pow_pos hρr₀ 2)])
  have hreg : H.IsControlledRegion φ (ρ' * r₀) K (9 * √(B 0) * ρ' ^ 2 / (ρ' * r₀) ^ 2)
      (t₀ - θ * (ρ' * r₀) ^ 2) t₀ :=
    ⟨hφs, hφinj, fun a ha => History.IsUnscathed.mono ((sub_le_sub_left
        (mul_le_mul_of_nonneg_right hτc.2 (sq_nonneg r₀)) t₀).trans (hIcc htθ).1)
        (hun _ (hφmaps ha)),
      fun u hu a ha w => (hbd u (hIcc hu) a ha).1 w,
      fun u hu a ha => (hbd u (hIcc hu) a ha).2.1,
      fun u hu a ha => by
        rw [le_div_iff₀ (pow_pos hρr₀ 2), mul_pow]
        linarith [mul_le_mul_of_nonneg_left (hbd u (hIcc hu) a ha).2.2 (sq_nonneg ρ'),
          mul_le_mul_of_nonneg_left (le_abs_self (Coord.scal (H.family φ u) a))
            (mul_nonneg (sq_nonneg ρ') (sq_nonneg r₀))]⟩
  have hlow : ∀ a ∈ Metric.ball (0 : Space 3) 1, -(9 * √(B 0) * ρ' ^ 2) ≤
      (ρ' * r₀) ^ 2 * Coord.scal (H.family φ (t₀ - θ * (ρ' * r₀) ^ 2)) a := fun a ha => by
    have h1 := mul_le_mul_of_nonneg_left (hbd _ (hIcc htθ) a ha).2.2 (sq_nonneg ρ')
    set R := Coord.scal (H.family φ (t₀ - θ * (ρ' * r₀) ^ 2)) a
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le R) (sq_nonneg (ρ' * r₀))
    rw [mul_pow ρ' r₀] at h2 ⊢
    linarith
  have hsρ : ρ' * s ≤ s := mul_le_of_le_one_left hs.le hρ1
  have hmono : Riemannian.ball g z (ρ' * s) ⊆ Riemannian.ball g z s :=
    Riemannian.ball_subset_ball g z hsρ
  have hfin : Riemannian.volumeMeasure g (Riemannian.ball g z s) ≠ ⊤ :=
    have := isFiniteMeasure_volumeMeasure g
    MeasureTheory.measure_ne_top _ _
  refine le_trans (le_of_eq (by rw [mul_pow]; ring)) ((Global.mul_pow_le_volume_ball g z
    (mul_pos hρ' hs) (fun x hx => (hRm x (hmono hx)).trans (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (mul_pos hρ' hs).le hsρ 2))) fun σ hσ w hw hwB hw1 => ?_).trans
    (MeasureTheory.measureReal_mono hmono hfin))
  refine hent hh hδ hδ' hΘ hΘD hdata hH hCN hcN hglob t₀ ht₀ φ (ρ' * r₀)
    ⟨hρr₀, (mul_le_of_le_one_left hr₀0.le hρ1).trans hr₀.2⟩ (hhr.trans_eq (mul_assoc _ _ _))
    hreg hlow σ
    ⟨hσ.1, hσ.2.trans (pow_le_pow_left₀ (mul_pos hρ' hs).le
      (mul_le_mul_of_nonneg_left hsr hρ'.le) 2)⟩ w hw (fun x hx => ?_) hw1
  rw [hφ0, ← mul_assoc, div_mul_cancel₀ D hρ'.ne']
  exact hsub (hmono (hwB (subset_tsupport _ hx)))

end Riemannian.Surgery
