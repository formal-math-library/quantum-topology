/-
Smooth limits of the rescaled early slices of a compact kappa solution on a surface.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ClosedPointedLimit
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityCharts
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.ScalarLimit
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceSlices.ScaledSlices

/-!
# Limits of rescaled slices

* `Riemannian.KappaSolutions.IsKappaSolution.exists_subseq_slices_of_charts`: along a sequence of
  times tending to `-∞` the metrics `g t / |t|` of a compact kappa solution on a surface with
  constant total curvature have, given uniform charts for them, a subsequence that converges
  smoothly, up to diffeomorphisms, to a closed surface of positive curvature.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_subseq_slices`: such charts exist, by the
  bounds on the curvature and the noncollapsing, so such a subsequence always does.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {κ : ℝ}
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x)}

/-- **Limits of the rescaled early slices**, given charts of a uniform radius in which they are
bounded below and bounded with all derivatives. -/
theorem IsKappaSolution.exists_subseq_slices_of_charts (h : IsKappaSolution κ g)
    {c : ℝ} (hc : 0 < c)
    (hint : ∀ t ≤ 0, ∫ x, Global.scal (g t) x ∂Riemannian.volumeMeasure (g t) = c)
    (harea : ∀ t ≤ 0, (Riemannian.volumeMeasure (g t) univ).toReal =
      (Riemannian.volumeMeasure (g 0) univ).toReal + c * -t)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atBot)
    {χ : ℕ → M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) M}
    (hχ : ∀ i p, (χ i p).symm ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {ρ : ℝ} (hρ : 0 < ρ)
    (hcentre : ∀ᶠ i in atTop, ∀ p, Metric.ball 0 ρ ⊆ (χ i p).source ∧ χ i p 0 = p)
    (hlow : ∀ᶠ i in atTop, ∀ p, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, ∀ v,
      4⁻¹ * ‖v‖ ^ 2 ≤ chartMetric (scaleMetric (g (t i)) (-t i)⁻¹).inner (χ i p).symm y v v)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ p,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
        ‖iteratedFDeriv ℝ k (chartMetric (scaleMetric (g (t i)) (-t i)⁻¹).inner (χ i p).symm) y‖
          ≤ C) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : TopologicalSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) H) (_ : IsManifold (𝓡 2) ∞ H) (_ : T2Space H)
      (_ : SecondCountableTopology H) (_ : ConnectedSpace H) (_ : CompactSpace H)
      (gL : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : H => TangentSpace (𝓡 2) x))
      (gH : ℕ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : H => TangentSpace (𝓡 2) x))
      (Φ : ℕ → H ≃ₘ⟮𝓡 2, 𝓡 2⟯ M),
      StrictMono φ ∧
        (∀ k, IsIsometry (gH k) (scaleMetric (g (t (φ k))) (-t (φ k))⁻¹) (Φ k)) ∧
        (∀ x, 0 < Global.scal gL x) ∧
        ∀ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ H, ∀ y ∈ e.target,
          SmoothConvergence.TendstoNear atTop (fun k => chartMetric (gH k).inner e)
            (chartMetric gL.inner e) y := by
  obtain ⟨δ, D, r₁, C, hδ, -, hgeo⟩ := h.exists_scaled_slice_bounds hc hint harea
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_le_atBot (-4))
  have hshift : Tendsto (fun i => i + N) atTop atTop := tendsto_add_atTop_nat N
  have hgeo' : ∀ i, _ := fun i => hgeo (t (i + N)) (hN _ (Nat.le_add_left N i))
  obtain ⟨φ, H, i₁, i₂, i₃, i₄, i₅, i₆, i₇, gL, gH, Φ, hφ, hiso, hconv⟩ :=
    exists_diffeomorph_limit (fun i => scaleMetric (g (t (i + N))) (-t (i + N))⁻¹)
      (χ := fun i => χ (i + N)) (fun i => hχ _) hρ (hshift.eventually hcentre)
      (hshift.eventually hlow)
      (fun k => (hbound k).imp fun B hB => hshift.eventually hB) (D := D)
      (Eventually.of_forall fun i => (hgeo' i).2.1)
  refine ⟨fun k => φ k + N, H, i₁, i₂, i₃, i₄, i₅, i₆, i₇, gL, gH, Φ, hφ.add_const N, hiso,
    fun x => hδ.trans_le (le_scal_of_tendstoNear gL gH hconv (fun k z => ?_) x), hconv⟩
  rw [Global.scal_comp_eq (Φ := (Φ k).toHomeomorph.toOpenPartialHomeomorph)
    (Φ k).contMDiff.contMDiffOn (fun x _ v w => hiso k x v w) (mem_univ z)]
  exact (hgeo' (φ k)).1 _

/-- **Limits of the rescaled early slices.** Along times tending to `-∞` the metrics `g t / |t|`
of a compact kappa solution on a surface with constant total curvature have a subsequence
converging smoothly, up to diffeomorphisms, to a closed surface of positive curvature. -/
theorem IsKappaSolution.exists_subseq_slices (h : IsKappaSolution κ g)
    {c : ℝ} (hc : 0 < c)
    (hint : ∀ t ≤ 0, ∫ x, Global.scal (g t) x ∂Riemannian.volumeMeasure (g t) = c)
    (harea : ∀ t ≤ 0, (Riemannian.volumeMeasure (g t) univ).toReal =
      (Riemannian.volumeMeasure (g 0) univ).toReal + c * -t)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atBot) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : TopologicalSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) H) (_ : IsManifold (𝓡 2) ∞ H) (_ : T2Space H)
      (_ : SecondCountableTopology H) (_ : ConnectedSpace H) (_ : CompactSpace H)
      (gL : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : H => TangentSpace (𝓡 2) x))
      (gH : ℕ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : H => TangentSpace (𝓡 2) x))
      (Φ : ℕ → H ≃ₘ⟮𝓡 2, 𝓡 2⟯ M),
      StrictMono φ ∧
        (∀ k, IsIsometry (gH k) (scaleMetric (g (t (φ k))) (-t (φ k))⁻¹) (Φ k)) ∧
        (∀ x, 0 < Global.scal gL x) ∧
        ∀ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ H, ∀ y ∈ e.target,
          SmoothConvergence.TendstoNear atTop (fun k => chartMetric (gH k).inner e)
            (chartMetric gL.inner e) y := by
  obtain ⟨δ, D, r₁, C, -, hr₁, hgeo⟩ := h.exists_scaled_slice_bounds hc hint harea
  obtain ⟨c₀, hc₀, hN⟩ := exists_normalChart 2
  -- a radius below the volume scale and the curvature scale
  set r := min (8 * r₁) (min 1 (c₀ / (|C 0| + 1)))
  have hr : 0 < r := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hr8 : r / 8 ∈ Ioc 0 r₁ := by
    have : r ≤ 8 * r₁ := min_le_left _ _
    exact ⟨by positivity, by linarith⟩
  have hC : C 0 * r ^ 4 ≤ c₀ := by
    have h1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r ≤ c₀ / (|C 0| + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    calc C 0 * r ^ 4 ≤ |C 0| * r ^ 4 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hr.le 4)
      _ ≤ (|C 0| + 1) * r :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) (pow_le_of_le_one hr.le h1 four_ne_zero)
            (pow_nonneg hr.le 4) (by positivity)
      _ ≤ c₀ := by rwa [mul_comm]
  obtain ⟨ι, hι, -, cb, hchart⟩ := hN r C (κ * (r / 8) ^ 2) hr
    (mul_pos h.kappa_pos (pow_pos hr8.1 2)) hC
  obtain ⟨p₀⟩ : Nonempty M := inferInstance
  obtain ⟨N, hN'⟩ := eventually_atTop.1 (ht.eventually_le_atBot (-4))
  have hex : ∀ i, N ≤ i → ∀ p, _ := fun i hi p => hchart M (scaleMetric (g (t i)) (-t i)⁻¹) p
    (isCompact_setOf_riemannianEDist_le _ ((h.isComplete _ (by linarith [hN' i hi])).scaleMetric
      (inv_pos.2 (by linarith [hN' i hi]))) p r)
    (fun m x _ => (hgeo _ (hN' i hi)).2.2.2 m x) ((hgeo _ (hN' i hi)).2.2.1 _ hr8 p)
  set χ : ℕ → M → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) M :=
    fun i p => (hex (max i N) (le_max_right i N) p).choose with hχdef
  have hspec : ∀ i, N ≤ i → ∀ p, _ := fun i hi p => by
    have e : χ i p = (hex i hi p).choose := by
      simp only [hχdef]
      congr 2; rw [max_eq_left hi]
    exact e ▸ (hex i hi p).choose_spec
  refine h.exists_subseq_slices_of_charts hc hint harea ht (χ := χ)
    (fun i p => (hex _ (le_max_right i N) p).choose_spec.1) hι
    (eventually_atTop.2 ⟨N, fun i hi p => ⟨(hspec i hi p).2.1.ge, (hspec i hi p).2.2.1⟩⟩)
    (eventually_atTop.2 ⟨N, fun i hi p y hy u =>
      le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
        (((hspec i hi p).2.2.2.2 y hy).1 u).1⟩)
    fun k => ⟨cb k, eventually_atTop.2 ⟨N, fun i hi p y hy => ((hspec i hi p).2.2.2.2 y hy).2 k⟩⟩

end KappaSolutions

end Riemannian
