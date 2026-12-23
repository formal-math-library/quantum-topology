/-
Bounded limits given by converging parametrisations.
-/
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.Riemannian.Geometrisation.ApproximateMetric

/-!
# Bounded limits given by parametrisations

Let `(H, g)` be complete, and let charts `e b` of `H` be limits of parametrisations `ψ i b` of a
closed manifold `M` with metrics `gM i`: the changes of parametrisation and the coordinate
expressions of the metrics converge with all derivatives.

* `Riemannian.compactSpace_of_chart_limit`: if the diameters of `(M, gM i)` stay bounded, `H` is
  compact.
-/

open Set Filter Bundle Function SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {κ : Type*} {n : ℕ} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}
  {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x))
  (gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

variable [T2Space H] [T2Space M] [Nonempty M]
  (he : ∀ a, e a ∈ IsManifold.maximalAtlas (𝓡 n) ∞ H) (hcov : ⋃ b, (e b).source = univ)
  (hψ : ∀ i a, (ψ i a).symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
  (hsrc : ∀ b, ∀ z ∈ (e b).target, ∀ᶠ p in atTop ×ˢ 𝓝 z, p.2 ∈ (ψ p.1 b).source)
  (hτ : ∀ a b x, x ∈ (e a).source → x ∈ (e b).source →
    (∀ᶠ p in atTop ×ˢ 𝓝 (e b x), ψ p.1 b p.2 ∈ (ψ p.1 a).target) ∧
      TendstoNear atTop (fun i w => (ψ i a).symm (ψ i b w)) (e a ∘ (e b).symm) (e b x))
  (hsep : ∀ a c, ∀ z ∈ (e a).target, ∀ z' ∈ (e c).target, (e a).symm z ≠ (e c).symm z' →
    ∀ᶠ p in atTop ×ˢ 𝓝 (z, z'), ψ p.1 a p.2.1 ≠ ψ p.1 c p.2.2)
  (hG : ∀ a, ∀ z ∈ (e a).target, TendstoNear atTop
    (fun i => chartMetric (gM i).inner (ψ i a).symm) (chartMetric g.inner (e a)) z)
  {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ᶠ i in atTop, ∀ y z : M,
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) y z ≤ ENNReal.ofReal D)

include he hcov hψ hsrc hτ hsep hG hD hdiam in
/-- **A limit of manifolds of bounded diameter is compact**, for a limit given by
parametrisations. -/
theorem compactSpace_of_chart_limit (hg : IsComplete g) (p : H) : CompactSpace H := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : H => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  refine compactSpace_of_riemannianEDist_le g hg p (R := 2 * D) fun q => ?_
  set K := {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal (2 * D + 1)}
  have hK : IsCompact (insert q K) :=
    (isCompact_setOf_riemannianEDist_le g hg p (2 * D + 1)).insert q
  obtain ⟨F, V, hV, hKV, hF⟩ := exists_isChartApproxAt (M := fun _ => M) (ψ := ψ) (l := atTop)
    (fun b => contMDiffOn_of_mem_maximalAtlas (he b)) hsrc hτ hK (hcov ▸ subset_univ _)
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  have hFL : ∀ x ∈ L, ∃ b, x ∈ (e b).source ∧ IsChartApproxAt atTop ψ e F b x := fun x hx => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ b, (e b).source)
    exact ⟨b, hb, hF x (hLV hx) b hb⟩
  obtain ⟨i, hinj, himm, hquart, hi⟩ :=
    ((eventually_injOn_of_isChartApproxAt he hψ hsep hL hFL).and
      ((eventually_bijective_mfderiv_of_isChartApproxAt he hψ hL hFL).and
        ((eventually_quarter_le_comapForm g gM he hψ hG hL hFL).and hdiam))).exists
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
  have hKint : insert q K ⊆ interior L := hKL
  have hle := Manifold.ofReal_mul_riemannianEDist_le_of_lift (f := F i) (U := interior L)
    isOpen_interior
    (fun x hx => ((himm x (interior_subset hx)).1.contMDiffWithinAt).of_le
      (WithTop.coe_le_coe.2 le_top))
    (hinj.mono interior_subset) (fun x hx => (himm x (interior_subset hx)).2)
    (isCompact_setOf_riemannianEDist_le g hg p (2 * D + 1))
    ((subset_insert q K).trans hKint) (c := 2⁻¹) (by norm_num)
    (R := ENNReal.ofReal (2 * D + 1)) (fun y hy => hy.le) (fun x hx v => ?_)
    (hKint (mem_insert q K)) ?_
  · have h2 := hle.trans (hi (F i p) (F i q))
    rw [show D = 2⁻¹ * (2 * D) by ring, ENNReal.ofReal_mul (by norm_num)] at h2
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      ENNReal.ofReal_ne_top).1 h2
  · rw [enorm_tangentSpace_eq g, enorm_tangentSpace_eq (gM i), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (2⁻¹ : ℝ) = √((2⁻¹) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_)
      (hquart x (interior_subset (hKint (mem_insert_of_mem q hx))) v))
    ring
  · refine (hi (F i p) (F i q)).trans_lt ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

end Riemannian
