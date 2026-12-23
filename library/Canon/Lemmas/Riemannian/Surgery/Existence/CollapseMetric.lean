/-
The collapse of a neck onto a surgery cap in the metrics before and after the surgery.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Canon.Lemmas.Riemannian.Surgery.Metric.Collapse

/-!
# The collapse of a neck onto its cap

* `Riemannian.Surgery.exists_collapse_profile`: a radial map of coordinates which, composed with
  the parametrisation of a cap at most as large as the surgered neck, does not increase lengths
  from the metric of the neck.
-/

open Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 5

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open MetricSurgery

/-- **The collapse onto a cap.**  For radii `0 < a < b < 1` there are a smooth map of coordinates,
the identity outside the unit ball and `0` near the origin, and a quality `δ` such that from a
neck of quality at most `δ` to a cap at most as large as the surgered neck it does not increase
lengths. -/
theorem exists_collapse_profile {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ (k : Space n → Space n) (σ δ : ℝ), 0 < δ ∧ (Real.exp δ⁻¹)⁻¹ < σ ∧ σ < 1 ∧
      ContDiff ℝ ∞ k ∧ (∀ x, 1 ≤ ‖x‖ → k x = x) ∧ (∀ x, ‖x‖ ≤ σ → k x = 0) ∧
      (∀ x, ‖k x‖ ≤ ‖x‖) ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
        {N : Type*} [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (𝓡 n) ∞ N]
        (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
        (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : N => TangentSpace (𝓡 n) x))
        (φ : Space n → M) (ψ : Space n → N) (ε Q : ℝ), ε ≤ δ → IsNeck g ε Q φ →
        ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ (Metric.ball 0 (Real.exp ε⁻¹)) →
        (∀ y ∈ Metric.ball (0 : Space n) (Real.exp ε⁻¹), ∀ v,
          Q * pullback h ψ y v v ≤ surgered a b (fun z => Q • pullback g φ z) y v v) →
        ∀ x, (Real.exp ε⁻¹)⁻¹ < ‖x‖ → ‖x‖ < Real.exp ε⁻¹ → ∀ u,
          h.inner (ψ (k x)) (mfderiv (𝓡 n) (𝓡 n) (fun y => ψ (k y)) x u)
              (mfderiv (𝓡 n) (𝓡 n) (fun y => ψ (k y)) x u) ≤
            g.inner (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x u) (mfderiv (𝓡 n) (𝓡 n) φ x u) := by
  obtain ⟨k, r, δ₀, hr, hra, hδ₀, hks, hk1, hk0, hkle, hcol⟩ :=
    exists_collapse (E := Space n) ha hab hb
  have hr1 : r < 1 := by linarith
  have hexp : ∀ t : ℝ, 0 < t → (Real.exp t⁻¹)⁻¹ < t := fun t ht => by
    rw [inv_lt_comm₀ (Real.exp_pos _) ht]
    linarith [Real.add_one_le_exp t⁻¹]
  refine ⟨k, r, min (δ₀ * r) (r / 2), lt_min (mul_pos hδ₀ hr) (half_pos hr), ?_, hr1, hks,
    fun x hx => hk1 x (hb.le.trans (one_le_pow₀ hx)),
    fun x hx => hk0 x ((pow_le_of_le_one (norm_nonneg x) (hx.trans hr1.le) two_ne_zero).trans hx),
    hkle, ?_⟩
  · exact (hexp _ (lt_min (mul_pos hδ₀ hr) (half_pos hr))).trans_le
      ((min_le_right _ _).trans (half_le_self hr.le))
  intro M _ _ _ N _ _ _ g h φ ψ ε Q hε hφ hψ hcap x hx1 hx2 u
  have hε0 := hφ.quality_pos
  have hε1 : ε < 2 := by linarith [min_le_right (δ₀ * r) (r / 2)]
  have hε2 := hexp ε hε0
  have hclose : ∀ z : Space n, r ≤ ‖z‖ ^ 2 → ‖z‖ ^ 2 ≤ b →
      ‖Q • pullback g φ z - cylinder z‖ ≤ δ₀ := by
    intro z hz hzb
    have hz1 : ‖z‖ ≤ 1 :=
      (pow_le_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 (hzb.trans hb.le)
    have hrz : r ≤ ‖z‖ := hz.trans (pow_le_of_le_one (norm_nonneg z) hz1 two_ne_zero)
    have hzs : z ∈ shell n ε⁻¹ := by
      refine ⟨?_, hz1.trans_lt (Real.one_lt_exp_iff.2 (inv_pos.2 hε0))⟩
      rw [Real.exp_neg]
      linarith [min_le_right (δ₀ * r) (r / 2)]
    have h0 := hφ.close 0 (by simpa using inv_nonneg.2 hε0.le) z hzs
    rw [norm_iteratedFDeriv_zero, add_zero] at h0
    exact le_of_mul_le_mul_left (((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans h0).trans
      (hε.trans (by linarith [min_le_left (δ₀ * r) (r / 2)]))) hr
  have hxs : x ∈ shell n ε⁻¹ := ⟨by rw [Real.exp_neg]; exact hx1, hx2⟩
  have hkx : k x ∈ Metric.ball (0 : Space n) (Real.exp ε⁻¹) :=
    mem_ball_zero_iff.2 ((hkle x).trans_lt hx2)
  have hsur := (hcap (k x) hkx (fderiv ℝ k x u)).trans
    (hcol _ _ (hφ.isMetricOn hε1) hclose x hxs u)
  have hd : mfderiv (𝓡 n) (𝓡 n) (fun y => ψ (k y)) x u =
      mfderiv (𝓡 n) (𝓡 n) ψ (k x) (fderiv ℝ k x u) := by
    have h2 := mfderiv_comp x
      ((hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds hkx)).mdifferentiableAt (by simp))
      ((hks.contMDiff (x := x)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv (f := k)] at h2
    exact DFunLike.congr_fun h2 u
  rw [hd]
  refine le_of_mul_le_mul_left ?_ hφ.scale_pos
  exact hsur

end Riemannian.Surgery

end
