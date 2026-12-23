/-
Upper supports of the distance from a point.
-/
import Canon.Lemmas.Riemannian.Geodesic.DistanceBarrier

/-!
# Upper supports of the distance

* `Riemannian.exists_distance_support`: **the Laplacian comparison for supports**. If `Ric ≥ -κ`
  on the closed ball of radius `L = d(p, x)`, assumed compact, the distance from `p` has near `x`
  a smooth upper support `φ` in the preferred chart with `|dφ| = 1` and `Δφ ≤ n / L + κ L + 1`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **The Laplacian comparison for supports.** If the closed ball of radius `L = d(p, x)` about `p`
is compact and `Ric ≥ -κ` there, the distance from `p` has at `x` an upper support `φ` in the
preferred chart with `|dφ| = 1` and `Δφ ≤ n / L + κ L + 1`. -/
theorem exists_distance_support
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {p x : M} {L κ : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hpx : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) p x = ENNReal.ofReal L)
    (hK : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      IsCompact {z | Manifold.riemannianEDist (𝓡 n) p z ≤ ENNReal.ofReal L})
    (hRic : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ z, Manifold.riemannianEDist (𝓡 n) p z ≤ ENNReal.ofReal L → ∀ v : TangentSpace (𝓡 n) z,
        -κ * g.inner z v v ≤ ricciTensor g z v v) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ φ (chartAt (Space n) x x) = L ∧
      (∀ᶠ z in 𝓝 (chartAt (Space n) x x),
        Manifold.riemannianEDist (𝓡 n) p ((chartAt (Space n) x).symm z) ≠ ⊤ ∧
        (Manifold.riemannianEDist (𝓡 n) p ((chartAt (Space n) x).symm z)).toReal ≤ φ z) ∧
      Coord.gradInner (chartMetric g.inner (chartAt (Space n) x)) φ φ (chartAt (Space n) x x) = 1 ∧
      Coord.lap (chartMetric g.inner (chartAt (Space n) x)) φ (chartAt (Space n) x x) ≤
        n / L + κ * L + 1 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, δ, hδ, hγ0, hγL, hγ, hγd⟩ := exists_minimal_geodesic g hL hpx hK
  subst hγ0 hγL
  have hI : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s := fun s hs =>
    hγ s ⟨(neg_lt_zero.2 hδ).trans_le hs.1, hs.2.trans_lt (lt_add_of_pos_right L hδ)⟩
  obtain ⟨φ, hφ, hφL, hle, hgrad, hlap⟩ := exists_upperBarrier_edist hL le_rfl hI
    (chart_mem_atlas (Space n) (γ L)) (mem_chart_source (Space n) (γ L)) one_pos
  refine ⟨φ, hφ, hφL, ?_, hgrad, hlap.trans ?_⟩
  · have hpos : ∀ᶠ z in 𝓝 (chartAt (Space n) (γ L) (γ L)), 0 < φ z :=
      (hφ.continuous.tendsto _).eventually (Ioi_mem_nhds (hφL.symm ▸ hL))
    filter_upwards [hle, hpos] with z hz hz0
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq (ENNReal.toReal_ofReal hz0.le)⟩
  have hκs : ∀ s ∈ Icc 0 L, -κ ≤ ricciAlong g γ s := fun s hs => by
    have hd : Manifold.riemannianEDist (𝓡 n) (γ 0) (γ s) ≤ ENNReal.ofReal L :=
      (hγd 0 s le_rfl hs.1 hs.2).trans_le (ENNReal.ofReal_le_ofReal (by linarith [hs.2]))
    obtain ⟨⟨f, hf, J, hsJ, hm, hJ⟩, hu⟩ := hI s hs
    refine le_trans (le_of_eq ?_) (hRic (γ s) hd (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1))
    rw [← chartMetric_apply_mfderiv g hf (hm hsJ), mfderiv_comp_velocity hf hm hJ hsJ,
      hu f hf (hm hsJ), mul_one]
  have hint : -(κ * L) ≤ ∫ s in (0)..L, (s / L) ^ 2 * ricciAlong g γ s := by
    have hc := continuousOn_ricciAlong fun s hs => (hI s hs).1
    calc -(κ * L) = ∫ _ in (0)..L, -κ := by simp; ring
      _ ≤ _ := intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (((by fun_prop : Continuous fun s : ℝ => (s / L) ^ 2).continuousOn.mul
          hc).intervalIntegrable_of_Icc hL.le) fun s hs => by
            have h01 : (s / L) ^ 2 ≤ 1 :=
              pow_le_one₀ (div_nonneg hs.1 hL.le) ((div_le_one hL).2 hs.2)
            have h1 := mul_le_mul_of_nonneg_left (hκs s hs) (sq_nonneg (s / L))
            have h2 := mul_le_mul_of_nonneg_left h01 hκ
            simp only [Pi.mul_apply]
            linarith
  have hfr : ((n : ℝ) - 1) / L ≤ n / L := div_le_div_of_nonneg_right (by linarith) hL.le
  rw [intervalIntegral.integral_same, add_zero]
  linarith

end Riemannian
