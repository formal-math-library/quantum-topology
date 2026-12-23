/-
Smooth approximate solutions of linear equations on a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FullTerm
import Canon.Lemmas.EmbeddedContact.Nearby.WeakCoordinate
import Canon.Lemmas.EmbeddedContact.Nearby.WeakJets
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich

/-!
# Approximate solutions with compact support

A regular linear equation `dh(X) + i dh(iX) = L (z, h, dh) + g` on a punctured surface has a
solution of class `L²_1`.  Near it there are smooth functions with compact support, and these solve
the equation up to a small error.

## Main result

* `SeibergWitten.VortexSurface.exists_forall_exists_integral_sub_le`: the approximate solutions.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {M : Type u} {C : Parametrisation M} [CompactSpace C.Domain] [T2Space C.Domain]
  [IsManifold 𝓘(ℂ) ω C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {X : C.Domain → ℂ}
  (hX : IsSurfaceField C ς q X)

/-- **Regular linear equations** have smooth approximate solutions with compact support, which are
bounded by the right-hand side. -/
theorem exists_forall_exists_integral_sub_le {θ : C.Domain → ℂ}
    {L : C.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ C.interior)
    (hL : ContinuousOn L C.interior) (hLb : ∃ K, ∀ z ∈ C.interior, ‖L z‖ ≤ K)
    (hR : IsRegularTerm hX θ L) : ∃ K : ℝ, ∀ (δ : ℝ) (g : C.Domain → ℂ), 0 < δ → Continuous g →
      tsupport g ⊆ C.interior → ∃ h : C.Domain → ℂ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h C.interior ∧ tsupport h ⊆ C.interior ∧
        ∫ z : surface C, ‖h z‖ ^ 2 ∂(surfaceMetric hX).volume ≤
          K * ∫ z : surface C, ‖g z‖ ^ 2 ∂(surfaceMetric hX).volume ∧
        ∫ z : surface C, ‖surfaceOperator C X 0 h z - L z (fieldJet X h z) - g z‖ ^ 2
            ∂(surfaceMetric hX).volume ≤
          δ * ∫ z : surface C, ‖g z‖ ^ 2 ∂(surfaceMetric hX).volume := by
  obtain ⟨c, hc, hcK⟩ := hR.exists_norm_le hX hL hLb hθ hθs
  obtain ⟨D, hD⟩ := exists_termMap hX hL hLb
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  set P := F.diracOperator ![.id ℝ ℂ, mulI] 0 - D
  have hPJ (J : SobolevField hX) : ∀ᵐ z ∂(surfaceMetric hX).volume,
      P J z = (weakJet hX J z).2.1 + I * (weakJet hX J z).2.2 - L z (weakJet hX J z) := by
    filter_upwards [ae_diracOperator_eq hX J, hD J,
      Lp.coeFn_sub (F.diracOperator ![.id ℝ ℂ, mulI] 0 J) (D J)] with z h1 h2 h3
    rw [← h1, ← h2]
    exact h3
  have hn (f : SquareField hX) {f' : surface C → ℂ} (h : f =ᵐ[(surfaceMetric hX).volume] f') :
      ∫ z, ‖f' z‖ ^ 2 ∂(surfaceMetric hX).volume = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h] with z hz
    rw [real_inner_self_eq_norm_sq, hz]
  refine ⟨(2 * c) ^ 2, fun δ g hδ hg hgs => ?_⟩
  have hg2 := memLp_of_tsupport_subset hX hg hgs 2
  set G : SquareField hX := hg2.toLp
  have hGg : G =ᵐ[(surfaceMetric hX).volume] fun z => g z := hg2.coeFn_toLp
  obtain ⟨K, ⟨hK, hK0⟩, -⟩ := hR G 0
  have hKc := hcK K G hK
  rw [hK0, abs_zero, add_zero] at hKc
  have hPK : P K = G := Lp.ext <| by
    filter_upwards [hPJ K, hK] with z h1 h2
    rw [h1, h2]
    ring
  -- a smooth function with compact support near the solution
  obtain ⟨J, w, hw, hJ, hJ1, hJ2⟩ : ∃ (J : SobolevField hX) (w : surface C → ℂ),
      HasCompactSupport w ∧ F.IsJet J.1 w ∧ ‖J‖ ≤ 2 * c * ‖G‖ ∧ ‖P J - G‖ ≤ √δ * ‖G‖ := by
    rcases eq_or_ne G 0 with h0 | h0
    · exact ⟨0, 0, .zero, .zero, by simp [h0]⟩
    have h1 : 0 < ‖G‖ := norm_pos_iff.2 h0
    set ε := min (c * ‖G‖) (√δ * ‖G‖ / (‖P‖ + 1))
    have h2 : 0 < ε := by positivity
    obtain ⟨J, h3, w, hw, hJ⟩ := Metric.dense_iff.1 F.dense_isJet K ε h2
    have h3 : ‖J - K‖ ≤ ε := (mem_ball_iff_norm.1 h3).le
    refine ⟨J, w, hw, hJ, ?_, ?_⟩
    · linarith [norm_le_norm_add_norm_sub' J K, min_le_left (c * ‖G‖) (√δ * ‖G‖ / (‖P‖ + 1))]
    · rw [← hPK, ← map_sub, hPK]
      refine (P.le_of_opNorm_le (le_add_of_nonneg_right zero_le_one) _).trans ?_
      exact (le_div_iff₀' (by positivity)).1 (h3.trans (min_le_right _ _))
  obtain ⟨h, hh, hhw⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hw
  obtain rfl : (fun z : surface C => h z) = w := funext hhw
  refine ⟨h, hh.1, fun p hp hp' => ?_, ?_, ?_⟩
  · exact notMem_tsupport_iff_eventuallyEq.2 (hh.2 p hp') hp
  · rw [hn _ hGg, hn (F.jetValue J) hJ.fst_ae_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_fst_le _ J.1).trans hJ1) 2
  · rw [hn _ hGg, hn (P J - G)]
    · refine (pow_le_pow_left₀ (norm_nonneg _) hJ2 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt hδ.le]
    · filter_upwards [Lp.coeFn_sub (P J) G, hPJ J, hGg, weakJet_ae_eq hX hJ] with z h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, surfaceOperator_zero_eq X h z.2]

end SeibergWitten.VortexSurface
