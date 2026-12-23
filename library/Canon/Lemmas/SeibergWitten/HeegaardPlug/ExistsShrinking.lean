/-
Closed neighbourhoods of the handles of a plug that shrink with them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Thinning
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Closed neighbourhoods of thin handles

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_isShrinking`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} [T2Space M] [CompactSpace M] {thin : ℕ → Set (S × ℝ)}
  {T L : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L}

/-- **Closed neighbourhoods of the handles** that shrink with them. -/
theorem IsThinning.exists_isShrinking (hF : IsThinning F) (hT : 6 < T) : ∃ A, IsShrinking F A := by
  have := Manifold.metrizableSpace (𝓡 3) M
  let := TopologicalSpace.metrizableSpaceMetric M
  have hH (n) : IsCompact (F n).handles := (F n).isClosed_handles.isCompact
  choose δ hδ hδF using fun n =>
    (hH n).exists_cthickening_subset_open isOpen_interior (hF.handles_subset n)
  let r (n : ℕ) : ℝ := min (δ n) (1 / (n + 1))
  have hr (n) : 0 < r n := lt_min (hδ n) (by positivity)
  have hr0 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, r n < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).mono fun n hn =>
      (min_le_right _ _).trans_lt hn
  have h1 (n x) (hx : x ∈ cthickening (r n) (F n).handles) :
      ∃ y ∈ (F n).handles, dist x y ≤ r n := by
    rw [(hH n).cthickening_eq_biUnion_closedBall (hr n).le] at hx
    simpa using hx
  refine ⟨fun n => cthickening (r n) (F n).handles, fun n => isClosed_cthickening,
    fun n => (self_subset_thickening (hr n) _).trans (thickening_subset_interior_cthickening _ _),
    fun x hx => ?_, fun ε hε => ?_⟩
  · obtain ⟨⟨N, η⟩, ⟨-, hη⟩, h2⟩ := (atTop_basis.prod nhds_basis_ball).eventually_iff.1
      (hF.eventually_notMem_handles x hx)
    filter_upwards [((eventually_ge_atTop N).and (hr0 (η / 2) (half_pos hη))).prod_mk
      (ball_mem_nhds x (half_pos hη))] with p hp hpA
    obtain ⟨y, hy, hpy⟩ := h1 p.1 p.2 hpA
    refine h2 (x := (p.1, y)) ⟨hp.1.1, ?_⟩ hy
    calc dist y x ≤ dist p.2 y + dist p.2 x := dist_triangle_left ..
      _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt (hpy.trans hp.1.2.le) hp.2
      _ = η := add_halves η
  · have hT0 : 0 < T := by linarith
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 ((continuousAt_arg one_mem_slitPlane).abs
      |>.eventually_lt_const (u := π / T * ε) (by simp; positivity))
    obtain ⟨d, hd, h3⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (F 0).contMDiff_winding.continuous) η hη
    filter_upwards [hr0 d hd, hF.eventually_handles (ε / 2) (half_pos hε)] with n hn h4 x hx
    obtain ⟨y, hy, hxy⟩ := h1 n x hx
    obtain ⟨t, ht, hty⟩ := h4 y hy
    have h0 : interior {x | ‖(F 0).winding x‖ = 1} ⊆ {x | ‖(F 0).winding x‖ = 1} := interior_subset
    have hx1 : ‖(F 0).winding x‖ = 1 := h0 (hδF n (cthickening_mono (min_le_left _ _) _ hx))
    have hy1 : ‖(F 0).winding y‖ = 1 := h0 (hF.handles_subset n hy)
    have hy0 : (F 0).winding y ≠ 0 := norm_ne_zero_iff.1 (hy1 ▸ one_ne_zero)
    set q := (F 0).winding x / (F 0).winding y with hq
    have h5 : |arg q| < π / T * ε := h2 (by
      rw [dist_eq_norm, hq, div_sub_one hy0, norm_div, hy1, div_one, ← dist_eq_norm]
      exact h3 (hxy.trans_lt hn))
    have h6 : |arg q * T / (2 * π)| < ε / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hT0, abs_of_pos (by positivity : 0 < 2 * π),
        div_lt_iff₀ (by positivity)]
      calc |arg q| * T < π / T * ε * T := by gcongr
        _ = ε / 2 * (2 * π) := by field_simp
    refine ⟨t + arg q * T / (2 * π), ?_, ?_⟩
    · refine ht.imp (fun h => ?_) fun h => ?_ <;> rw [add_sub_right_comm] <;>
      exact (abs_add_le _ _).trans_lt (by linarith)
    · have h7 := norm_mul_exp_arg_mul_I q
      rw [hq, norm_div, hx1, hy1, div_one, ofReal_one, one_mul, ← hq] at h7
      have hTc : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT0.ne'
      rw [← div_mul_cancel₀ ((F 0).winding x) hy0, ← hq]
      refine (congrArg (· * _) h7.symm).trans ?_
      rw [hty, ← exp_add]
      congr 1
      push_cast
      field_simp
      ring

end SeibergWitten.HeegaardPlug
