/-
Limits along an ultrafilter of bounded holomorphic functions on a disc.
-/
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Limits of bounded holomorphic functions along an ultrafilter

Holomorphic functions on a disc with a common bound converge along every ultrafilter, uniformly on
smaller discs, to a holomorphic function; the same limit results after composing them with maps
which tend to the identity.

## Main results

* `StableMappingClass.Moduli.exists_limit_of_bounded`.
-/

open Set Filter Topology Metric

namespace StableMappingClass.Moduli

/-- A holomorphic function bounded by `M` on a disc of radius `R` is `2 M / (R - ρ)`-Lipschitz on
the concentric closed disc of radius `ρ < R`. -/
theorem norm_sub_le_of_bounded {G : ℂ → ℂ} {c : ℂ} {R ρ M : ℝ} (hρ : ρ < R)
    (hd : DifferentiableOn ℂ G (ball c R)) (hM : ∀ w ∈ ball c R, ‖G w‖ ≤ M) {v w : ℂ}
    (hv : v ∈ closedBall c ρ) (hw : w ∈ closedBall c ρ) :
    ‖G v - G w‖ ≤ 2 * M / (R - ρ) * ‖v - w‖ := by
  have hsub : ball w (R - ρ) ⊆ ball c R := by
    refine ball_subset ?_
    rw [sub_sub_cancel]
    exact hw
  have h2 : ∀ z ∈ ball c R, ‖G z - G w‖ ≤ 2 * M := fun z hz =>
    (norm_sub_le _ _).trans (by linarith [hM z hz, hM w (closedBall_subset_ball hρ hw)])
  rcases lt_or_ge (dist v w) (R - ρ) with h | h
  · have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono hsub)
      (R₂ := 2 * M) (fun z hz => mem_closedBall_iff_norm.2 (h2 z (hsub hz))) h
    rwa [dist_eq_norm, dist_eq_norm] at this
  · refine (h2 v (closedBall_subset_ball hρ hv)).trans ?_
    rw [dist_eq_norm] at h
    have h0 : 0 ≤ 2 * M := le_trans (norm_nonneg _) (h2 v (closedBall_subset_ball hρ hv))
    calc 2 * M = 2 * M / (R - ρ) * (R - ρ) :=
          (div_mul_cancel₀ _ (ne_of_gt (sub_pos.2 hρ))).symm
      _ ≤ 2 * M / (R - ρ) * ‖v - w‖ :=
          mul_le_mul_of_nonneg_left h (div_nonneg h0 (sub_pos.2 hρ).le)

/-- **Bounded holomorphic functions converge along an ultrafilter.**  If eventually `G a` is
holomorphic and bounded by `M` on a disc, there is a holomorphic `H` on the disc to which
`G a ∘ χ a` tends uniformly on each smaller closed disc, for all maps `χ a` tending uniformly to
the identity there. -/
theorem exists_limit_of_bounded {α : Type*} (u : Ultrafilter α) {G : α → ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (h : ∀ᶠ a in (u : Filter α), DifferentiableOn ℂ (G a) (ball c R) ∧
      ∀ w ∈ ball c R, ‖G a w‖ ≤ M) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball c R) ∧
      ∀ ρ < R, ∀ χ : α → ℂ → ℂ, TendstoUniformlyOn χ id (u : Filter α) (closedBall c ρ) →
        TendstoUniformlyOn (fun a w => G a (χ a w)) H (u : Filter α) (closedBall c ρ) := by
  have hpt : ∀ w, ∃ y, w ∈ ball c R → Tendsto (fun a => G a w) (u : Filter α) (𝓝 y) := by
    intro w
    by_cases hw : w ∈ ball c R
    · obtain ⟨y, -, hy⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_closedBall (0 : ℂ) M)
        (u.map fun a => G a w) (le_principal_iff.2
          (h.mono fun a ha => mem_closedBall_zero_iff.2 (ha.2 w hw)))
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose H hH using hpt
  have hlip : ∀ ρ < R, ∀ v ∈ closedBall c ρ, ∀ w ∈ closedBall c ρ,
      ‖H v - H w‖ ≤ 2 * M / (R - ρ) * ‖v - w‖ := fun ρ hρ v hv w hw =>
    le_of_tendsto ((hH v (closedBall_subset_ball hρ hv)).sub
      (hH w (closedBall_subset_ball hρ hw))).norm
      (h.mono fun a ha => norm_sub_le_of_bounded hρ ha.1 ha.2 hv hw)
  have hunif : ∀ ρ < R, TendstoUniformlyOn G H (u : Filter α) (closedBall c ρ) := by
    intro ρ hρ
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set L := max (2 * M / (R - ρ)) 0 + 1 with hL
    have hL0 : 0 < L := by positivity
    obtain ⟨t, htsub, htfin, htcov⟩ :=
      finite_cover_balls_of_compact (isCompact_closedBall c ρ) (show ε / (4 * L) > 0 by positivity)
    filter_upwards [h, htfin.eventually_all.2 fun v hv => (Metric.tendsto_nhds.1
      (hH v (closedBall_subset_ball hρ (htsub hv)))) (ε / 4) (by linarith)] with a ha hta w hw
    obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (htcov hw)
    have hvb : v ∈ closedBall c ρ := htsub hv
    have hd : ‖w - v‖ < ε / (4 * L) := by rwa [← dist_eq_norm]
    have hle : 2 * M / (R - ρ) ≤ L := by
      rw [hL]; linarith [le_max_left (2 * M / (R - ρ)) 0]
    have h1 : ‖H w - H v‖ ≤ ε / 4 :=
      calc ‖H w - H v‖ ≤ L * ‖w - v‖ :=
            (hlip ρ hρ w hw v hvb).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        _ ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left hd.le hL0.le
        _ = ε / 4 := by field_simp
    have h2 : ‖G a v - G a w‖ ≤ ε / 4 :=
      calc ‖G a v - G a w‖ ≤ L * ‖v - w‖ :=
            (norm_sub_le_of_bounded hρ ha.1 ha.2 hvb hw).trans
              (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        _ ≤ L * (ε / (4 * L)) := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hd.le hL0.le
        _ = ε / 4 := by field_simp
    have h3 := hta v hv
    rw [dist_eq_norm, norm_sub_rev] at h3
    rw [dist_eq_norm]
    calc ‖H w - G a w‖ = ‖(H w - H v) + (H v - G a v) + (G a v - G a w)‖ := by ring_nf
      _ ≤ ‖H w - H v‖ + ‖H v - G a v‖ + ‖G a v - G a w‖ := norm_add₃_le
      _ < ε := by linarith
  refine ⟨H, ?_, fun ρ hρ χ hχ => ?_⟩
  · refine TendstoLocallyUniformlyOn.differentiableOn (φ := (u : Filter α)) (F := G) ?_
      (h.mono fun a ha => ha.1) isOpen_ball
    intro s hs x hx
    refine ⟨closedBall c ((dist x c + R) / 2), mem_nhdsWithin_of_mem_nhds (mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball.2 ?_)) ball_subset_closedBall),
      hunif _ ?_ s hs⟩
    · linarith [mem_ball.1 hx]
    · linarith [mem_ball.1 hx]
  · obtain ⟨ρ', h1, h2⟩ := exists_between hρ
    rw [Metric.tendstoUniformlyOn_iff] at hχ ⊢
    intro ε hε
    set L := max (2 * M / (R - ρ')) 0 + 1 with hL
    have hL0 : 0 < L := by positivity
    filter_upwards [h, Metric.tendstoUniformlyOn_iff.1 (hunif ρ hρ) (ε / 2) (by linarith),
      hχ (min (ρ' - ρ) (ε / (2 * L))) (lt_min (by linarith) (by positivity))] with a ha hG hc w hw
    have hcw := hc w hw
    rw [id, dist_eq_norm] at hcw
    have hw' : w ∈ closedBall c ρ' := closedBall_subset_closedBall h1.le hw
    have hχw : χ a w ∈ closedBall c ρ' := by
      rw [mem_closedBall_iff_norm] at hw ⊢
      calc ‖χ a w - c‖ = ‖(w - c) - (w - χ a w)‖ := by ring_nf
        _ ≤ ‖w - c‖ + ‖w - χ a w‖ := norm_sub_le _ _
        _ ≤ ρ' := by linarith [min_le_left (ρ' - ρ) (ε / (2 * L))]
    have hle : 2 * M / (R - ρ') ≤ L := by
      rw [hL]; linarith [le_max_left (2 * M / (R - ρ')) 0]
    have h3 : ‖G a w - G a (χ a w)‖ ≤ ε / 2 :=
      calc ‖G a w - G a (χ a w)‖ ≤ L * ‖w - χ a w‖ :=
            (norm_sub_le_of_bounded h2 ha.1 ha.2 hw' hχw).trans
              (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
        _ ≤ L * (ε / (2 * L)) :=
            mul_le_mul_of_nonneg_left (hcw.le.trans (min_le_right _ _)) hL0.le
        _ = ε / 2 := by field_simp
    have h4 := hG w hw
    rw [dist_eq_norm] at h4 ⊢
    calc ‖H w - G a (χ a w)‖ = ‖(H w - G a w) + (G a w - G a (χ a w))‖ := by ring_nf
      _ ≤ ‖H w - G a w‖ + ‖G a w - G a (χ a w)‖ := norm_add_le _ _
      _ < ε := by linarith

end StableMappingClass.Moduli
