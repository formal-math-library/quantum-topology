/-
A closed set with one point in each small section near a circle is a graph there.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-!
# Graphs from sections

Let a solid torus `S¹ × ℂ` be mapped into a space with a closed set `F`. If near each point of the
core `F` lies over `Re w ≥ 0`, meets each line `Re w = r` at most once, and for `r ≥ 0` meets it as
near the core as wanted, then near the core it is the graph `Im w = g (z, Re w)` of a continuous
function with `g (z, 0) = 0`.

## Main result

* `SkeinStructure.StateSurface.exists_graph_of_sections`
-/

open Set Filter Topology

namespace SkeinStructure.StateSurface

/-- **A graph from sections.** -/
theorem exists_graph_of_sections {X : Type*} [TopologicalSpace X] {μ : Circle × ℂ → X}
    (hμ : Continuous μ) {F : Set X} (hF : IsClosed F)
    (hU : ∀ z₀ : Circle, ∀ᶠ p : Circle × ℝ × ℝ × ℝ in 𝓝 (z₀, 0, 0, 0),
      μ (p.1, ⟨p.2.1, p.2.2.1⟩) ∈ F →
        0 ≤ p.2.1 ∧ (μ (p.1, ⟨p.2.1, p.2.2.2⟩) ∈ F → p.2.2.1 = p.2.2.2))
    (hE : ∀ z₀ : Circle, ∀ ρ > 0, ∀ᶠ p : Circle × ℝ in 𝓝 (z₀, 0),
      0 ≤ p.2 → ∃ s, |s| ≤ ρ ∧ μ (p.1, ⟨p.2, s⟩) ∈ F) :
    ∃ g : C(Circle × ℝ, ℝ), (∀ z, g (z, 0) = 0) ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∀ z, μ (z, w) ∈ F ↔ 0 ≤ w.re ∧ w.im = g (z, w.re) := by
  -- uniform forms of the hypotheses
  have hswap : ∀ {Y : Type} [TopologicalSpace Y] (y : Y) (z : Circle),
      Tendsto (fun q : Y × Circle => (q.2, q.1)) (𝓝 (y, z)) (𝓝 (z, y)) := fun y z =>
    continuous_swap.tendsto (y, z)
  obtain ⟨η, hη, hηU⟩ := Metric.eventually_nhds_iff.1 <|
    isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ × ℝ × ℝ))
      (P := fun q (z : Circle) => μ (z, ⟨q.1, q.2.1⟩) ∈ F →
        0 ≤ q.1 ∧ (μ (z, ⟨q.1, q.2.2⟩) ∈ F → q.2.1 = q.2.2))
      fun z _ => (hswap (0, 0, 0) z).eventually (hU z)
  obtain ⟨θ, hθ, hθE⟩ := Metric.eventually_nhds_iff.1 <|
    isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun r (z : Circle) => 0 ≤ r → ∃ s, |s| ≤ η / 2 ∧ μ (z, ⟨r, s⟩) ∈ F)
      fun z _ => (hswap (0 : ℝ) z).eventually (hE z (η / 2) (half_pos hη))
  set ρ := min (η / 2) (θ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hη) (half_pos hθ)
  have huniq : ∀ z r s s', |r| ≤ ρ → |s| ≤ η / 2 → |s'| ≤ η / 2 → μ (z, ⟨r, s⟩) ∈ F →
      0 ≤ r ∧ (μ (z, ⟨r, s'⟩) ∈ F → s = s') := by
    intro z r s s' hr hs hs' h
    refine hηU (y := (r, s, s')) ?_ z (mem_univ z) h
    simp only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_lt (by linarith [min_le_left (η / 2) (θ / 2)]) (max_lt (by linarith) (by linarith))
  -- the graph over the compact strip
  let T : Set (Circle × ℝ × ℝ) := {q | q.2.1 ∈ Icc 0 ρ ∧ q.2.2 ∈ Icc (-(η / 2)) (η / 2) ∧
    μ (q.1, ⟨q.2.1, q.2.2⟩) ∈ F}
  have hT : IsCompact T := by
    refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_
      (fun q hq => ⟨mem_univ q.1, hq.1, hq.2.1⟩)
    refine IsClosed.inter (isClosed_Icc.preimage (by fun_prop))
      (IsClosed.inter (isClosed_Icc.preimage (by fun_prop)) (hF.preimage (hμ.comp ?_)))
    exact continuous_fst.prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd)
  have := isCompact_iff_compactSpace.1 hT
  let π : T → Circle × Icc (0 : ℝ) ρ := fun q => (q.1.1, ⟨q.1.2.1, q.2.1⟩)
  have hbij : Function.Bijective π := by
    constructor
    · rintro ⟨⟨z, r, s⟩, hr, hs, hm⟩ ⟨⟨z', r', s'⟩, hr', hs', hm'⟩ h
      simp only [π, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
      exact (huniq z r s s' (abs_le.2 ⟨by linarith [hr.1], hr.2⟩) (abs_le.2 hs) (abs_le.2 hs') hm).2
        hm'
    · rintro ⟨z, r, hr⟩
      obtain ⟨s, hs, hm⟩ := hθE (y := r) (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr.1]
        linarith [hr.2, min_le_right (η / 2) (θ / 2)]) z (mem_univ z) hr.1
      exact ⟨⟨(z, r, s), hr, abs_le.1 hs, hm⟩, rfl⟩
  let h : T ≃ₜ Circle × Icc (0 : ℝ) ρ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π hbij)
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_fst.comp continuous_snd).comp continuous_subtype_val).subtype_mk _))
  let g : C(Circle × ℝ, ℝ) :=
    ⟨fun p => (h.symm (p.1, projIcc 0 ρ hρ0.le p.2)).1.2.2, by
      exact (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp
        (h.symm.continuous.comp
          (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))⟩
  have hg : ∀ z r, r ∈ Icc 0 ρ → |g (z, r)| ≤ η / 2 ∧ μ (z, ⟨r, g (z, r)⟩) ∈ F := by
    intro z r hr
    set q := h.symm (z, projIcc 0 ρ hρ0.le r)
    have hq : π q = (z, projIcc 0 ρ hρ0.le r) := h.apply_symm_apply _
    simp only [π, projIcc_of_mem hρ0.le hr, Prod.mk.injEq, Subtype.mk.injEq] at hq
    refine ⟨abs_le.2 q.2.2.1, ?_⟩
    have := q.2.2.2
    rw [hq.1, hq.2] at this
    exact this
  refine ⟨g, fun z => ?_, ?_⟩
  · obtain ⟨hb, hm⟩ := hg z 0 ⟨le_rfl, hρ0.le⟩
    refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun e he => ?_)
    obtain ⟨s, hs, hs'⟩ := (hE z (min e (η / 2)) (lt_min he (half_pos hη))).self_of_nhds le_rfl
    rw [(huniq z 0 (g (z, 0)) s (by rw [abs_zero]; exact hρ0.le) hb
      (hs.trans (min_le_right _ _)) hm).2 hs']
    exact hs.trans (min_le_left _ _)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ0] with w hw z
    rw [mem_ball_zero_iff] at hw
    have hre : |w.re| ≤ ρ := (Complex.abs_re_le_norm w).trans hw.le
    have him : |w.im| ≤ η / 2 :=
      ((Complex.abs_im_le_norm w).trans hw.le).trans (min_le_left _ _)
    constructor
    · intro hm
      obtain ⟨hb, hg'⟩ := hg z w.re ⟨(huniq z w.re w.im 0 hre him (by
        rw [abs_zero]; linarith) hm).1, (abs_le.1 hre).2⟩
      exact ⟨(huniq z w.re w.im (g (z, w.re)) hre him hb hm).1,
        (huniq z w.re w.im (g (z, w.re)) hre him hb hm).2 hg'⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨-, hg'⟩ := hg z w.re ⟨h0, (abs_le.1 hre).2⟩
      rw [show w = ⟨w.re, g (z, w.re)⟩ from Complex.ext rfl h1]
      exact hg'

end SkeinStructure.StateSurface
