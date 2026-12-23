/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistWindow
import Canon.Lemmas.Skein.Wall.WallIsotopy
import Canon.Lemmas.Skein.Wall.ChartJet
import Canon.Lemmas.Skein.Wall.WallGap
import Canon.Lemmas.Skein.Wall.ThinWall
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.CoreCrossing
import Canon.Lemmas.Skein.Wall.RealisationUnique

/-!
# Families of germs which are exactly vertical at the wall

Let `(C u, A u)` be a smooth family of germs of tangles whose cores are in good position with
respect to a wall `W` at all times of `[0, 1]`, and which is *exactly vertical at the wall* up
to one width `τ` at all times (`Skein.KRel.IsExactAtWall`): at every wall parameter of a core
the transversal is a vertical segment run through upwards.  Then the thin bands of every small
width cross the wall vertically and transversally, with distinct heights over each connected
component of `W`, at all times; so the family is a wall isotopy of its thin bands
(`Skein.KRel.isWallIsotopic_thinBand`).

The point is that a thin band has no points over the wall but those of the transversals at the
wall parameters.  Near a wall parameter `(u₀, s₀)` the first coordinate, in a wall chart, of the
point `(s, t)` of the band at the time `u` has a derivative in `s` of one sign
(`Skein.KRel.IsWallChart.exists_pos_forall_strictMonoOn_chart_elim`): it is strictly monotone in
`s`.  At the time `u` the core has a wall parameter `S` near `s₀`, by the intermediate value
theorem; the coordinate vanishes along the transversal at `S`, which is vertical; so `(S, t)` is
the only point of the band near `(s₀, 0)` over the wall with the second parameter `t`.  The
square of the times and parameters in `[0, 1]` is compact, which gives one width for all times.

## Main results

* `Skein.KRel.IsWallChart.exists_pos_forall_strictMonoOn_chart_elim`: the box about a transverse
  wall point of a core, on which the bands cross the lines parallel to the wall in one
  direction.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_core_mem_wall_of_isExactAtWall`: the points
  of thin bands over the wall lie on the transversals at the wall parameters, and there the
  curves parallel to the core cross the wall transversally.
* `Skein.KRel.IsTangleGermFamily.exists_pos_forall_isVerticalCrossing`: the thin bands of a
  family which is exactly vertical at the wall cross the wall vertically, for one width at all
  times.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-! ### The box about a transverse wall point -/

/-- **The box about a transverse wall point.**  Let the first coordinate, in a wall chart, of
the shadow of the core of the component `k` of a family of germs of tangles have nonzero
derivative at the parameter `s₀` at the time `u₀`.  Then for the times `u` near `u₀`, the
parameters `s` near `s₀` and the small transversal parameters `t`, the point `(s, t)` of the
band lies over the domain of the chart, the first coordinate of its shadow has a nonzero
derivative in `s`, and, multiplied by a nonzero constant, it is strictly increasing in `s`. -/
theorem IsWallChart.exists_pos_forall_strictMonoOn_chart_elim (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) {u₀ s₀ : ℝ}
    (hs : s₀ ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (C u₀) (A u₀) k s₀).1 ∈ e.source)
    (hd : deriv (fun s' => e (core (C u₀) (A u₀) k s').1 0) s₀ ≠ 0) :
    ∃ ε > 0, ∃ d₀ : ℝ, d₀ ≠ 0 ∧
      (∀ u s t : ℝ, |u - u₀| < ε → |s - s₀| < ε → |t| < ε →
        s ∈ interior (coreDom (n := n) (m := m) k) ∧
        (Sum.elim (C u) (A u) k (s, t)).1 ∈ e.source ∧
        ∃ d : ℝ, d ≠ 0 ∧
          HasDerivAt (fun s' => e (Sum.elim (C u) (A u) k (s', t)).1 0) d s) ∧
      ∀ u t : ℝ, |u - u₀| < ε → |t| < ε →
        StrictMonoOn (fun s => d₀ * e (Sum.elim (C u) (A u) k (s, t)).1 0)
          (Ioo (s₀ - ε) (s₀ + ε)) := by
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ × ℝ × ℝ, q₀ = (u₀, s₀, 0) := ⟨_, rfl⟩
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ × ℝ × ℝ → ℝ, ∀ q,
      g q = Fibred.fibreInv ψ (Sum.elim (C q.1) (A q.1) k q.2) 0 := ⟨_, fun _ => rfl⟩
  have hproj : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hg : ContDiffAt ℝ ∞ g q₀ := by
    have h1 : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim (C q.1) (A q.1) k q.2) 0) q₀ := by
      rw [hq₀]
      exact hproj.contDiffAt.comp (u₀, s₀, 0) (hψ.contDiffAt_fibreInv_elim hG hs hsrc)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hg_def)
  have hcont : ContinuousAt (fun q : ℝ × ℝ × ℝ => (Sum.elim (C q.1) (A q.1) k q.2).1) q₀ := by
    rw [hq₀]
    exact continuous_fst.continuousAt.comp (hG.contMDiffAt_elim k hs).continuousAt
  have hsrc' : (Sum.elim (C q₀.1) (A q₀.1) k q₀.2).1 ∈ e.source := by
    rw [hq₀]
    rwa [← core_eq_elim]
  have hmem : ∀ᶠ q in 𝓝 q₀, (Sum.elim (C q.1) (A q.1) k q.2).1 ∈ e.source :=
    hcont.eventually (e.open_source.mem_nhds hsrc')
  have heq : ∀ᶠ q in 𝓝 q₀, e (Sum.elim (C q.1) (A q.1) k q.2).1 0 = g q := by
    filter_upwards [hmem] with q hq
    rw [hg_def]
    exact hψ.chart_fst_apply_zero hq
  have hfd : ContinuousAt (fderiv ℝ g) q₀ := (hg.fderiv_right (m := 0) (by simp)).continuousAt
  have hg1 : ContDiffAt ℝ 1 g q₀ := hg.of_le (by simp)
  have hdiff : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ g q := by
    filter_upwards [hg1.eventually (by simp)] with q hq
    exact hq.differentiableAt (by simp)
  -- the derivative along the core, at a fixed time and transversal parameter
  have hline : ∀ q : ℝ × ℝ × ℝ, HasDerivAt (fun s' : ℝ => ((q.1, s', q.2.2) : ℝ × ℝ × ℝ))
      ((0 : ℝ), (1 : ℝ), (0 : ℝ)) q.2.1 := fun q =>
    (hasDerivAt_const q.2.1 q.1).prodMk
      ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
  have hder : ∀ q : ℝ × ℝ × ℝ, DifferentiableAt ℝ g q →
      (∀ᶠ q' in 𝓝 q, e (Sum.elim (C q'.1) (A q'.1) k q'.2).1 0 = g q') →
      HasDerivAt (fun s' => e (Sum.elim (C q.1) (A q.1) k (s', q.2.2)).1 0)
        (fderiv ℝ g q (0, 1, 0)) q.2.1 := by
    intro q hq hev
    have h1 : HasDerivAt (fun s' : ℝ => g (q.1, s', q.2.2)) (fderiv ℝ g q (0, 1, 0)) q.2.1 :=
      hq.hasFDerivAt.comp_hasDerivAt q.2.1 (hline q)
    refine h1.congr_of_eventuallyEq ?_
    have htend : Tendsto (fun s' : ℝ => ((q.1, s', q.2.2) : ℝ × ℝ × ℝ)) (𝓝 q.2.1) (𝓝 q) :=
      (hline q).continuousAt.tendsto
    exact htend.eventually hev
  obtain ⟨d₀, hd₀_def⟩ : ∃ d₀ : ℝ, d₀ = fderiv ℝ g q₀ (0, 1, 0) := ⟨_, rfl⟩
  have hd₀ : d₀ ≠ 0 := by
    have h1 := hder q₀ hdiff.self_of_nhds heq
    have h2 : (fun s' => e (core (C u₀) (A u₀) k s').1 0) =
        fun s' => e (Sum.elim (C q₀.1) (A q₀.1) k (s', q₀.2.2)).1 0 := by
      funext s'
      rw [hq₀, core_eq_elim]
    have h3 : q₀.2.1 = s₀ := by rw [hq₀]
    rw [h2, ← h3, h1.deriv, ← hd₀_def] at hd
    exact hd
  have hpos : ∀ᶠ q in 𝓝 q₀, 0 < d₀ * fderiv ℝ g q (0, 1, 0) := by
    have hc : ContinuousAt (fun q => d₀ * fderiv ℝ g q (0, 1, 0)) q₀ :=
      continuousAt_const.mul (hfd.clm_apply continuousAt_const)
    refine hc.eventually (Ioi_mem_nhds ?_)
    change 0 < d₀ * fderiv ℝ g q₀ (0, 1, 0)
    rw [← hd₀_def]
    exact mul_self_pos.2 hd₀
  have hint : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, q.2.1 ∈ interior (coreDom (n := n) (m := m) k) := by
    refine (continuous_fst.comp continuous_snd).continuousAt.eventually ?_
    rw [hq₀]
    exact isOpen_interior.mem_nhds hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hmem.and (hdiff.and (heq.eventually_nhds.and (hpos.and hint))))
  have hbox : ∀ u s t : ℝ, |u - u₀| < ε → |s - s₀| < ε → |t| < ε →
      s ∈ interior (coreDom (n := n) (m := m) k) ∧
      (Sum.elim (C u) (A u) k (s, t)).1 ∈ e.source ∧
      ∃ d : ℝ, 0 < d₀ * d ∧
        HasDerivAt (fun s' => e (Sum.elim (C u) (A u) k (s', t)).1 0) d s := by
    intro u s t hu hs' ht
    have hq : ((u, s, t) : ℝ × ℝ × ℝ) ∈ Metric.ball q₀ ε := by
      rw [hq₀, Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        Real.dist_eq, sub_zero]
      exact max_lt hu (max_lt hs' ht)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hball _ hq
    exact ⟨h5, h1, _, h4, hder (u, s, t) h2 h3⟩
  refine ⟨ε, hε, d₀, hd₀, fun u s t hu hs' ht => ?_, fun u t hu ht => ?_⟩
  · obtain ⟨h1, h2, d, hd, h3⟩ := hbox u s t hu hs' ht
    exact ⟨h1, h2, d, fun h0 => by rw [h0, mul_zero] at hd; exact lt_irrefl _ hd, h3⟩
  · have hin : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), |s - s₀| < ε := fun s hs' => by
      rw [abs_lt]
      exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    have hD : ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∃ d : ℝ, 0 < d₀ * d ∧
        HasDerivAt (fun s' => d₀ * e (Sum.elim (C u) (A u) k (s', t)).1 0) (d₀ * d) s := by
      intro s hs'
      obtain ⟨-, -, d, hd, h3⟩ := hbox u s t hu (hin s hs') ht
      exact ⟨d, hd, h3.const_mul d₀⟩
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s hs' => ?_) fun s hs' => ?_
    · obtain ⟨d, -, h3⟩ := hD s hs'
      exact h3.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hs'
      obtain ⟨d, hd, h3⟩ := hD s hs'
      rw [h3.deriv]
      exact hd

/-! ### Thin bands meet the wall on the transversals at the wall parameters -/

/-- **Near a transverse wall parameter.**  Let the family be exactly vertical at the wall at
all times of `[0, 1]`, and let `(u₀, s₀)` be a wall parameter of the component `k` at which the
core crosses the wall transversally.  For the times `u` of `[0, 1]` near `u₀`, the parameters
`s` near `s₀` and the small `t`: if the point `(s, t)` of the band lies over the wall, then `s`
is a wall parameter of the core at the time `u`, and the curve parallel to the core through this
point crosses the wall transversally. -/
theorem IsTangleGermFamily.eventually_core_mem_wall_of_isExactAtWall
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) {u₀ s₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k)
    (hW₀ : (core (C u₀) (A u₀) k s₀).1 ∈ W) (htr : IsCoreTransverse o W (C u₀) (A u₀))
    {τ : ℝ} (hτ : 0 < τ) (hex : ∀ u ∈ Icc (0 : ℝ) 1, IsExactAtWall W (C u) (A u) τ) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), u₀, s₀), z.2.1 ∈ Icc (0 : ℝ) 1 →
      (Sum.elim (C z.2.1) (A z.2.1) k (z.2.2, z.1)).1 ∈ W →
      (core (C z.2.1) (A z.2.1) k z.2.2).1 ∈ W ∧
      IsTransverseAtB I W (fun s' => (Sum.elim (C z.2.1) (A z.2.1) k (s', z.1)).1) z.2.2 := by
  obtain ⟨e, ψ, hψ, hsrc⟩ := hchart _ hW₀
  have hg₀ := hG.2.2 u₀ hu₀
  have hint := hψ.mem_interior_coreDom hg₀ hs₀ hsrc
  have h00 : e (core (C u₀) (A u₀) k s₀).1 0 = 0 := (hψ.mem_wall_iff _ hsrc).1 hW₀
  have hd := htr e ψ hψ k s₀ hs₀ hsrc h00
  obtain ⟨ε, hε, d₀, hd₀, hbox, hmono⟩ :=
    hψ.exists_pos_forall_strictMonoOn_chart_elim hG k hint hsrc hd
  -- the first chart coordinate along the cores, with the sign of the box
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, ∀ u s,
      f u s = d₀ * e (Sum.elim (C u) (A u) k (s, 0)).1 0 := ⟨_, fun _ _ => rfl⟩
  have hm₁ : s₀ - ε / 2 ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have hm₀ : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have hm₂ : s₀ + ε / 2 ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  have habs0 : |u₀ - u₀| < ε := by
    rw [sub_self, abs_zero]
    exact hε
  have habst : |(0 : ℝ)| < ε := by
    rw [abs_zero]
    exact hε
  have hf0 : f u₀ s₀ = 0 := by
    rw [hf, ← core_eq_elim, h00, mul_zero]
  have hneg : f u₀ (s₀ - ε / 2) < 0 := by
    have h1 := hmono u₀ 0 habs0 habst hm₁ hm₀ (by linarith)
    rw [← hf0, hf, hf]
    exact h1
  have hpos : 0 < f u₀ (s₀ + ε / 2) := by
    have h1 := hmono u₀ 0 habs0 habst hm₀ hm₂ (by linarith)
    rw [← hf0, hf, hf]
    exact h1
  -- continuity in the time
  have hcontu : ∀ s₁ : ℝ, |s₁ - s₀| < ε → ContinuousAt (fun u => f u s₁) u₀ := by
    intro s₁ hs₁
    obtain ⟨hint₁, hsrc₁, -⟩ := hbox u₀ s₁ 0 habs0 hs₁ habst
    have h2 : ContinuousAt (fun q : ℝ × ℝ × ℝ => Sum.elim (C q.1) (A q.1) k q.2)
        (u₀, s₁, 0) := (hG.contMDiffAt_elim k hint₁).continuousAt
    have h3 : ContinuousAt (fun u : ℝ => ((u, s₁, (0 : ℝ)) : ℝ × ℝ × ℝ)) u₀ := by fun_prop
    have h1 : ContinuousAt (fun u : ℝ => (Sum.elim (C u) (A u) k (s₁, 0)).1) u₀ :=
      continuous_fst.continuousAt.comp
        (ContinuousAt.comp (f := fun u : ℝ => ((u, s₁, (0 : ℝ)) : ℝ × ℝ × ℝ))
          (g := fun q : ℝ × ℝ × ℝ => Sum.elim (C q.1) (A q.1) k q.2) h2 h3)
    have h4 : ContinuousAt (fun u : ℝ => e (Sum.elim (C u) (A u) k (s₁, 0)).1) u₀ :=
      ContinuousAt.comp (g := e) (e.continuousAt hsrc₁) h1
    have h5 : ContinuousAt (fun u : ℝ => e (Sum.elim (C u) (A u) k (s₁, 0)).1 0) u₀ :=
      (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.comp h4
    exact (continuousAt_const.mul h5).congr (Eventually.of_forall fun u => (hf u s₁).symm)
  -- the wall parameter at the nearby times
  have hwall : ∀ᶠ u in 𝓝 u₀, |u - u₀| < ε ∧ ∃ s₁ ∈ Ioo (s₀ - ε) (s₀ + ε),
      e (Sum.elim (C u) (A u) k (s₁, 0)).1 0 = 0 := by
    have h1 : ∀ᶠ u in 𝓝 u₀, |u - u₀| < ε := by
      filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu
      rwa [Metric.mem_ball, Real.dist_eq] at hu
    have h2 := (hcontu (s₀ - ε / 2) (by rw [abs_lt]; constructor <;> linarith)).eventually
      (Iio_mem_nhds hneg)
    have h3 := (hcontu (s₀ + ε / 2) (by rw [abs_lt]; constructor <;> linarith)).eventually
      (Ioi_mem_nhds hpos)
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    refine ⟨hu1, ?_⟩
    have hcont : ContinuousOn (fun s => f u s) (Icc (s₀ - ε / 2) (s₀ + ε / 2)) := by
      intro s hs
      have hs' : |s - s₀| < ε := by
        rw [abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨-, -, d, -, hder⟩ := hbox u s 0 hu1 hs' habst
      exact ((continuousAt_const.mul hder.continuousAt).congr
        (Eventually.of_forall fun s' => (hf u s').symm)).continuousWithinAt
    obtain ⟨s₁, hs₁, hs₁0⟩ := intermediate_value_Icc (by linarith) hcont
      (show (0 : ℝ) ∈ Icc (f u (s₀ - ε / 2)) (f u (s₀ + ε / 2)) from
        ⟨(mem_Iio.1 hu2).le, (mem_Ioi.1 hu3).le⟩)
    refine ⟨s₁, ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩, ?_⟩
    have h4 : f u s₁ = 0 := hs₁0
    rw [hf] at h4
    exact (mul_eq_zero.1 h4).resolve_left hd₀
  -- the neighbourhood
  have hz1 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), u₀, s₀), |z.1| < ε ∧ |z.1| ≤ τ := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε ∧ |t| ≤ τ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε hτ)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ⟨ht.trans_le (min_le_left _ _), (ht.trans_le (min_le_right _ _)).le⟩
    exact (continuous_fst.tendsto ((0 : ℝ), u₀, s₀)).eventually h1
  have hz2 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), u₀, s₀), |z.2.1 - u₀| < ε ∧
      ∃ s₁ ∈ Ioo (s₀ - ε) (s₀ + ε), e (Sum.elim (C z.2.1) (A z.2.1) k (s₁, 0)).1 0 = 0 :=
    ((continuous_fst.comp continuous_snd).tendsto ((0 : ℝ), u₀, s₀)).eventually hwall
  have hz3 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), u₀, s₀), |z.2.2 - s₀| < ε := by
    have h1 : ∀ᶠ s in 𝓝 s₀, |s - s₀| < ε := by
      filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
      rwa [Metric.mem_ball, Real.dist_eq] at hs
    exact ((continuous_snd.comp continuous_snd).tendsto ((0 : ℝ), u₀, s₀)).eventually h1
  filter_upwards [hz1, hz2, hz3] with z hz1 hz2 hz3 huI hzW
  obtain ⟨t, u, s⟩ := z
  obtain ⟨ht, htτ⟩ := hz1
  obtain ⟨hu, s₁, hs₁, hs₁0⟩ := hz2
  have hs : |s - s₀| < ε := hz3
  have huI' : u ∈ Icc (0 : ℝ) 1 := huI
  have hzW' : (Sum.elim (C u) (A u) k (s, t)).1 ∈ W := hzW
  change (core (C u) (A u) k s).1 ∈ W ∧
    IsTransverseAtB I W (fun s' => (Sum.elim (C u) (A u) k (s', t)).1) s
  -- the wall parameter at the time `u`
  have hs₁abs : |s₁ - s₀| < ε := by
    rw [abs_lt]
    exact ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  obtain ⟨hs₁int, hs₁src, -⟩ := hbox u s₁ 0 hu hs₁abs habst
  have hs₁dom : s₁ ∈ coreDom (n := n) (m := m) k := interior_subset hs₁int
  have hs₁W : (core (C u) (A u) k s₁).1 ∈ W := by
    rw [core_eq_elim]
    exact (hψ.mem_wall_iff _ hs₁src).2 hs₁0
  obtain ⟨hvert, -⟩ := hex u huI' k s₁ hs₁dom hs₁W
  -- the first chart coordinate vanishes on the transversal at the wall parameter
  have hs₁t : e (Sum.elim (C u) (A u) k (s₁, t)).1 0 = 0 := by
    rw [hvert t htτ, core_eq_elim]
    exact hs₁0
  obtain ⟨-, hssrc, d, hd', hder⟩ := hbox u s t hu hs ht
  have hst : e (Sum.elim (C u) (A u) k (s, t)).1 0 = 0 := (hψ.mem_wall_iff _ hssrc).1 hzW'
  have hsIoo : s ∈ Ioo (s₀ - ε) (s₀ + ε) :=
    ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
  have hss₁ : s = s₁ := (hmono u t hu ht).injOn hsIoo hs₁ (by rw [hst, hs₁t])
  rw [hss₁]
  rw [hss₁] at hssrc hder
  refine ⟨hs₁W, e.source, e.open_source.mem_nhds hssrc, fun z => e z 0,
    hψ.contMDiffOn_chart_zero, ?_, d, hd', hder⟩
  ext z
  exact ⟨fun hz => ⟨hz.2, (hψ.mem_wall_iff z hz.2).1 hz.1⟩,
    fun hz => ⟨(hψ.mem_wall_iff z hz.1).2 hz.2, hz.1⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Near a parameter off the wall.**  If the point of the core of the component `k` at the
parameter `s₀` at the time `u₀` does not lie over the closed set `W`, then for the times near
`u₀`, the parameters near `s₀` and the small `t` the point `(s, t)` of the band does not lie
over `W`. -/
theorem IsTangleGermFamily.eventually_notMem_wall_of_core_notMem (hW : IsClosed W)
    (hG : IsTangleGermFamily I X C A) (k : Fin n ⊕ Fin m) {u₀ s₀ : ℝ}
    (hs₀ : s₀ ∈ coreDom (n := n) (m := m) k) (hW₀ : (core (C u₀) (A u₀) k s₀).1 ∉ W) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), u₀, s₀), z.2.2 ∈ coreDom (n := n) (m := m) k →
      (Sum.elim (C z.2.1) (A z.2.1) k (z.2.2, z.1)).1 ∉ W := by
  have hc := hG.continuousOn_sumElim k (u₀, s₀, 0) ⟨mem_univ _, hs₀, mem_univ _⟩
  have hW₀' : (Sum.elim (C u₀) (A u₀) k (s₀, 0)).1 ∈ Wᶜ := by
    rw [← core_eq_elim]
    exact hW₀
  have hev : ∀ᶠ q : ℝ × ℝ × ℝ in
      𝓝[univ ×ˢ (coreDom (n := n) (m := m) k ×ˢ univ)] (u₀, s₀, 0),
      (Sum.elim (C q.1) (A q.1) k q.2).1 ∈ Wᶜ :=
    (continuous_fst.continuousAt.comp_continuousWithinAt hc).eventually
      (hW.isOpen_compl.mem_nhds hW₀')
  have hswap : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.2.1, z.2.2, z.1) : ℝ × ℝ × ℝ))
      (𝓝 ((0 : ℝ), u₀, s₀)) (𝓝 (u₀, s₀, 0)) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ =>
      ((z.2.1, z.2.2, z.1) : ℝ × ℝ × ℝ)).tendsto _
  filter_upwards [hswap.eventually (eventually_nhdsWithin_iff.1 hev)] with z hz hzdom
  exact hz ⟨mem_univ _, hzdom, mem_univ _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A component of a family of germs of tangles is the same map after a shift of the parameter
of the core by an integer which brings a given parameter to `[0, 1]`. -/
theorem IsTangleGermFamily.exists_int_sub_mem_Icc (hG : IsTangleGermFamily I X C A) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) :
    ∃ z : ℤ, s - z ∈ Icc (0 : ℝ) 1 ∧ ∀ s' t : ℝ,
      Sum.elim (C u) (A u) k (s', t) = Sum.elim (C u) (A u) k (s' - z, t) := by
  rcases k with i | j
  · refine ⟨⌊s⌋, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun s' t => ?_⟩
    have h1 := apply_add_int_of_periodic ((hG.isTangleGerm hu).closed.2.1 i) ⌊s⌋ (s' - ⌊s⌋) t
    rw [sub_add_cancel] at h1
    exact h1
  · refine ⟨0, ?_, fun s' t => ?_⟩
    · rw [Int.cast_zero, sub_zero]
      exact hs
    · rw [Int.cast_zero, sub_zero]

/-- **Thin bands meet the wall on the transversals at the wall parameters.**  Let the cores of
a family of germs of tangles cross the closed wall `W` transversally, and let the family be
exactly vertical at the wall up to the width `τ`, at all times of `[0, 1]`.  Then there is a
width `w₁ > 0` such that at all times a point `(s, t)` of a band with `|t| ≤ w₁` lies over the
wall only if `s` is a wall parameter of the core, and then the curve parallel to the core
through this point crosses the wall transversally. -/
theorem IsTangleGermFamily.exists_pos_forall_core_mem_wall_of_isExactAtWall (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hG : IsTangleGermFamily I X C A)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreTransverse o W (C u) (A u)) {τ : ℝ} (hτ : 0 < τ)
    (hex : ∀ u ∈ Icc (0 : ℝ) 1, IsExactAtWall W (C u) (A u) τ) :
    ∃ w₁ : ℝ, 0 < w₁ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ t : ℝ, |t| ≤ w₁ → (Sum.elim (C u) (A u) k (s, t)).1 ∈ W →
      (core (C u) (A u) k s).1 ∈ W ∧
        IsTransverseAtB I W (fun s' => (Sum.elim (C u) (A u) k (s', t)).1) s := by
  -- near a time and a parameter in `[0, 1]`
  have hloc : ∀ k : Fin n ⊕ Fin m, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), y), z.2.1 ∈ Icc (0 : ℝ) 1 → z.2.2 ∈ Icc (0 : ℝ) 1 →
        (Sum.elim (C z.2.1) (A z.2.1) k (z.2.2, z.1)).1 ∈ W →
        (core (C z.2.1) (A z.2.1) k z.2.2).1 ∈ W ∧
        IsTransverseAtB I W (fun s' => (Sum.elim (C z.2.1) (A z.2.1) k (s', z.1)).1) z.2.2 := by
    rintro k ⟨u₀, s₀⟩ ⟨hu₀, hs₀⟩
    have hdom : s₀ ∈ coreDom (n := n) (m := m) k := Icc_subset_coreDom k hs₀
    by_cases hW₀ : (core (C u₀) (A u₀) k s₀).1 ∈ W
    · filter_upwards [hG.eventually_core_mem_wall_of_isExactAtWall hchart k hu₀ hdom hW₀
        (htr u₀ hu₀) hτ hex] with z hz hzu _ hzW
      exact hz hzu hzW
    · filter_upwards [hG.eventually_notMem_wall_of_core_notMem hW k hdom hW₀] with z hz _ hzs hzW
      exact absurd hzW (hz (Icc_subset_coreDom k hzs))
  -- the times and the parameters in `[0, 1]` form a compact set
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k : Fin n ⊕ Fin m, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      y.1 ∈ Icc (0 : ℝ) 1 → y.2 ∈ Icc (0 : ℝ) 1 →
        (Sum.elim (C y.1) (A y.1) k (y.2, t)).1 ∈ W →
        (core (C y.1) (A y.1) k y.2).1 ∈ W ∧
        IsTransverseAtB I W (fun s' => (Sum.elim (C y.1) (A y.1) k (s', t)).1) y.2 :=
    eventually_all.2 fun k =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (hloc k)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  refine ⟨δ / 2, half_pos hδ, fun u hu k s hs t ht hW' => ?_⟩
  have htb : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  -- the parameter is brought to `[0, 1]` by the period
  obtain ⟨z, hz, hper⟩ := hG.exists_int_sub_mem_Icc hu k hs
  have hW'' : (Sum.elim (C u) (A u) k (s - z, t)).1 ∈ W := by
    rw [← hper s t]
    exact hW'
  obtain ⟨h1, U, hU, φ, hφ, hWU, d, hd, hder⟩ :=
    hball t htb k (u, s - z) ⟨hu, hz⟩ hu hz hW''
  refine ⟨?_, U, ?_, φ, hφ, hWU, d, hd, ?_⟩
  · rw [core_eq_elim, hper s 0, ← core_eq_elim]
    exact h1
  · change U ∈ 𝓝 (Sum.elim (C u) (A u) k (s, t)).1
    rw [hper s t]
    exact hU
  · have h2 := HasDerivAt.comp_sub_const s (z : ℝ) hder
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s' => ?_)
    exact congrArg (fun x : S × ℝ => φ x.1) (hper s' t)

/-! ### The thin bands cross the wall vertically -/

/-- A family of germs of tangles (the cores may move) whose cores are in good position
at all times and which is exactly vertical at the wall up to one width `τ` at all times: for
every small width, at all times, the thin bands are a tangle and cross `W × ℝ` vertically and
transversally with distinct heights.  (Hence the thin bands of its two ends are joined by a wall
isotopy, `Skein.KRel.isWallIsotopic_thinBand`.) -/
theorem IsTangleGermFamily.exists_pos_forall_isVerticalCrossing [T2Space S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I (I.boundary S) C A)
    (hgood : ∀ u ∈ Icc (0 : ℝ) 1, IsCoreGood o W (C u) (A u))
    {τ : ℝ} (hτ : 0 < τ) (hex : ∀ u ∈ Icc (0 : ℝ) 1, IsExactAtWall W (C u) (A u) τ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w : ℝ, 0 < w → w ≤ w₀ → ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam I (I.boundary S) (thinBand w (C u)) (thinBand w (A u)) ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (thinBand w (C u) i p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w (C u) i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (thinBand w (A u) j p).1 ∈ W →
        IsVerticalCrossing I W (thinBand w (A u) j) p) ∧
      ∀ p ∈ bandSystemSet (thinBand w (C u)) (thinBand w (A u)),
        ∀ q ∈ bandSystemSet (thinBand w (C u)) (thinBand w (A u)), p.1 ∈ W → q.1 ∈ W →
        connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
  have hchart := hW.exists_isWallChart hE o
  obtain ⟨ε₁, hε₁, hT⟩ := hG.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w₁, hw₁, hkey⟩ := hG.exists_pos_forall_core_mem_wall_of_isExactAtWall hW.isClosed
    hchart (fun u hu => (hgood u hu).1) hτ hex
  obtain ⟨γ, hγ, hgap⟩ := hG.exists_pos_forall_le_abs_wallHeight_sub hW.isClosed hchart
    isClosed_univ fun u hu _ => hgood u hu
  obtain ⟨w₂, hw₂, hheight⟩ := hG.exists_pos_forall_abs_height_sub_lt (half_pos hγ)
  refine ⟨min (min ε₁ w₁) (min w₂ τ), lt_min (lt_min hε₁ hw₁) (lt_min hw₂ hτ),
    fun w hw hww u hu => ?_⟩
  have hwε : w ≤ ε₁ := hww.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hww₁ : w ≤ w₁ := hww.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hww₂ : w ≤ w₂ := hww.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwτ : w ≤ τ := hww.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg := hG.isTangleGerm hu
  have habs : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
  -- the points of the thin bands over the wall lie on the transversals at the wall parameters
  have hwallpt : ∀ (k : Fin n ⊕ Fin m) (s t : ℝ), s ∈ coreDom (n := n) (m := m) k →
      t ∈ Icc (-1 : ℝ) 1 → (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s, t)).1 ∈ W →
      (core (C u) (A u) k s).1 ∈ W ∧
      IsTransverseAtB I W (fun s' => (Sum.elim (C u) (A u) k (s', w * t)).1) s := by
    intro k s t hs ht hpW
    rw [elim_thinBand_apply] at hpW
    exact hkey u hu k s hs (w * t) ((habs t ht).trans hww₁) hpW
  -- the vertical crossings
  have hvc : ∀ (k : Fin n ⊕ Fin m) (p : ℝ × ℝ), p.1 ∈ coreDom (n := n) (m := m) k →
      p.2 ∈ Icc (-1 : ℝ) 1 → (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k p).1 ∈ W →
      IsVerticalCrossing I W (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k) p := by
    rintro k ⟨s, t⟩ hs ht hpW
    obtain ⟨hcW, htrans⟩ := hwallpt k s t hs ht hpW
    obtain ⟨hvert, hmono⟩ := hex u hu k s hs hcW
    refine ⟨fun t' ht' => ?_, fun t' ht' t'' ht'' hlt => ?_, ?_⟩
    · rw [elim_thinBand_apply, elim_thinBand_apply, hvert _ ((habs t' ht').trans hwτ),
        hvert _ ((habs t ht).trans hwτ)]
    · change (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s, t')).2 <
        (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s, t'')).2
      rw [elim_thinBand_apply, elim_thinBand_apply]
      exact hmono (abs_le.1 ((habs t' ht').trans hwτ)) (abs_le.1 ((habs t'' ht'').trans hwτ))
        (mul_lt_mul_of_pos_left hlt hw)
    · have hfun : (fun s' => (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s', t)).1) =
          fun s' => (Sum.elim (C u) (A u) k (s', w * t)).1 :=
        funext fun s' => by rw [elim_thinBand_apply]
      change IsTransverseAtB I W
        (fun s' => (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s', t)).1) s
      rw [hfun]
      exact htrans
  refine ⟨hT u hu w hw hwε, isWallVertical_of_elim hvc fun p hp q hq hpW hqW hcomp hh => ?_⟩
  obtain ⟨k, s, hs, t, ht, rfl⟩ := mem_bandSystemSet_iff_elim.1 hp
  obtain ⟨k', s', hs', t', ht', rfl⟩ := mem_bandSystemSet_iff_elim.1 hq
  obtain ⟨hcW, -⟩ := hwallpt k s t hs ht hpW
  obtain ⟨hcW', -⟩ := hwallpt k' s' t' hs' ht' hqW
  obtain ⟨hvert, -⟩ := hex u hu k s hs hcW
  obtain ⟨hvert', -⟩ := hex u hu k' s' hs' hcW'
  -- the base points are the base points of the cores
  have hbp : (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s, t)).1 =
      (core (C u) (A u) k s).1 := by
    rw [elim_thinBand_apply, hvert _ ((habs t ht).trans hwτ)]
  have hbq : (Sum.elim (thinBand w (C u)) (thinBand w (A u)) k' (s', t')).1 =
      (core (C u) (A u) k' s').1 := by
    rw [elim_thinBand_apply, hvert' _ ((habs t' ht').trans hwτ)]
  rw [hbp, hbq] at hcomp
  -- the heights are near the heights of the cores
  have h1 := hheight u hu k s hs (w * t) ((habs t ht).trans hww₂)
  have h2 := hheight u hu k' s' hs' (w * t') ((habs t' ht').trans hww₂)
  rw [← elim_thinBand_apply] at h1 h2
  have hsame : SameParam k k' s s' := by
    by_contra hnot
    have h3 := hgap u hu (mem_univ _) k k' s hs s' hs' hcW hcW' hcomp hnot
    rw [hh] at h1
    have h4 : |(core (C u) (A u) k s).2 - (core (C u) (A u) k' s').2| < γ := by
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact absurd h3 (not_le.2 h4)
  obtain ⟨rfl, hss⟩ := hsame
  -- the two points lie on one transversal
  have hone : Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s', t') =
      Sum.elim (thinBand w (C u)) (thinBand w (A u)) k (s, t') := by
    rcases hss with rfl | ⟨hk, z, rfl⟩
    · rfl
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      simp only [Sum.elim_inl, thinBand_apply]
      exact apply_add_int_of_periodic (hg.closed.2.1 i) z s (w * t')
  rw [hone] at hh ⊢
  have hinj := (hvc k (s, t) hs ht hpW).2.1.injOn ht ht' hh
  rw [hinj]

end Skein.KRel
