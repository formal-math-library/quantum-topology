/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TangencyPoint
import Canon.Lemmas.Skein.Wall.WallChart
import Canon.Lemmas.Skein.Wall.WallFinite

/-!
# Finitely many wall points at the time of a tangency

At the time of a tangency point of a family of germs of tangles with a wall
(`Skein.KRel.IsWallTangencyPoint`) the cores are not transverse to the wall, but they still have
finitely many wall points.  The parameters in `[0, 1]` of the wall points of one core form a
compact set, and each of them is isolated: in a wall chart around it, the first coordinate of
the shadow of the core has a zero there, with nonzero derivative unless the point is the point
of tangency, where the second derivative does not vanish.

## Main results

* `Skein.KRel.eventually_ne_of_deriv_deriv_ne_zero`: a function of one real variable takes its
  value at a point where its second derivative does not vanish only once near that point.
* `Skein.KRel.IsTangleGerm.finite_wallParams_of_eventually_notMem_wall`: cores whose wall points
  are isolated have finitely many wall points.
* `Skein.KRel.IsWallTangencyPoint.eventually_notMem_wall`: at the time of a tangency point the
  wall points of the cores are isolated.
* `Skein.KRel.IsWallTangencyPoint.finite_wallParams`: at the time of a tangency point the cores
  have finitely many wall points.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

/-- Let `F` be a function of one real variable, continuous at `s₀`, whose derivative has a
nonzero derivative at `s₀`.  Then `F` does not take the value `F s₀` at the other points near
`s₀`: the derivative of `F` does not vanish at the other points near `s₀`, so that a second
point with the same value is excluded by Rolle's theorem. -/
theorem eventually_ne_of_deriv_deriv_ne_zero {F : ℝ → ℝ} {s₀ : ℝ} (hF : ContinuousAt F s₀)
    (h2 : deriv (deriv F) s₀ ≠ 0) : ∀ᶠ s in 𝓝[≠] s₀, F s ≠ F s₀ := by
  have hd : ∀ᶠ s in 𝓝[≠] s₀, deriv F s ≠ 0 :=
    (differentiableAt_of_deriv_ne_zero h2).hasDerivAt.eventually_ne h2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hd)
  -- an interval of the ball with `s₀` as an end has different values of `F` at its two ends
  have key : ∀ a b : ℝ, a < b → a ∈ Metric.ball s₀ δ → b ∈ Metric.ball s₀ δ →
      (a = s₀ ∨ b = s₀) → F a ≠ F b := by
    intro a b hab ha hb hends heq
    have hsub : Icc a b ⊆ Metric.ball s₀ δ := (convex_ball s₀ δ).ordConnected.out ha hb
    have hcont : ContinuousOn F (Icc a b) := fun s hs => by
      by_cases hs₀ : s = s₀
      · exact hs₀ ▸ hF.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero
          (hball s (hsub hs) hs₀)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_eq_zero hab hcont heq
    refine hball ξ (hsub (Ioo_subset_Icc_self hξ)) ?_ hξ0
    rcases hends with rfl | rfl
    · exact hξ.1.ne'
    · exact hξ.2.ne
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs hne
  have hs₀ : s₀ ∈ Metric.ball s₀ δ := Metric.mem_ball_self hδ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key s s₀ hlt hs hs₀ (Or.inr rfl)
  · exact (key s₀ s hgt hs₀ hs (Or.inl rfl)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {W X : Set S} {n m : ℕ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Isolated wall points are finitely many.**  The cores of a germ of a tangle whose wall
points with parameters in `[0, 1]` are isolated have finitely many wall points, for a closed
wall. -/
theorem IsTangleGerm.finite_wallParams_of_eventually_notMem_wall
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hW : IsClosed W)
    (hg : IsTangleGerm I X c a)
    (h : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, (core c a k s).1 ∈ W →
      ∀ᶠ s' in 𝓝[≠] s, (core c a k s').1 ∉ W) : (wallParams W c a).Finite := by
  have hfin : ∀ k : Fin n ⊕ Fin m,
      (Icc (0 : ℝ) 1 ∩ (fun s => (core c a k s).1) ⁻¹' W).Finite := by
    intro k
    refine (hg.isCompact_setOf_core_mem_wall hW k).finite
      (isDiscrete_iff_nhdsNE.2 fun s hs => ?_)
    rw [inf_principal_eq_bot]
    filter_upwards [h k s hs.1 hs.2] with s' hs' hmem
    exact hs' hmem.2
  refine (finite_iUnion fun k => (hfin k).image fun s => (k, s)).subset ?_
  rintro ⟨k, s⟩ hx
  exact mem_iUnion.2 ⟨k, s, ⟨hx.1, hx.2.2⟩, rfl⟩

variable {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- Near a wall point of a core of a germ of a tangle, the other points of the core are off the
wall as soon as the first coordinate, in a wall chart, of the shadow of the core does not
vanish at the other parameters near that of the point. -/
theorem IsWallChart.eventually_notMem_wall_of_eventually_ne (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core c a k s).1 ∈ e.source)
    (hne : ∀ᶠ s' in 𝓝[≠] s, e (core c a k s').1 0 ≠ 0) :
    ∀ᶠ s' in 𝓝[≠] s, (core c a k s').1 ∉ W := by
  have hmem : ∀ᶠ s' in 𝓝[≠] s, (core c a k s').1 ∈ e.source :=
    ((continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc)).eventually
      (e.open_source.mem_nhds hsrc)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, hmem] with s' hs' hsrc' hW'
  exact hs' ((hψ.mem_wall_iff _ hsrc').1 hW')

/-- The first coordinate, in a wall chart, of the shadow of a core of a germ of a tangle is
continuous at the parameters whose point lies over the domain of the chart. -/
theorem IsWallChart.continuousAt_chart_core (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core c a k s).1 ∈ e.source) :
    ContinuousAt (fun s' => e (core c a k s').1 0) s := by
  have h1 : ContinuousAt (fun s' => (core c a k s').1) s :=
    continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc)
  have h2 : ContinuousAt (fun s' => e (core c a k s').1) s :=
    ContinuousAt.comp (g := e) (e.continuousAt hsrc) h1
  exact (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.continuousAt.comp h2

variable {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} {u₀ : ℝ}
  {k : Fin n ⊕ Fin m} {s₀ : ℝ}

/-- Near the parameter of a tangency point, the other points of the core are off the wall: the
first coordinate of the shadow of the core has a zero with nonvanishing second derivative
there. -/
theorem IsWallTangencyPoint.eventually_notMem_wall_self (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X C A) (h : IsWallTangencyPoint o W e C A u₀ k s₀) :
    ∀ᶠ s in 𝓝[≠] s₀, (core (C u₀) (A u₀) k s).1 ∉ W := by
  have hg : IsTangleGerm I X (C u₀) (A u₀) := hG.isTangleGerm (Ioo_subset_Icc_self h.mem)
  have hs₀ : s₀ ∈ coreDom (n := n) (m := m) k := interior_subset h.mem_dom
  refine hψ.eventually_notMem_wall_of_eventually_ne hg hs₀ h.mem_source ?_
  have hne := eventually_ne_of_deriv_deriv_ne_zero
    (hψ.continuousAt_chart_core hg hs₀ h.mem_source) h.deriv2
  simpa only [h.wall] using hne

/-- **Wall points at the time of a tangency are isolated.**  At the time of a tangency point,
near a wall point of a core the other points of the core are off the wall: the core crosses the
wall transversally there, or the point is the point of tangency. -/
theorem IsWallTangencyPoint.eventually_notMem_wall (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (h : IsWallTangencyPoint o W e C A u₀ k s₀) {k' : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k') (hsW : (core (C u₀) (A u₀) k' s).1 ∈ W) :
    ∀ᶠ s' in 𝓝[≠] s, (core (C u₀) (A u₀) k' s').1 ∉ W := by
  have hg : IsTangleGerm I X (C u₀) (A u₀) := hG.isTangleGerm (Ioo_subset_Icc_self h.mem)
  obtain ⟨e', ψ', hψ', hsrc⟩ := hW.exists_isWallChart hE o _ hsW
  have h0 : e' (core (C u₀) (A u₀) k' s).1 0 = 0 := (hψ'.mem_wall_iff _ hsrc).1 hsW
  by_cases hd : deriv (fun s' => e' (core (C u₀) (A u₀) k' s').1 0) s = 0
  · -- the point is the point of tangency, up to a period of a closed core
    obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h.unique e' ψ' hψ' k' s hs hsrc h0 hd
    · exact h.eventually_notMem_wall_self hψ hG
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      have hper : Function.Periodic (fun s : ℝ => C u₀ i (s, 0)) 1 :=
        fun s => hg.closed.2.1 i s 0
      have htend : Tendsto (fun s' : ℝ => s' - z) (𝓝[≠] (s₀ + z)) (𝓝[≠] s₀) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : ContinuousAt (fun s' : ℝ => s' - z) (s₀ + z) := by fun_prop
          have h3 : s₀ + z - z = s₀ := by ring
          exact (h3 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s' hs' heq
          exact hs' (by rw [mem_singleton_iff]; linarith [show s' - z = s₀ from heq])
      filter_upwards [htend.eventually (h.eventually_notMem_wall_self hψ hG)] with s' hs'
      have h4 : C u₀ i (s', 0) = C u₀ i (s' - z, 0) := by
        have := hper.sub_int_mul_eq (x := s') z
        simpa using this.symm
      rw [core_inl, h4]
      exact hs'
  · exact hψ'.eventually_notMem_wall_of_eventually_ne hg hs hsrc
      ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne hd)

/-- **Finitely many wall points at the time of a tangency.**  At the time of a tangency point
of a family of germs of tangles with a wall curve, the cores have finitely many wall points. -/
theorem IsWallTangencyPoint.finite_wallParams (hE : Module.finrank ℝ E = 2)
    (hW : IsWallCurve I W) (hψ : IsWallChart o W e ψ) (hG : IsTangleGermFamily I X C A)
    (h : IsWallTangencyPoint o W e C A u₀ k s₀) : (wallParams W (C u₀) (A u₀)).Finite :=
  (hG.isTangleGerm (Ioo_subset_Icc_self h.mem)).finite_wallParams_of_eventually_notMem_wall
    hW.isClosed fun _ _ hs hsW =>
      h.eventually_notMem_wall hE hW hψ hG (Icc_subset_coreDom _ hs) hsW

end Skein.KRel
