/-
Small homotopies with support in a given set, built by pushes in charts.
-/
import Canon.Lemmas.TopologicalFour.Immersion.ChartPush
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Small supported homotopies

A small homotopy of a map `f : A → M` with support in `S` is a smooth family `H : ℝ × A → M`
which is `f` up to time `0`, is stationary from time `1` on, does not move the points outside `S`
and has all graphs in a given set `O`.  Pushing such a homotopy in a chart by a small
displacement gives another one, whose end is the pushed end: this is the inductive step of
general position on manifolds.

## Main definitions and results

* `TopologicalFour.IsSupportedHomotopy IA IM O S f H`: the homotopy.
* `TopologicalFour.IsSupportedHomotopy.eventually_chartPush`: the inductive step.
* `TopologicalFour.exists_bump_chart`: cut-off functions carried by a chart onto an inner product
  space.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A]
  [ChartedSpace HA A]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

variable (IA IM) in
/-- A smooth homotopy `H` of `f` which is stationary before time `0` and after time `1`, moves
only the points of `S`, and whose graphs all lie in `O`. -/
structure IsSupportedHomotopy (O : Set (A × M)) (S : Set A) (f : A → M) (H : ℝ × A → M) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod IA) IM ∞ H
  eq_start : ∀ t ≤ (0 : ℝ), ∀ x, H (t, x) = f x
  eq_end : ∀ t, (1 : ℝ) ≤ t → ∀ x, H (t, x) = H (1, x)
  eq_off : ∀ t, ∀ x ∉ S, H (t, x) = f x
  graph_mem : ∀ t x, (x, H (t, x)) ∈ O

/-- The constant homotopy. -/
theorem isSupportedHomotopy_refl {O : Set (A × M)} {S : Set A} {f : A → M}
    (hf : ContMDiff IA IM ∞ f) (hO : ∀ x, (x, f x) ∈ O) :
    IsSupportedHomotopy IA IM O S f fun p => f p.2 :=
  ⟨hf.comp contMDiff_snd, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ x => hO x⟩

/-- The end of a small homotopy is smooth. -/
theorem IsSupportedHomotopy.contMDiff_end {O : Set (A × M)} {S : Set A} {f : A → M}
    {H : ℝ × A → M} (hH : IsSupportedHomotopy IA IM O S f H) :
    ContMDiff IA IM ∞ fun x => H (1, x) :=
  hH.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- Enlarging the set of graphs and the support. -/
theorem IsSupportedHomotopy.mono {O O' : Set (A × M)} {S S' : Set A} {f : A → M}
    {H : ℝ × A → M} (hH : IsSupportedHomotopy IA IM O S f H) (hO : O ⊆ O') (hS : S ⊆ S') :
    IsSupportedHomotopy IA IM O' S' f H :=
  ⟨hH.contMDiff, hH.eq_start, hH.eq_end, fun t x hx => hH.eq_off t x fun h => hx (hS h),
    fun t x => hO (hH.graph_mem t x)⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- **Pushing a small homotopy.**  A small enough member of a smooth family of displacements,
carried by a compact set on which the homotopy stays in the chart, pushes the homotopy to a small
one whose end is the pushed end. -/
theorem IsSupportedHomotopy.eventually_chartPush [T2Space A] {e : OpenPartialHomeomorph M P}
    (heo : ContMDiffOn IM 𝓘(ℝ, P) ∞ e e.source)
    (hei : ContMDiff 𝓘(ℝ, P) IM ∞ e.symm) {O : Set (A × M)} (hO : IsOpen O) {S : Set A}
    {f : A → M} {H : ℝ × A → M} (hH : IsSupportedHomotopy IA IM O S f H) {C : Set A}
    (hC : IsCompact C) (hCS : C ⊆ S) (hCe : ∀ t, ∀ x ∈ C, H (t, x) ∈ e.source)
    {D : L × A → P} (hD : ContMDiff (𝓘(ℝ, L).prod IA) 𝓘(ℝ, P) ∞ D)
    (hD0 : ∀ x, D (0, x) = 0) (hDC : ∀ l, ∀ x ∉ C, D (l, x) = 0) :
    ∀ᶠ l in 𝓝 (0 : L), ∃ H' : ℝ × A → M, IsSupportedHomotopy IA IM O S f H' ∧
      ∀ x, H' (1, x) = chartPush e (fun x => H (1, x)) (fun x => D (l, x)) x := by
  set G : L × (ℝ × A) → M :=
    chartPush e (fun q => H q.2) fun q => Real.smoothTransition q.2.1 • D (q.1, q.2.2) with hG
  have hGs : ContMDiff (𝓘(ℝ, L).prod (𝓘(ℝ, ℝ).prod IA)) IM ∞ G := by
    refine contMDiff_chartPush heo hei (hH.contMDiff.comp contMDiff_snd)
      (ContMDiff.smul
        ((Real.smoothTransition.contDiff.contMDiff).comp (contMDiff_fst.comp contMDiff_snd))
        (hD.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))))
      (K := univ ×ˢ (univ ×ˢ C)) (isClosed_univ.prod (isClosed_univ.prod hC.isClosed))
      (fun q hq => hCe _ _ hq.2.2) fun q hq => ?_
    rw [hDC _ _ fun h => hq ⟨mem_univ _, mem_univ _, h⟩, smul_zero]
  have hev : ∀ᶠ l in 𝓝 (0 : L), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ C, (p.2, G (l, p)) ∈ O := by
    refine (isCompact_Icc.prod hC).eventually_forall_of_forall_eventually fun p _ => ?_
    have hcont : Continuous fun q : L × (ℝ × A) => (q.2.2, G q) :=
      (continuous_snd.comp continuous_snd).prodMk hGs.continuous
    refine hcont.continuousAt.eventually_mem (hO.mem_nhds ?_)
    rw [hG, chartPush_of_eq_zero]
    · exact hH.graph_mem _ _
    · simp [hD0]
  filter_upwards [hev] with l hl
  have hoff : ∀ t, ∀ x ∉ C, G (l, t, x) = H (t, x) := fun t x hx => by
    rw [hG, chartPush_of_eq_zero]
    simp [hDC l x hx]
  have hsame : ∀ t t' : ℝ, ∀ x, H (t, x) = H (t', x) →
      Real.smoothTransition t = Real.smoothTransition t' → G (l, t, x) = G (l, t', x) := by
    intro t t' x h h'
    by_cases hs : H (t', x) ∈ e.source
    · rw [hG, chartPush_of_mem e (f := fun q : L × (ℝ × A) => H q.2) _ (x := (l, t', x)) hs,
        chartPush_of_mem e (f := fun q : L × (ℝ × A) => H q.2) _ (x := (l, t, x))
          (show H (t, x) ∈ e.source from h ▸ hs)]
      simp [h, h']
    · simp [hG, chartPush, h, hs]
  have hle : ∀ t ≤ (0 : ℝ), ∀ x, G (l, t, x) = G (l, 0, x) := fun t ht x =>
    hsame t 0 x ((hH.eq_start t ht x).trans (hH.eq_start 0 le_rfl x).symm)
      ((Real.smoothTransition.zero_of_nonpos ht).trans Real.smoothTransition.zero.symm)
  have hge : ∀ t, (1 : ℝ) ≤ t → ∀ x, G (l, t, x) = G (l, 1, x) := fun t ht x =>
    hsame t 1 x (hH.eq_end t ht x)
      ((Real.smoothTransition.one_of_one_le ht).trans Real.smoothTransition.one.symm)
  refine ⟨fun p => G (l, p), ⟨hGs.comp (contMDiff_const.prodMk contMDiff_id), fun t ht x => ?_,
    hge, fun t x hx => (hoff t x fun h => hx (hCS h)).trans (hH.eq_off t x hx),
    fun t x => ?_⟩, fun x => ?_⟩
  · rw [hG, chartPush_of_eq_zero _ _ (by simp [Real.smoothTransition.zero_of_nonpos ht])]
    exact hH.eq_start t ht x
  · by_cases hx : x ∈ C
    · rcases le_or_gt t 0 with ht | ht
      · rw [show G (l, t, x) = G (l, 0, x) from hle t ht x]
        exact hl (0, x) ⟨left_mem_Icc.2 zero_le_one, hx⟩
      rcases le_or_gt t 1 with ht' | ht'
      · exact hl (t, x) ⟨⟨ht.le, ht'⟩, hx⟩
      · rw [show G (l, t, x) = G (l, 1, x) from hge t ht'.le x]
        exact hl (1, x) ⟨right_mem_Icc.2 zero_le_one, hx⟩
    · rw [hoff t x hx]
      exact hH.graph_mem t x
  · simp [hG, chartPush]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A chart onto an inner product space carries a cut-off function which is `1` on a
neighbourhood of the closed unit ball and vanishes outside the closed ball of radius `2`. -/
theorem exists_bump_chart [T2Space A] {c : OpenPartialHomeomorph A V} (hc : c.target = univ)
    (hco : ContMDiffOn IA 𝓘(ℝ, V) ∞ c c.source) :
    ∃ ρ : A → ℝ, ContMDiff IA 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x ∈ c.source, c x ∈ ball (0 : V) (3 / 2) → ρ x = 1) ∧
      ∀ x ∉ c.symm '' closedBall (0 : V) 2, ρ x = 0 := by
  classical
  let b : ContDiffBump (0 : V) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  have hcC : IsClosed (c.symm '' closedBall (0 : V) 2) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (c.continuousOn_symm.mono (hc ▸ subset_univ _))).isClosed
  have hz : ∀ x ∈ c.source, x ∉ c.symm '' closedBall (0 : V) 2 → b (c x) = 0 := by
    intro x hx hxC
    refine b.zero_of_le_dist (le_of_lt (lt_of_not_ge fun h => hxC ⟨c x, ?_, c.left_inv hx⟩))
    exact mem_closedBall.2 h
  refine ⟨fun x => if x ∈ c.source then b (c x) else 0, fun x => ?_, fun x hx h => ?_,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ c.source
    · refine (b.contDiff.contMDiff.contMDiffAt.comp x
        (hco.contMDiffAt (c.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      simp [hy]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hxC : x ∉ c.symm '' closedBall (0 : V) 2 := by
        rintro ⟨v, -, rfl⟩
        exact hx (c.map_target (hc ▸ mem_univ v))
      filter_upwards [hcC.isOpen_compl.mem_nhds hxC] with y hy
      by_cases hys : y ∈ c.source
      · simp [hys, hz y hys hy]
      · simp [hys]
  · simp only [hx, if_true]
    exact b.one_of_mem_closedBall (ball_subset_closedBall h)
  · by_cases hxs : x ∈ c.source
    · simp [hxs, hz x hxs hx]
    · simp [hxs]

end TopologicalFour
