/-
A homeomorphism that fixes the boundary does not reverse orientation.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.LocalSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Homeomorphisms that fix the boundary pointwise

Near a boundary point such a homeomorphism, read in a chart, extends by the identity to an
injective map of a ball, whose local degree is one because it is so below the boundary hyperplane.
So it does not carry an orientation to the opposite one.

## Main results

* `Manifold.Orientation.HasLocalSign.comp_isOrientationPreservingAt`: the change of variable.
* `Manifold.Orientation.not_homeomorphPreserves_neg_of_fix_boundary`: the statement.
-/

open scoped Manifold Topology ContDiff
open Module Filter Set Metric

noncomputable section

namespace Manifold.Orientation

/-- A change of the variable of local degree one keeps the local sign. -/
theorem HasLocalSign.comp_isOrientationPreservingAt {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Orientation I M}
    {f : EuclideanSpace ℝ (Fin n) → M} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {s : ℤ} (h : o.HasLocalSign f (g y) s)
    (hg : IsOrientationPreservingAt g y) : o.HasLocalSign (f ∘ g) y s :=
  let ⟨A, hA, hop⟩ := h
  ⟨A, hA, IsOrientationPreservingAt.comp (g := g) hop hg⟩

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- **A homeomorphism that fixes the boundary does not reverse orientation.** -/
theorem not_homeomorphPreserves_neg_of_fix_boundary (hn : 2 ≤ n) (o : Orientation (𝓡∂ n) M)
    (h : M ≃ₜ M) (hfix : ∀ x, (𝓡∂ n).IsBoundaryPoint x → h x = x)
    (hne : ((𝓡∂ n).boundary M).Nonempty) : ¬ o.HomeomorphPreserves (-o) h := by
  intro hh
  obtain ⟨y₀, hy₀⟩ := hne
  set c := extChartAt (𝓡∂ n) y₀ with hc
  have hsrc : IsOpen c.source := isOpen_extChartAt_source y₀
  set a := c y₀ with ha
  have hy₀' : y₀ ∈ c.source := mem_extChartAt_source y₀
  -- boundary points in the chart are those on the hyperplane
  have hint : ∀ x ∈ c.source, (0 < c x 0 ↔ (𝓡∂ n).IsInteriorPoint x) := by
    intro x hx
    rw [(𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := (∞ : WithTop ℕ∞)) (by simp)
      (chart_mem_atlas _ y₀) (by rwa [← extChartAt_source (I := 𝓡∂ n)])]
    constructor
    · intro hpos
      refine OpenPartialHomeomorph.mem_interior_extend_target _
        ((chartAt _ y₀).map_source (by rwa [← extChartAt_source (I := 𝓡∂ n)])) ?_
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
    · intro hx'
      have := OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ hx'
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this
  have hnn : ∀ x ∈ c.source, 0 ≤ c x 0 := fun x hx => by
    have := extChartAt_target_subset_range (I := 𝓡∂ n) y₀ (c.map_source hx)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have ha0 : a 0 = 0 := le_antisymm (not_lt.1 fun hpos =>
    ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint y₀).1 hy₀ ((hint y₀ hy₀').1 hpos))
    (hnn y₀ hy₀')
  -- a ball in whose upper half the homeomorphism is read in the chart
  have hW : c.symm ⁻¹' (c.source ∩ h ⁻¹' c.source) ∩ c.target ∈ 𝓝[range (𝓡∂ n)] a := by
    refine inter_mem ?_ (extChartAt_target_mem_nhdsWithin y₀)
    have hsrc' : h ⁻¹' c.source ∈ 𝓝 y₀ := h.continuous.continuousAt.preimage_mem_nhds
      (hsrc.mem_nhds (by rwa [hfix y₀ hy₀]))
    have := extChartAt_preimage_mem_nhdsWithin (I := 𝓡∂ n) (s := univ) (x := y₀)
      (t := c.source ∩ h ⁻¹' c.source)
      (mem_nhdsWithin_of_mem_nhds (inter_mem (hsrc.mem_nhds hy₀') hsrc'))
    simpa only [preimage_univ, univ_inter] using this
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhdsWithin_iff.1 hW
  rw [range_modelWithCornersEuclideanHalfSpace] at hrW
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun v =>
    if 0 ≤ v 0 then c (h (c.symm v)) else v with hg
  have hup : ∀ v ∈ ball a r, 0 ≤ v 0 →
      v ∈ c.target ∧ c.symm v ∈ c.source ∧ h (c.symm v) ∈ c.source := fun v hv h0 =>
    let ⟨⟨h1, h2⟩, h3⟩ := hrW ⟨hv, h0⟩
    ⟨h3, h1, h2⟩
  have hplane : ∀ v ∈ ball a r, v 0 = 0 → c (h (c.symm v)) = v := fun v hv h0 => by
    obtain ⟨hvt, hvs, -⟩ := hup v hv h0.ge
    rw [hfix _ ?_, c.right_inv hvt]
    rw [(𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint, ← hint _ hvs, c.right_inv hvt]
    exact not_lt.2 h0.le
  have hgc : ContinuousOn g (ball a r) := by
    have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin n) => v 0 := by fun_prop
    refine ContinuousOn.if (fun v hv => ?_) ?_ (continuousOn_id.mono inter_subset_left)
    · obtain ⟨hv, hvf⟩ := hv
      exact hplane v hv ((frontier_le_subset_eq continuous_const hcoord hvf).symm)
    · rw [(isClosed_le continuous_const hcoord).closure_eq]
      refine (continuousOn_extChartAt y₀).comp (h.continuous.comp_continuousOn
        ((continuousOn_extChartAt_symm y₀).mono fun v hv => (hup v hv.1 hv.2).1)) fun v hv =>
        (hup v hv.1 hv.2).2.2
  have hpos : ∀ v ∈ ball a r, 0 < v 0 → 0 < g v 0 := fun v hv h0 => by
    obtain ⟨hvt, hvs, hvh⟩ := hup v hv h0.le
    simp only [hg, if_pos h0.le]
    rw [hint _ hvh]
    by_contra hb
    have hb' : (𝓡∂ n).IsBoundaryPoint (h (c.symm v)) :=
      ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint _).2 hb
    rw [h.injective (hfix _ hb')] at hb
    exact hb ((hint _ hvs).1 (by rwa [c.right_inv hvt]))
  have hneg : ∀ v : EuclideanSpace ℝ (Fin n), v 0 < 0 → g v = v := fun v h0 =>
    if_neg (not_le.2 h0)
  have hgi : InjOn g (ball a r) := by
    intro v hv w hw e
    have key : ∀ v ∈ ball a r, 0 ≤ v 0 → 0 ≤ g v 0 := fun v hv h0 => by
      simp only [hg, if_pos h0]
      exact hnn _ (hup v hv h0).2.2
    rcases le_or_gt 0 (v 0) with hv0 | hv0 <;> rcases le_or_gt 0 (w 0) with hw0 | hw0
    · simp only [hg, if_pos hv0, if_pos hw0] at e
      have := h.injective (c.injOn (hup v hv hv0).2.2 (hup w hw hw0).2.2 e)
      exact c.symm.injOn (hup v hv hv0).1 (hup w hw hw0).1 this
    · exact absurd (e ▸ key v hv hv0) (by rw [hneg w hw0]; exact not_le.2 hw0)
    · exact absurd (e.symm ▸ key w hw hw0) (by rw [hneg v hv0]; exact not_le.2 hv0)
    · rwa [hneg v hv0, hneg w hw0] at e
  -- a point above and a point below
  have hga : g a = a := by
    simp only [hg, if_pos ha0.ge]
    exact hplane a (mem_ball_self hr) ha0
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1
    (hgc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))) r hr
  set ε := min δ r / 2 with hε
  have hε0 : 0 < ε := half_pos (lt_min hδ hr)
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 with he₀
  have hmem : ∀ t : ℝ, |t| ≤ ε → a + t • e₀ ∈ ball a r ∧ dist (a + t • e₀) a < δ := fun t ht => by
    have : dist (a + t • e₀) a = |t| := by
      simp [dist_eq_norm, he₀, norm_smul]
    rw [mem_ball, this]
    have := min_le_left δ r
    have := min_le_right δ r
    constructor <;> linarith
  have hcoord : ∀ t : ℝ, (a + t • e₀) 0 = t := fun t => by simp [he₀, ha0]
  obtain ⟨hp, hpδ⟩ := hmem ε (abs_of_pos hε0).le
  obtain ⟨hq, -⟩ := hmem (-ε) (by rw [abs_neg, abs_of_pos hε0])
  set p := a + ε • e₀
  have hp0 : 0 < p 0 := by rw [hcoord]; exact hε0
  have hgq : IsOrientationPreservingAt g (a + (-ε) • e₀) :=
    (isOrientationPreservingAt_id _).congr (by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin n) => v 0)
        continuous_const).mem_nhds (show (a + (-ε) • e₀) 0 < 0 by rw [hcoord]; linarith)] with v hv
      exact (hneg v hv).symm)
  have hgp : IsOrientationPreservingAt g p :=
    LocalDegree.isOrientationPreservingAt_of_isPreconnected
    (by simpa using hn) isOpen_ball hgc hgi (convex_ball a r).isPreconnected Subset.rfl hq hp hgq
  -- the two signs of the chart followed by the homeomorphism
  set U := ball a r ∩ {v | 0 < v 0} with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hUt : U ⊆ c.target := fun v hv => (hup v hv.1 (show (0 : ℝ) < v 0 from hv.2).le).1
  have hfc : ContinuousOn c.symm U := (continuousOn_extChartAt_symm y₀).mono hUt
  have hfi : InjOn c.symm U := c.symm.injOn.mono hUt
  have hgU : g p ∈ U := ⟨by rw [mem_ball, ← hga]; exact hδg hpδ, hpos p hp hp0⟩
  obtain ⟨s, hs⟩ := exists_hasLocalSign hn o hUo hfc hfi (y := p) ⟨hp, hp0⟩
  have hUpre : IsPreconnected U :=
    ((convex_ball a r).inter (convex_halfSpace_gt
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)).isPreconnected
  have hs' := (hs.of_isPreconnected hn hUo hfc hfi hUpre Subset.rfl ⟨hp, hp0⟩ hgU
    ).comp_isOrientationPreservingAt hgp
  have hpi : (𝓡∂ n).IsInteriorPoint (c.symm p) := by
    obtain ⟨hpt, hps, -⟩ := hup p hp hp0.le
    exact (hint _ hps).1 (by rwa [c.right_inv hpt])
  have hcont : ContinuousAt c.symm p := hfc.continuousAt (hUo.mem_nhds ⟨hp, hp0⟩)
  have he : h ∘ c.symm =ᶠ[𝓝 p] c.symm ∘ g := by
    filter_upwards [hUo.mem_nhds ⟨hp, hp0⟩] with v hv
    have hv0 : 0 ≤ v 0 := (show (0 : ℝ) < v 0 from hv.2).le
    obtain ⟨-, -, hvh⟩ := hup v hv.1 hv0
    simp only [Function.comp_apply, hg, if_pos hv0, c.left_inv hvh]
  have hs'' := ((hs.comp_homeomorphPreserves hcont hpi hh).congr he)
  have hU' : IsOpen (ball a r ∩ {v | 0 < v 0} ∩ g ⁻¹' U) :=
    (hgc.mono inter_subset_left).isOpen_inter_preimage hUo hUo
  have heq := hs''.unique hU'
    (hfc.comp (hgc.mono fun v hv => hv.1.1) fun v hv => hv.2)
    (fun v hv w hw e => hgi hv.1.1 hw.1.1 (hfi hv.2 hw.2 e)) ⟨⟨hp, hp0⟩, hgU⟩ hs'.neg
  rcases hs'.eq_one_or_neg_one with rfl | rfl <;> norm_num at heq

end Manifold.Orientation
