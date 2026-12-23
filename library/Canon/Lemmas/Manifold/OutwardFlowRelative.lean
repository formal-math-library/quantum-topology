/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.OutwardFlow

/-!
# Flows out of closed sets that agree on the boundary

If at each boundary point of a compact manifold one vector points out of two closed sets, then there
are flows out of both sets that agree on the boundary.

## Main results

* `Manifold.exists_field_pointsOut_eqOn`: a vector field that points out of a closed set and has
  given values on another one.
* `Manifold.exists_flows_of_pointsOut`: the flows.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Vectors that point out of a set near a point form an open set, also with the point. -/
theorem PointsOut.eventually_prod {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : M → E} {B : Set M} {p : M} {v : E} (h : PointsOut φ B p v) :
    ∀ᶠ x in 𝓝 (p, v), PointsOut φ B x.1 x.2 := by
  obtain ⟨ε, hε, h⟩ := h
  have hd : Tendsto (fun q : M => (q, q)) (𝓝 p) (𝓝 (p, p)) :=
    (continuous_id.prodMk continuous_id).tendsto p
  rw [nhds_prod_eq]
  filter_upwards [(hd.eventually h.eventually_nhds).prod_mk (Metric.ball_mem_nhds v (half_pos hε))]
    with x hx
  refine ⟨ε / 2, half_pos hε, hx.1.mono fun q hq τ hτ hw => hq τ ⟨hτ.1, by linarith [hτ.2]⟩ ?_⟩
  have h₁ : φ q.2 - φ q.1 - τ • v = (φ q.2 - φ q.1 - τ • x.2) + τ • (x.2 - v) := by
    rw [smul_sub]
    abel
  rw [h₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
  nlinarith [mem_ball_iff_norm.1 hx.2, hτ.1]

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
  {B : Set M} {V V₀ : ∀ x : M, TangentSpace (𝓡∂ n) x}

omit [T2Space M] [CompactSpace M] in
/-- A vector field that points out of a set at a point does so near it. -/
theorem eventually_pointsOut_of_field
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M))) {x : M}
    (h : PointsOut (extChartAt (𝓡∂ n) x) B x (V x)) :
    ∀ᶠ y in 𝓝 x, PointsOut (extChartAt (𝓡∂ n) y) B y (V y) := by
  have h₀ : tangentCoordChange (𝓡∂ n) x x x (V x) = V x :=
    tangentCoordChange_self (mem_extChartAt_source x)
  have h₁ := (continuousAt_id (x := x)).prodMk
    (continuousAt_tangentCoordChange_of_continuous hV.continuous x)
  filter_upwards [h₁.eventually (p := fun q => PointsOut (extChartAt (𝓡∂ n) x) B q.1 q.2)
    (by simpa only [id, h₀] using h.eventually_prod),
    extChartAt_source_mem_nhds (I := 𝓡∂ n) x] with y hy hys
  have hy' := mem_extChartAt_source (I := 𝓡∂ n) y
  have e : tangentCoordChange (𝓡∂ n) x y y (tangentCoordChange (𝓡∂ n) y x y (V y)) = V y :=
    (tangentCoordChange_comp ⟨⟨hy', hys⟩, hy'⟩).trans (tangentCoordChange_self hy')
  exact e ▸ PointsOut.tangentCoordChange hys hy

/-- **A vector field that points out of a closed set with given values** on another closed set, if
there are such vectors elsewhere. -/
theorem exists_field_pointsOut_eqOn
    (hV₀ : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V₀ x⟩ : TangentBundle (𝓡∂ n) M)))
    (ht : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (V₀ x) 0 = 0) {S : Set M}
    (hS : IsClosed S) (h₀ : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, PointsOut (extChartAt (𝓡∂ n) y) B y (V₀ y))
    (h : ∀ x ∉ S, ∃ v : EuclideanSpace ℝ (Fin n), ((𝓡∂ n).IsBoundaryPoint x → v 0 = 0) ∧
      PointsOut (extChartAt (𝓡∂ n) x) B x v) :
    ∃ V : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (V x) 0 = 0) ∧
        (∀ x, PointsOut (extChartAt (𝓡∂ n) x) B x (V x)) ∧ ∀ x ∈ S, V x = V₀ x := by
  obtain ⟨V', hV', ht', hB'⟩ := exists_field_pointsOut (B := B) fun x => by
    by_cases hx : x ∈ S
    exacts [⟨V₀ x, ht x, (h₀ x hx).self_of_nhds⟩, h x hx]
  let O : Set M := {y | PointsOut (extChartAt (𝓡∂ n) y) B y (V₀ y)}
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡∂ n)
    (isOpen_interior (s := O)).isClosed_compl hS
    (disjoint_left.2 fun x hx hxS => hx (mem_interior_iff_mem_nhds.2 (h₀ x hxS)))
  refine ⟨(fun x => ρ x) • V₀ + (fun x => 1 - ρ x) • V', ?_, fun x hx => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · exact (ρ.contMDiff.smul_section hV₀).add_section
      ((contMDiff_const.sub ρ.contMDiff).smul_section hV')
  · change ρ x * (show EuclideanSpace ℝ (Fin n) from V₀ x) 0 +
      (1 - ρ x) * (show EuclideanSpace ℝ (Fin n) from V' x) 0 = 0
    rw [show (show EuclideanSpace ℝ (Fin n) from V₀ x) 0 = 0 from ht x hx,
      show (show EuclideanSpace ℝ (Fin n) from V' x) 0 = 0 from ht' x hx, mul_zero, mul_zero,
      add_zero]
  · change PointsOut (extChartAt (𝓡∂ n) x) B x (ρ x • (show EuclideanSpace ℝ (Fin n) from V₀ x) +
      (1 - ρ x) • (show EuclideanSpace ℝ (Fin n) from V' x))
    by_cases hx : x ∈ interior O
    · have hx : x ∈ O := interior_subset hx
      rcases (hρ x).1.eq_or_lt with h | h
      · rw [← h, zero_smul, zero_add, sub_zero, one_smul]
        exact hB' x
      rcases (hρ x).2.eq_or_lt with h' | h'
      · rw [h', sub_self, zero_smul, add_zero, one_smul]
        exact hx
      refine (hx.smul h).add ((hB' x).smul (sub_pos.2 h')) (admits_extChartAt fun hb => ?_)
      change ρ x * (show EuclideanSpace ℝ (Fin n) from V₀ x) 0 = 0
      rw [show (show EuclideanSpace ℝ (Fin n) from V₀ x) 0 = 0 from ht x hb, mul_zero]
    · rw [show ρ x = 0 from hρ₀ hx, zero_smul, zero_add, sub_zero, one_smul]
      exact hB' x
  · change ρ x • V₀ x + (1 - ρ x) • V' x = V₀ x
    rw [show ρ x = 1 from hρ₁ hx, sub_self, zero_smul, add_zero, one_smul]

omit [CompactSpace M] in
/-- **Flows agree on an invariant set** where their vector fields do. -/
theorem flow_eq_of_eqOn
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)))
    {F F₀ : Flow ℝ M} (hF : ∀ x, IsMIntegralCurve (fun t => F t x) V)
    (hF₀ : ∀ x, IsMIntegralCurve (fun t => F₀ t x) V₀) {S : Set M} (hS : ∀ x ∈ S, V x = V₀ x)
    {x : M} (hx : ∀ t, F₀ t x ∈ S) (t : ℝ) : F t x = F₀ t x := by
  have h : IsMIntegralCurve (fun t => F₀ t x) V := fun t => by
    rw [hS _ (hx t)]
    exact hF₀ x t
  exact eqOn_Ioo_of_isMIntegralCurveOn (hV.of_le (by simp)) (a := -(|t| + 1)) (b := |t| + 1)
    (t₀ := 0) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ ((hF x).isMIntegralCurveOn _)
      (h.isMIntegralCurveOn _) (by simp) (abs_lt.1 (lt_add_one _))

/-- **Flows out of two closed sets that agree on the boundary**, if at each of its points one vector
points out of both sets. -/
theorem exists_flows_of_pointsOut {B' : Set M} (hB : IsClosed B) (hB' : IsClosed B')
    (hb : ∀ x, (𝓡∂ n).IsBoundaryPoint x → ∃ v : EuclideanSpace ℝ (Fin n), v 0 = 0 ∧
      PointsOut (extChartAt (𝓡∂ n) x) B x v ∧ PointsOut (extChartAt (𝓡∂ n) x) B' x v)
    (h : ∀ x ∈ frontier B, (𝓡∂ n).IsInteriorPoint x → ∃ v, PointsOut (extChartAt (𝓡∂ n) x) B x v)
    (h' : ∀ x ∈ frontier B', (𝓡∂ n).IsInteriorPoint x →
      ∃ v, PointsOut (extChartAt (𝓡∂ n) x) B' x v) :
    ∃ F F' : Flow ℝ M, (∀ t x, F t x ∈ (𝓡∂ n).boundary M ↔ x ∈ (𝓡∂ n).boundary M) ∧
      (∀ t x, F' t x ∈ (𝓡∂ n).boundary M ↔ x ∈ (𝓡∂ n).boundary M) ∧
      (∀ t < 0, ∀ x ∈ B, F t x ∈ interior B) ∧ (∀ t < 0, ∀ x ∈ B', F' t x ∈ interior B') ∧
        ∀ t, ∀ x ∈ (𝓡∂ n).boundary M, F t x = F' t x := by
  have hi : ∀ x : M, ¬ (𝓡∂ n).IsBoundaryPoint x → (𝓡∂ n).IsInteriorPoint x := fun x =>
    ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).2
  obtain ⟨V₀, hV₀, h₀⟩ := exists_field_mem (M := M) (t := fun x => {v |
      (𝓡∂ n).IsBoundaryPoint x → (v 0 = 0 ∧ PointsOut (extChartAt (𝓡∂ n) x) B x v) ∧
        PointsOut (extChartAt (𝓡∂ n) x) B' x v})
    (fun x v hv w hw a b ha hb hab hx => by
      have h₁ := convex_pointsOut (B := B) x ⟨fun _ => (hv hx).1.1, (hv hx).1.2⟩
        ⟨fun _ => (hw hx).1.1, (hw hx).1.2⟩ ha hb hab
      exact ⟨⟨h₁.1 hx, h₁.2⟩, (convex_pointsOut (B := B') x ⟨fun _ => (hv hx).1.1, (hv hx).2⟩
        ⟨fun _ => (hw hx).1.1, (hw hx).2⟩ ha hb hab).2⟩) fun x₀ => by
    by_cases hx : (𝓡∂ n).IsBoundaryPoint x₀
    · obtain ⟨v, hv, h₁, h₂⟩ := hb x₀ hx
      refine ⟨v, ?_⟩
      filter_upwards [eventually_tangentCoordChange_apply_zero fun _ => hv, h₁.eventually,
        h₂.eventually, extChartAt_source_mem_nhds (I := 𝓡∂ n) x₀] with x h₁ h₂ h₃ h₄ hx
      exact ⟨⟨h₁ hx, h₂.tangentCoordChange h₄⟩, h₃.tangentCoordChange h₄⟩
    · refine ⟨0, ?_⟩
      filter_upwards [((𝓡∂ n).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds (hi _ hx)]
        with x hx hb
      exact absurd hb (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx)
  have hS : IsClosed ((𝓡∂ n).boundary M) := (𝓡∂ n).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  obtain ⟨V, hV, hVt, hVB, hV₁⟩ := exists_field_pointsOut_eqOn (B := B) hV₀
    (fun x hx => (h₀ x hx).1.1) hS (fun x hx => eventually_pointsOut_of_field hV₀ (h₀ x hx).1.2)
    fun x _ =>
      exists_pointsOut_of_frontier hB (fun x hx => by
        by_cases hx' : (𝓡∂ n).IsBoundaryPoint x
        · exact ⟨V₀ x, fun _ => (h₀ x hx').1.1, (h₀ x hx').1.2⟩
        · exact (h x hx (hi x hx')).imp fun v hv => ⟨fun h => (hx' h).elim, hv⟩) x
  obtain ⟨V', hV', hVt', hVB', hV₁'⟩ := exists_field_pointsOut_eqOn (B := B') hV₀
    (fun x hx => (h₀ x hx).1.1) hS (fun x hx => eventually_pointsOut_of_field hV₀ (h₀ x hx).2)
    fun x _ =>
      exists_pointsOut_of_frontier hB' (fun x hx => by
        by_cases hx' : (𝓡∂ n).IsBoundaryPoint x
        · exact ⟨V₀ x, fun _ => (h₀ x hx').1.1, (h₀ x hx').2⟩
        · exact (h' x hx (hi x hx')).imp fun v hv => ⟨fun h => (hx' h).elim, hv⟩) x
  obtain ⟨F, hF, h₁, h₂⟩ := exists_flow_of_field hB hV hVt hVB
  obtain ⟨F', hF', h₁', h₂'⟩ := exists_flow_of_field hB' hV' hVt' hVB'
  exact ⟨F, F', h₁, h₁', h₂, h₂', fun t x hx => flow_eq_of_eqOn hV hF hF'
    (fun x hx => (hV₁ x hx).trans (hV₁' x hx).symm) (fun t => (h₁' t x).2 hx) t⟩

end Manifold

end
