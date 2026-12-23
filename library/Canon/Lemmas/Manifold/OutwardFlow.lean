/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.PointsOut
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Flows out of closed sets

If at each point of a closed set in a compact manifold with boundary some vector, tangent to the
boundary at boundary points, points out of the set, then there is a flow that carries the set into
its interior at negative times.

## Main results

* `Manifold.exists_field_mem`: vector fields in convex sets.
* `Manifold.exists_field_pointsOut`: the vector field.
* `Manifold.exists_flow_of_field`: its flow.
* `Manifold.exists_flow_of_pointsOut`: a flow out of the set.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {B : Set M} {x₀ x : M}
  {v : EuclideanSpace ℝ (Fin n)}

/-- Charts of a manifold with boundary admit small steps along the boundary. -/
theorem admits_extChartAt (hv : (𝓡∂ n).IsBoundaryPoint x → v 0 = 0) :
    Admits (extChartAt (𝓡∂ n) x) x v := by
  intro U hU
  have hφ := continuousAt_extChartAt (I := 𝓡∂ n) x
  have hT : (extChartAt (𝓡∂ n) x).target ∩ (extChartAt (𝓡∂ n) x).symm ⁻¹' U ∈
      𝓝[range (𝓡∂ n)] extChartAt (𝓡∂ n) x x := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds ?_))
    rwa [extChartAt_to_inv]
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhdsWithin_iff.1 hT
  obtain ⟨δ', hδ', hr⟩ : ∃ δ' > (0 : ℝ), ∀ y ∈ range (𝓡∂ n), ∀ τ : ℝ,
      y + τ • v ∈ Metric.ball (extChartAt (𝓡∂ n) x x) δ' → y + τ • v ∈ range (𝓡∂ n) := by
    by_cases hx : (𝓡∂ n).IsBoundaryPoint x
    · refine ⟨1, one_pos, fun y hy τ _ => ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace] at hy ⊢
      simpa [hv hx] using hy
    · have h : range (𝓡∂ n) ∈ 𝓝 (extChartAt (𝓡∂ n) x x) := by
        rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
        exact lt_of_le_of_ne (zero_le_extChartAt_apply_zero x x) fun h => hx
          ((isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x)).2 h.symm)
      obtain ⟨δ', hδ', h⟩ := Metric.mem_nhds_iff.1 h
      exact ⟨δ', hδ', fun y _ τ hy => h hy⟩
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have hv0 : 0 < ‖v‖ + 1 := by positivity
  refine ⟨min δ δ' / 2 / (‖v‖ + 1), by positivity, ?_⟩
  filter_upwards [hφ.eventually (Metric.ball_mem_nhds _ (half_pos hm)),
    extChartAt_source_mem_nhds (I := 𝓡∂ n) x] with q hq hqs τ hτ
  have hd : extChartAt (𝓡∂ n) x q + τ • v ∈ Metric.ball (extChartAt (𝓡∂ n) x x) (min δ δ') := by
    have h₁ : ‖τ • v‖ < min δ δ' / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
      have := (lt_div_iff₀ hv0).1 hτ.2
      nlinarith [hτ.1]
    rw [dist_eq_norm] at hq
    rw [mem_ball_iff_norm]
    have := norm_add_le (extChartAt (𝓡∂ n) x q - extChartAt (𝓡∂ n) x x) (τ • v)
    rw [add_sub_right_comm]
    linarith
  have hmem := hδT ⟨Metric.ball_subset_ball (min_le_left _ _) hd,
    hr _ (extChartAt_target_subset_range x ((extChartAt (𝓡∂ n) x).map_source hqs)) τ
      (Metric.ball_subset_ball (min_le_right _ _) hd)⟩
  exact ⟨_, hmem.2, (extChartAt (𝓡∂ n) x).right_inv hmem.1⟩

/-- The change of charts carries vectors that point out of a set to such vectors. -/
theorem PointsOut.tangentCoordChange (hx : x ∈ (extChartAt (𝓡∂ n) x₀).source)
    (h : PointsOut (extChartAt (𝓡∂ n) x₀) B x v) :
    PointsOut (extChartAt (𝓡∂ n) x) B x (tangentCoordChange (𝓡∂ n) x₀ x x v) := by
  have hx' := mem_extChartAt_source (I := 𝓡∂ n) x
  have h' : extChartAt (𝓡∂ n) x₀ x ∈
      ((extChartAt (𝓡∂ n) x₀).symm ≫ extChartAt (𝓡∂ n) x).source := by
    rw [PartialEquiv.trans_source'', PartialEquiv.symm_symm, PartialEquiv.symm_target]
    exact mem_image_of_mem _ ⟨hx, hx'⟩
  have hF : ContDiffWithinAt ℝ 1 (extChartAt (𝓡∂ n) x ∘ (extChartAt (𝓡∂ n) x₀).symm)
      (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x₀ x) :=
    (contDiffWithinAt_ext_coord_change (n := ∞) x x₀ h').of_le (by simp)
  have hi : Function.Injective (fderivWithin ℝ (extChartAt (𝓡∂ n) x ∘ (extChartAt (𝓡∂ n) x₀).symm)
      (range (𝓡∂ n)) (extChartAt (𝓡∂ n) x₀ x)) := by
    refine Function.LeftInverse.injective (g := _root_.tangentCoordChange (𝓡∂ n) x x₀ x)
      fun w => ?_
    exact (tangentCoordChange_comp ⟨⟨hx, hx'⟩, hx⟩).trans (tangentCoordChange_self hx)
  refine h.map rfl (𝓡∂ n).convex_range ((𝓡∂ n).uniqueDiffOn _ (extChartAt_target_subset_range x₀
    ((extChartAt (𝓡∂ n) x₀).map_source hx))) hF hi (continuousAt_extChartAt' hx) ?_
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx] with q hq
  exact ⟨extChartAt_target_subset_range x₀ ((extChartAt (𝓡∂ n) x₀).map_source hq),
    congrArg _ ((extChartAt (𝓡∂ n) x₀).left_inv hq).symm⟩

/-- At a boundary point a vector that is tangent to the boundary in any chart is so in the preferred
chart. -/
theorem tangentCoordChange_self_apply_zero (hx : x ∈ (extChartAt (𝓡∂ n) x₀).source)
    (hv : v 0 = 0) (hxb : (𝓡∂ n).IsBoundaryPoint x) :
    (tangentCoordChange (𝓡∂ n) x₀ x x v) 0 = 0 := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).ker
  let e := tangentCoordChangeEquiv (I := 𝓡∂ n) (extChartAt_source (𝓡∂ n) x₀ ▸ hx)
  let A : H →ₗ[ℝ] H := (tangentCoordChange (𝓡∂ n) x x₀ x :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).restrict
      fun w hw => tangentCoordChange_apply_zero hx hxb hw
  have hA : Function.Injective A := fun w w' h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hA ⟨v, hv⟩
  have : tangentCoordChange (𝓡∂ n) x₀ x x v = w :=
    e.symm_apply_eq.2 (congrArg Subtype.val hw).symm
  rw [this]
  exact w.2

/-- **A vector field in convex sets** of tangent vectors exists if near every point they contain a
vector that is constant in a chart. -/
theorem exists_field_mem [T2Space M] [CompactSpace M] {t : M → Set (EuclideanSpace ℝ (Fin n))}
    (ht : ∀ x, Convex ℝ (t x))
    (h : ∀ x₀, ∃ v, ∀ᶠ x in 𝓝 x₀, tangentCoordChange (𝓡∂ n) x₀ x x v ∈ t x) :
    ∃ V : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)) ∧
        ∀ x, V x ∈ t x := by
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓡∂ n) (n := (⊤ : ℕ∞))
    (F_fiber := EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n) : M → Type _) t ht (fun x₀ => by
      obtain ⟨v, hv⟩ := h x₀
      let w : ∀ x : M, TangentSpace (𝓡∂ n) x :=
        FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (show TangentSpace (𝓡∂ n) x₀ from v)
      have hw : ∀ x ∈ (extChartAt (𝓡∂ n) x₀).source,
          w x = tangentCoordChange (𝓡∂ n) x₀ x x v := by
        intro x hx
        rw [extChartAt_source] at hx
        have h₁ := TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡∂ n) hx
        have h₂ := congrArg (fun f => f v) h₁
        refine Eq.trans ?_ h₂
        have h₃ : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n)) x₀
            (⟨x₀, v⟩ : TangentBundle (𝓡∂ n) M)).2 = v :=
          tangentCoordChange_self (mem_extChartAt_source x₀)
        simp only [w, FiberBundle.extend, h₃]
        exact (Bundle.Trivialization.symmL_apply (R := ℝ) _ hx v).symm
      obtain ⟨W, hWmem, hW⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡∂ n)
        (EuclideanSpace ℝ (Fin n)) (show TangentSpace (𝓡∂ n) x₀ from v)
      refine ⟨W ∩ ((extChartAt (𝓡∂ n) x₀).source ∩ {x | tangentCoordChange (𝓡∂ n) x₀ x x v ∈ t x}),
        inter_mem hWmem (inter_mem (extChartAt_source_mem_nhds x₀) hv), w,
        hW.mono fun x hx => hx.1, fun x hx => ?_⟩
      rw [hw x hx.2.1]
      exact hx.2.2)
  exact ⟨fun x => V x, V.contMDiff, hV⟩

/-- A vector that is constant in a chart and tangent to the boundary at a point is so near it. -/
theorem eventually_tangentCoordChange_apply_zero (hv : (𝓡∂ n).IsBoundaryPoint x₀ → v 0 = 0) :
    ∀ᶠ x in 𝓝 x₀, (𝓡∂ n).IsBoundaryPoint x → tangentCoordChange (𝓡∂ n) x₀ x x v 0 = 0 := by
  by_cases hx : (𝓡∂ n).IsBoundaryPoint x₀
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ n) x₀] with x h hb
    exact tangentCoordChange_self_apply_zero h (hv hx) hb
  · have hx := (𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x₀ |>.2 hx
    filter_upwards [((𝓡∂ n).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds hx] with x hx hb
    exact absurd hb (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx)

/-- Vectors that point out of a set and are tangent to the boundary form a convex set. -/
theorem convex_pointsOut (x : M) : Convex ℝ {v : EuclideanSpace ℝ (Fin n) |
    ((𝓡∂ n).IsBoundaryPoint x → v 0 = 0) ∧ PointsOut (extChartAt (𝓡∂ n) x) B x v} := by
  intro v hv w hw a b ha hb hab
  refine ⟨fun hx => by simp [hv.1 hx, hw.1 hx], ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by simpa using hab
    simpa using hw.2
  rcases hb.eq_or_lt with rfl | hb
  · obtain rfl : a = 1 := by simpa using hab
    simpa using hv.2
  exact (hv.2.smul ha).add (hw.2.smul hb) (admits_extChartAt fun hx => by simp [hv.1 hx])

/-- **A vector field that points out of a closed set**, tangent to the boundary, exists if there are
such vectors at all points. -/
theorem exists_field_pointsOut [T2Space M] [CompactSpace M]
    (h : ∀ x, ∃ v : EuclideanSpace ℝ (Fin n), ((𝓡∂ n).IsBoundaryPoint x → v 0 = 0) ∧
      PointsOut (extChartAt (𝓡∂ n) x) B x v) :
    ∃ V : ∀ x : M, TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)) ∧
      (∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (V x) 0 = 0) ∧
        ∀ x, PointsOut (extChartAt (𝓡∂ n) x) B x (V x) := by
  obtain ⟨V, hV, h⟩ := exists_field_mem (fun x => convex_pointsOut (B := B) x) fun x₀ => by
    obtain ⟨v, hv, hout⟩ := h x₀
    refine ⟨v, ?_⟩
    filter_upwards [eventually_tangentCoordChange_apply_zero hv, hout.eventually,
      extChartAt_source_mem_nhds (I := 𝓡∂ n) x₀] with x h₁ h₂ h₃
    exact ⟨h₁, h₂.tangentCoordChange h₃⟩
  exact ⟨V, hV, fun x => (h x).1, fun x => (h x).2⟩

/-- The field in a chart is the velocity of the integral curves there. -/
theorem hasDerivAt_extChartAt_comp {V : ∀ x : M, TangentSpace (𝓡∂ n) x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ V) {t : ℝ} (ht : γ t ∈ (extChartAt (𝓡∂ n) x).source) :
    HasDerivAt (fun u => extChartAt (𝓡∂ n) x (γ u))
      (tangentCoordChange (𝓡∂ n) (γ t) x (γ t) (V (γ t))) t := by
  have hγt := mem_extChartAt_source (I := 𝓡∂ n) (γ t)
  have h₁ : HasDerivAt (extChartAt (𝓡∂ n) (γ t) ∘ γ) (V (γ t)) t := by
    have := (hγ.isMIntegralCurveOn univ).hasDerivWithinAt (t₀ := t) (mem_univ t) hγt
    exact (tangentCoordChange_self hγt : tangentCoordChange (𝓡∂ n) (γ t) (γ t) (γ t) (V (γ t)) =
      V (γ t)) ▸ this.hasDerivAt univ_mem
  have h₂ := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ n) ⟨hγt, ht⟩
  refine (HasFDerivWithinAt.comp_hasDerivAt t h₂ h₁ ?_).congr_of_eventuallyEq ?_
  · exact Eventually.of_forall fun u => mem_range_self _
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡∂ n) (γ t))] with u hu
  exact congrArg _ ((extChartAt (𝓡∂ n) (γ t)).left_inv hu).symm

/-- **The flow of a vector field that points out of a closed set** carries the set into its interior
at negative times. -/
theorem exists_flow_of_field [T2Space M] [CompactSpace M] (hB : IsClosed B)
    {V : ∀ x : M, TangentSpace (𝓡∂ n) x}
    (hV : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ n) M)))
    (hVt : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (V x) 0 = 0)
    (hVB : ∀ x, PointsOut (extChartAt (𝓡∂ n) x) B x (V x)) :
    ∃ F : Flow ℝ M, (∀ x, IsMIntegralCurve (fun t => F t x) V) ∧
      (∀ t x, F t x ∈ (𝓡∂ n).boundary M ↔ x ∈ (𝓡∂ n).boundary M) ∧
        ∀ t < 0, ∀ x ∈ B, F t x ∈ interior B := by
  obtain ⟨Θ, hΘ, h0, hint, hadd⟩ := exists_continuous_flow_of_tangent (hV.of_le (by simp)) hVt
  let F : Flow ℝ M := ⟨Θ, hΘ, hadd, h0⟩
  -- short times
  obtain ⟨ε, hε, hεB⟩ : ∃ ε > (0 : ℝ), ∀ q ∈ B, ∀ s ∈ Ioo (-ε) 0, Θ s q ∈ interior B := by
    refine Exists.imp (fun ε h => ⟨h.1, fun q hq => h.2 q hq hq⟩)
      (hB.isCompact.induction_on (p := fun S => ∃ ε > (0 : ℝ), ∀ q ∈ S, q ∈ B →
        ∀ s ∈ Ioo (-ε) 0, Θ s q ∈ interior B) ?_ ?_ ?_ ?_)
    · exact ⟨1, one_pos, fun q hq => absurd hq (notMem_empty q)⟩
    · rintro S T hST ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun q hq => h q (hST hq)⟩
    · rintro S T ⟨ε, hε, h⟩ ⟨δ, hδ, h'⟩
      refine ⟨min ε δ, lt_min hε hδ, ?_⟩
      rintro q (hq | hq) hqB s hs
      · exact h q hq hqB s ⟨by linarith [hs.1, min_le_left ε δ], hs.2⟩
      · exact h' q hq hqB s ⟨by linarith [hs.1, min_le_right ε δ], hs.2⟩
    · intro x hx
      have h₀ : tangentCoordChange (𝓡∂ n) x x x (V x) = V x :=
        tangentCoordChange_self (mem_extChartAt_source x)
      obtain ⟨U, hU, ε, hε, h⟩ := PointsOut.exists_crossing (φ := extChartAt (𝓡∂ n) x) (B := B)
        (w := fun y => tangentCoordChange (𝓡∂ n) y x y (V y)) (h₀.symm ▸ hVB x)
        (continuousAt_tangentCoordChange_of_continuous hV.continuous x) hΘ h0
        (extChartAt_source_mem_nhds x) fun q t => hasDerivAt_extChartAt_comp (hint q)
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ε, hε, fun q hq hqB s hs => ?_⟩
      exact h q hq s 0 hs.1 hs.2 hε (by rwa [h0])
  refine ⟨F, hint, fun t x => ?_, fun t ht x hx => ?_⟩
  · have := TopManifold.preimage_boundary (n := n) (F.toHomeomorph t)
    rw [TopManifold.boundary_eq_modelBoundary] at this
    exact Set.ext_iff.1 this x
  · obtain ⟨N, hN⟩ := exists_nat_gt (-t / ε)
    have hN0 : (0 : ℝ) < N := (div_pos (neg_pos.2 ht) hε).trans hN
    have hs : t / N ∈ Ioo (-ε) 0 := by
      refine ⟨(lt_div_iff₀ hN0).2 ?_, div_neg_of_neg_of_pos ht hN0⟩
      linarith [(div_lt_iff₀ hε).1 hN]
    have key : ∀ k : ℕ, Θ ((k + 1) * (t / N)) x ∈ interior B := by
      intro k
      induction k with
      | zero => simpa using hεB x hx _ hs
      | succ k ih =>
        have := hεB _ (interior_subset ih) _ hs
        rw [← hadd] at this
        convert this using 2
        push_cast
        ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact_mod_cast hN0.ne' : N ≠ 0)
    have := key k
    rwa [Nat.cast_succ, mul_div_cancel₀ _ (by exact_mod_cast hN0.ne')] at this

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- Vectors that point out of a closed set are needed on its frontier only. -/
theorem exists_pointsOut_of_frontier (hB : IsClosed B)
    (h : ∀ x ∈ frontier B, ∃ v : EuclideanSpace ℝ (Fin n), ((𝓡∂ n).IsBoundaryPoint x → v 0 = 0) ∧
      PointsOut (extChartAt (𝓡∂ n) x) B x v) (x : M) :
    ∃ v : EuclideanSpace ℝ (Fin n), ((𝓡∂ n).IsBoundaryPoint x → v 0 = 0) ∧
      PointsOut (extChartAt (𝓡∂ n) x) B x v := by
  by_cases hx : x ∈ B
  · by_cases hxi : x ∈ interior B
    · exact ⟨0, fun _ => rfl, pointsOut_of_mem_interior hxi 0⟩
    · exact h x ⟨subset_closure hx, hxi⟩
  · exact ⟨0, fun _ => rfl, pointsOut_of_notMem hB hx 0⟩

/-- **A flow out of a closed set** in a compact manifold with boundary: it carries the set into its
interior at negative times. -/
theorem exists_flow_of_pointsOut [T2Space M] [CompactSpace M] (hB : IsClosed B)
    (h : ∀ x ∈ frontier B, ∃ v : EuclideanSpace ℝ (Fin n), ((𝓡∂ n).IsBoundaryPoint x → v 0 = 0) ∧
      PointsOut (extChartAt (𝓡∂ n) x) B x v) :
    ∃ F : Flow ℝ M, (∀ t x, F t x ∈ (𝓡∂ n).boundary M ↔ x ∈ (𝓡∂ n).boundary M) ∧
      ∀ t < 0, ∀ x ∈ B, F t x ∈ interior B := by
  obtain ⟨V, hV, hVt, hVB⟩ := exists_field_pointsOut (exists_pointsOut_of_frontier hB h)
  exact (exists_flow_of_field hB hV hVt hVB).imp fun F h => h.2

end Manifold
