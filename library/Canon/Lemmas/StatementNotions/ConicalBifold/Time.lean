/-
Time is differentiable in normal coordinates.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical

/-!
# Time in normal coordinates

A square across some axes is differentiable where these axes vanish, so a bifold over the line
times a manifold that is in normal coordinates at a point has a chart there in which time is
differentiable.

## Main results

* `StatementNotions.ConicalBifold.exists_differentiableAt_time`.
-/

noncomputable section

namespace StatementNotions.ConicalBifold

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

variable {n : ℕ}

/-- A square across some axes is differentiable at zero. -/
theorem differentiableAt_of_isSquareAcross {J : Finset (Fin n)} {q : Coord n → Coord n}
    (h : IsSquareAcross J q) : q 0 = 0 ∧ DifferentiableAt ℝ q 0 := by
  let P : Coord n →ₗ[ℝ] Coord n :=
    { toFun := stretch J 0
      map_add' := fun v w => by
        ext k
        by_cases hk : k ∈ J <;> simp [stretch, hk]
      map_smul' := fun r v => by
        ext k
        by_cases hk : k ∈ J <;> simp [stretch, hk] }
  let L : Coord n →L[ℝ] Coord n := P.toContinuousLinearMap
  have hL : ∀ v, ‖q v - L v‖ = ‖v - L v‖ ^ 2 := h.2.2.1
  have h0 : q 0 = 0 := by
    simpa using hL 0
  refine ⟨h0, ?_⟩
  have hO : (fun v => q v - L v) =O[𝓝 0] fun v => ‖v - 0‖ ^ 2 :=
    Asymptotics.IsBigO.of_bound ((1 + ‖L‖) ^ 2) (Eventually.of_forall fun v => by
      rw [hL, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      linarith [L.le_opNorm v])
  have hd := (hO.hasFDerivAt one_lt_two).add L.hasFDerivAt
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun v =>
    (sub_add_cancel (q v) (L v)).symm)).differentiableAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set (ℝ × M)}

/-- **Time in normal coordinates.**  A bifold in normal coordinates at a point has a chart there in
which time is differentiable. -/
theorem exists_differentiableAt_time {A : BifoldAtlas n (𝓘(ℝ, ℝ).prod I) (ℝ × M) S} {p : ℝ × M}
    (h : A.IsConicalAt p) : ∃ i, ∃ x ∈ A.domain i, A.chart i x = p ∧
      DifferentiableAt ℝ (fun y => (A.chart i y).1) x := by
  obtain ⟨i, φ, ψ, q, hd, hp, hφ, hψ, hq, hc⟩ := h
  refine ⟨i, φ 0, hd, hp, ?_⟩
  obtain ⟨hq0, hqd⟩ := differentiableAt_of_isSquareAcross hq
  have hψt : DifferentiableAt ℝ (fun v => (ψ v).1) (q 0) := by
    rw [hq0]
    exact (contMDiffAt_fst.comp 0 hψ.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have h0 : hφ.localInverse (φ 0) = 0 := hφ.localInverse_left_inv hφ.localInverse_mem_target
  have hi : ContDiffAt ℝ ∞ hφ.localInverse (φ 0) :=
    hφ.localInverse_isLocalDiffeomorphAt.contMDiffAt.contDiffAt
  have ht : DifferentiableAt ℝ (fun y => (ψ (q (hφ.localInverse y))).1) (φ 0) :=
    (h0.symm ▸ hψt.comp 0 hqd : DifferentiableAt ℝ (fun v => (ψ (q v)).1)
      (hφ.localInverse (φ 0))).comp (φ 0) (hi.differentiableAt (by simp))
  have hl : Tendsto hφ.localInverse (𝓝 (φ 0)) (𝓝 0) := by
    have := hi.continuousAt.tendsto
    rwa [h0] at this
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [hφ.localInverse_eventuallyEq_right, hl.eventually hc] with y hy hy'
  rw [← hy', show φ (hφ.localInverse y) = y from hy]

end StatementNotions.ConicalBifold

end
