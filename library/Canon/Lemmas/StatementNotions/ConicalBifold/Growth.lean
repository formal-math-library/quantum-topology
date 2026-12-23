/-
Charts in normal coordinates grow like squares.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.GaugeAnalysis.BifoldCone
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Lifts
import Canon.Lemmas.InstantonFloer.Webs.SphereModel

/-!
# The growth of charts in normal coordinates

Normal coordinates enter a bifold chart by their squares across the singular set.  So, seen from a
singular point, distances in the 3-sphere are at most a multiple of the distances in the chart and
at least a multiple of their squares.  Changes of charts are local diffeomorphisms, so this holds in
every chart at the point.

## Main result

* `StatementNotions.ConicalBifold.isBigO_chart`: the two bounds.
-/

open scoped Manifold ContDiff Topology
open Set Filter Asymptotics Metric Function InstantonWeb InstantonWeb.SphereModel

namespace StatementNotions.ConicalBifold

/-- A map with injective derivative changes the distances from a point by bounded factors. -/
theorem isTheta_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (hinj : Injective (fderiv ℝ f x)) : (fun y => f y - f x) =Θ[𝓝 x] fun y => y - x :=
  (hf.hasFDerivAt.isThetaTVS_sub
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hinj)).isInducing).isTheta

/-- A square across some axes lies between multiples of the length and of its square. -/
theorem isBigO_square {n : ℕ} {J : Finset (Fin n)} {q : Coord n → Coord n}
    (hq : IsSquareAcross J q) :
    (fun v => ‖v‖ ^ 2) =O[𝓝 0] q ∧ q =O[𝓝 0] fun v => v := by
  have h1 (v : Coord n) : ‖stretch J 0 v‖ ≤ ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
    simp only [stretch]
    split_ifs <;> simp [sq_nonneg]
  have h2 (v : Coord n) : ‖stretch J 0 v‖ ≤ ‖q v‖ := hq.1 v ▸ h1 (q v)
  have h3 (v : Coord n) : ‖v - stretch J 0 v‖ ^ 2 ≤ ‖q v‖ + ‖stretch J 0 v‖ :=
    hq.2.2.1 v ▸ norm_sub_le _ _
  have h4 (v : Coord n) : ‖v‖ ≤ ‖v - stretch J 0 v‖ + ‖stretch J 0 v‖ := by
    simpa using norm_add_le (v - stretch J 0 v) (stretch J 0 v)
  have h5 (v : Coord n) : ‖q v‖ ≤ ‖v - stretch J 0 v‖ ^ 2 + ‖stretch J 0 v‖ := by
    simpa [hq.2.2.1 v] using norm_add_le (q v - stretch J 0 v) (stretch J 0 v)
  have h6 (v : Coord n) : ‖v - stretch J 0 v‖ ≤ 2 * ‖v‖ := by
    linarith [norm_sub_le v (stretch J 0 v), h1 v]
  have hb : ∀ᶠ v : Coord n in 𝓝 0, ‖v‖ < 1 := by
    filter_upwards [ball_mem_nhds (0 : Coord n) one_pos] with v hv
    exact mem_ball_zero_iff.1 hv
  refine ⟨.of_bound 6 (hb.mono fun v hv => ?_), .of_bound 5 (hb.mono fun v hv => ?_)⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [h1 v, h2 v, h3 v, h4 v, norm_nonneg v, norm_nonneg (stretch J 0 v),
      norm_nonneg (v - stretch J 0 v), sq_nonneg (‖v - stretch J 0 v‖ - ‖stretch J 0 v‖)]
  · nlinarith [h1 v, h5 v, h6 v, norm_nonneg v, norm_nonneg (v - stretch J 0 v)]

attribute [local instance] fact_four

variable {S : Set Sphere3} {A : BifoldAtlas 3 (𝓡 3) Sphere3 S} {p : Sphere3}

/-- **Growth by squares.**  At a point in normal coordinates the distance in the 3-sphere is, in
each chart, at most a multiple of the distance and at least a multiple of its square. -/
theorem isBigO_chart (hp : A.IsConicalAt p) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (h : A.chart i x = p) :
    (fun y => ‖y - x‖ ^ 2) =O[𝓝 x] (fun y => dist (A.chart i y) p) ∧
      (fun y => dist (A.chart i y) p) =O[𝓝 x] fun y => y - x := by
  obtain ⟨j, φ, ψ, q, h0, rfl, hφ, hψ, hq, he⟩ := hp
  obtain ⟨hq1, hq2⟩ := isBigO_square hq
  have hq0 : Tendsto q (𝓝 0) (𝓝 0) := hq2.trans_tendsto tendsto_id
  have hψ1 : (fun w => (ψ w : Four) - ψ 0) =Θ[𝓝 0] fun w => w - 0 := by
    have h1 := (contMDiff_coe_sphere (m := ∞) (n := 3) (E := Four)
      (ψ 0)).mdifferentiableAt (by simp)
    have h2 := hψ.mdifferentiableAt (by simp)
    refine isTheta_sub (mdifferentiableAt_iff_differentiableAt.1 (h1.comp 0 h2)) ?_
    have h3 : fderiv ℝ (fun w => (ψ w : Four)) 0 = _ :=
      mfderiv_eq_fderiv.symm.trans (mfderiv_comp 0 h1 h2)
    rw [h3, ← hψ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (injective_mvfderiv_subtypeVal_sphere (n := 3) _).comp
      (hψ.mfderivToContinuousLinearEquiv (by simp)).injective
  have hφ1 : (fun v => φ v - φ 0) =Θ[𝓝 0] fun v => v - 0 := by
    refine isTheta_sub (mdifferentiableAt_iff_differentiableAt.1
      (hφ.mdifferentiableAt (by simp))) ?_
    rw [← mfderiv_eq_fderiv, ← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hφ.mfderivToContinuousLinearEquiv (by simp)).injective
  have hφ2 : map φ (𝓝 0) = 𝓝 (φ 0) := by
    obtain ⟨Φ, hΦ, hΦe⟩ := hφ
    rw [hΦe hΦ]
    exact (map_congr (hΦe.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ))).trans
      (Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ)
  simp only [sub_zero] at hψ1 hφ1
  have hd : (fun v => dist (A.chart j (φ v)) (A.chart j (φ 0))) =ᶠ[𝓝 0]
      fun v => ‖(ψ (q v) : Four) - ψ 0‖ := by
    have hq00 : q 0 = 0 := by simpa using hq2.eq_zero_imp.self_of_nhds rfl
    filter_upwards [he] with v hv
    rw [hv, he.self_of_nhds, hq00, Subtype.dist_eq, dist_eq_norm]
  have hmain : (fun y => ‖y - φ 0‖ ^ 2) =O[𝓝 (φ 0)]
      (fun y => dist (A.chart j y) (A.chart j (φ 0))) ∧
      (fun y => dist (A.chart j y) (A.chart j (φ 0))) =O[𝓝 (φ 0)] fun y => y - φ 0 := by
    rw [← hφ2, isBigO_map, isBigO_map]
    exact ⟨((hφ1.1.norm_norm.pow 2).trans
      (hq1.trans (hψ1.2.comp_tendsto hq0))).norm_right.trans_eventuallyEq hd.symm,
      hd.trans_isBigO ((hψ1.1.comp_tendsto hq0).trans (hq2.trans hφ1.2)).norm_left⟩
  obtain ⟨U, θ, hU, hxU, hUi, hθx, hm, hθ, hc⟩ := A.exists_lift i j x hx (φ 0) h0 h
  have hθ1 : (fun r => θ r - φ 0) =Θ[𝓝 x] fun r => r - x := by
    have hdet := GaugeAnalysis.WebAtlas.det_lift_ne_zero (A := A) (i := i) (j := j)
      ⟨hU, hUi, hm, hθ, hc⟩ hxU
    rw [← hθx]
    refine isTheta_sub ((hθ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h1 := GaugeAnalysis.BifoldCone.jacobian_mulVec θ x v
    rw [hv] at h1
    exact PiLp.ext fun k => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h1) k
  have hθ2 : Tendsto θ (𝓝 x) (𝓝 (φ 0)) :=
    hθx ▸ (hθ.contDiffAt (hU.mem_nhds hxU)).continuousAt.tendsto
  have hcd : (fun r => dist (A.chart j (θ r)) (A.chart j (φ 0))) =ᶠ[𝓝 x]
      fun r => dist (A.chart i r) (A.chart j (φ 0)) :=
    eventually_of_mem (hU.mem_nhds hxU) fun r hr => congrArg (dist · _) (hc r hr)
  exact ⟨((hθ1.2.norm_norm.pow 2).trans (hmain.1.comp_tendsto hθ2)).trans_eventuallyEq hcd,
    hcd.symm.trans_isBigO ((hmain.2.comp_tendsto hθ2).trans hθ1.1)⟩

end StatementNotions.ConicalBifold
