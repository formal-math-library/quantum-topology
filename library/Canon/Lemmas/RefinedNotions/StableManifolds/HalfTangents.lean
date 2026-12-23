/-
Solutions of the linearised equation on a half-line are tangent to the unstable manifolds.
-/
import Canon.Lemmas.MonopoleFloer.Push.GaugedLines
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryGauges
import Canon.Lemmas.RefinedNotions.StableManifolds.GaugeFamily
import Canon.Lemmas.RefinedNotions.StableManifolds.HalfCoulomb
import Canon.Lemmas.RefinedNotions.StableManifolds.LineCurve
import Canon.Lemmas.RefinedNotions.StableManifolds.LineTangents
import Canon.Lemmas.RefinedNotions.StableManifolds.Obstructions

/-!
# Tangent vectors of unstable manifolds

Let the linearised equation along a trajectory be onto.  Then the value at time zero of a solution
on `(-∞, 0]` that decays modulo gauge is tangent to the unstable manifold.  For trajectories in the
boundary of the blow-up the solutions with a part normal to the boundary are velocities of families
that leave the boundary, and the others are velocities of families inside it.

## Main result

* `RefinedNotions.mem_halfTangentSpace_atBot`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace RefinedNotions

section Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}

omit [T2Space Y] [ConnectedSpace Y] in
include hu0 in
/-- The spinor of a variation inside the boundary of the blow-up is orthogonal to that of the path,
in Coulomb gauge. -/
private theorem inner_phase_eq_zero
    (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w) {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) {t : ℝ} {W : Tangent Y}
    (hW : IsTangent e.toFun (γ t) W) (hW0 : W.2.1 = 0) {f : FrameFields e.isFrame SpinorPair}
    (hf : ⇑f = extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t) W)) :
    ⟪J (hT.embed 0 (v t)), J (hT.embed 0 f)⟫ = 0 := by
  obtain ⟨w₁, h1, h1'⟩ := hJ (v t)
  obtain ⟨w₂, h2, h2'⟩ := hJ f
  rw [h1', h2', hT.embed_zero, hT.embed_zero, Completion.inner_coe, FrameFields.inner_def]
  refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans
    ((integral_const_mul ((1 + (γ t).radius) ^ 2) _).trans ((congrArg _ hW.2).trans (mul_zero _)))
  have hd := SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)
  simp only [h1, h2, inner_extendedSection, orbitDirection_one, hv.coe_eq, hf,
    LinearEquiv.symm_apply_apply, inner_spinorSMul hd Complex.norm_I]
  simp only [turnedVariation, turnField, pushTangent, BlownUp.toPair, BlownUp.gauge, gaugeField,
    hW0, zero_smul, zero_add, Pi.smul_apply, SeibergWitten.spinorSMul_smul, real_inner_smul_left,
    real_inner_smul_right, inner_spinorSMul hd (Complex.norm_exp_ofReal_mul_I _)]
  simp
  ring

variable {ι : Type*} {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {N : ℕ → (Fin 0 → ℝ) → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

include hu hu0

/-- Solutions on a half-line, in one of the two flows in Coulomb gauge. -/
private theorem mem_halfTangentSpace_of_isCoulombFlow
    (h : IsCoulombFlow hT b lam J s (fun _ => q) N) (hq : IsTame e.isFrame u q)
    {a a' : CriticalClass e.isFrame u q} (hnd : ∀ c, a.IsRepresentedBy e.isFrame u q c ∨
      a'.IsRepresentedBy e.isFrame u q c → IsNondegenerate e.isFrame u q c)
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u q a a' γ) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin e.isFrame u q T γ) {V : ℝ → Tangent Y} (hVT : V ∈ T)
    (hV : IsHalfSolution e.isFrame u q γ (Iic 0) atBot V)
    (hV0 : s = 1 ∧ (∀ t, 0 < (γ t).radius) ∨ s = 1 ∧ (∀ t, (γ t).radius = 0) ∧ 0 < (V 0).2.1 ∨
      s = 0) : V 0 ∈ halfTangentSpace e.isFrame u q (Iic 0) atBot a (γ 0) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨θ, hθ⟩ := hγ.exists_isCoulombGauge hu hu0
  obtain ⟨v, -, -, -, -, hv, -⟩ := hθ.exists_isCoulombPath hu hu0 hq hγ (hT := hT)
  obtain ⟨⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩, c, -, x, x', hc, -, hxc, -, hy, hx, hx'⟩ :=
    h.exists_isFlowLine_of_isCoulombGauge hu hu0 (fun _ => hq) (ε := 0) hnd hγ
      (hs.imp And.left fun h => ⟨h.1, h.2.1⟩) hθ hv
  have hon := h.exists_isLinearSolution_of_isRegularWithin hu hu0 hq hγ hs hr hv hy hx hx'
  obtain ⟨V', hV'T, hV', ⟨R, hR⟩, hVV'⟩ :=
    exists_isDecaying_eqOn hγ (hs.imp And.right (And.right ∘ And.right)) hVT hV
  have hL := hV'.1.linearisedFlow hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1
  obtain ⟨f, w, κ, hf, hw, hκ, hwκ⟩ := exists_isCoulombVariation_of_isDecaying hu hu0 h
    (fun _ => hq) hγ hs hv hθ₀ hθ₁ hl₀ hl₁ hy hx hx' hon hV'T hV' ⟨R, hR⟩
  have hf0 {t : ℝ} (ht : linearisedFlow e.isFrame u q γ V' t = 0) : f t = 0 :=
    FrameFields.ext' <| by
      rw [hf, ht]
      exact extendedSection_turnedVariation_zero _ _
  obtain ⟨Z, hZ0, hZs, hZd, hZl, hZr, hZe⟩ := exists_lineCurve hu hu0 h (fun _ => hq) hy
    (hv.spinor_ne_zero hn hu0 hγ.2.1) hx hx' hon (f := f) (hj.contDiff_embed (by
      rw [funext hf]
      exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const,
        isSmoothFamily_turnedVariation hu hu0 hγ.1 hL.1 hv.contMDiff⟩)) (fun t ht => hf0 (hR t ht))
    (by
      rcases hs with ⟨h1, -⟩ | ⟨h1, h2, rfl⟩
      · exact .inl h1
      · exact .inr ⟨h1, fun t => (congrArg _ (hv.pairPoint_eq hn hu0 hγ.2.1 t)).trans (h2 t),
          fun t => inner_phase_eq_zero hu0 h.exists_phase hv (hL.2 t)
            (linearisedFlow_mem (.inr ⟨h2, rfl⟩) hV'T t) (hf t)⟩) hw
  have hVκ := hV'.add hn hγ (hγ.isDecaying_gaugeDirection hn hκ)
  have h1 := mem_halfTangentSpace_of_lineCurve hu hu0 h.exists_phase hq hc hxc hγ.2.1 hv
    w.continuous hwκ hVκ.1.2 hVκ.2.1 (by
      have h2 : (V' 0 + gaugeDirection (e := e.toFun) e.isFrame u (γ 0) κ).2.1 = (V 0).2.1 := by
        rw [(hVV' 0 le_rfl).1]
        exact add_zero _
      rwa [h2]) hZ0 hZs hZd
    (fun r => ⟨(hZl r).1, fun t y ht => (hZl r).2 t y (hf0 (hVV' t ht).2)⟩) hZr (by
      obtain ⟨μ, hμ, h⟩ := hZe
      refine ⟨μ, hμ, fun r => ?_⟩
      obtain ⟨α, _, h⟩ := h r
      exact ⟨α, fun n => (h n).imp fun C hC t => (hC t).1⟩)
  have h2 := (halfTangentSpace e.isFrame u q (Iic 0) atBot a (γ 0)).sub_mem h1
    (gaugeDirection_mem_halfTangentSpace hu hu0 hq (a := a) ⟨⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩,
      hγ.2.2.2.1⟩ hκ)
  rwa [add_sub_cancel_right, (hVV' 0 le_rfl).1] at h2

end Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Solutions on a half-line are tangent to the unstable manifold**: let the linearised equation
along a trajectory be onto, in the blow-up or in its boundary.  Then the value at time zero of a
solution on `(-∞, 0]` that decays modulo gauge is tangent to the unstable manifold. -/
theorem mem_halfTangentSpace_atBot
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {a b : CriticalClass he u q} (hab : ∀ c, a.IsRepresentedBy he u q c ∨
      b.IsRepresentedBy he u q c → IsNondegenerate he u q c) {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin he u q T γ) {v : ℝ → Tangent Y} (hvT : v ∈ T)
    (hv : IsHalfSolution he u q γ (Iic 0) atBot v) :
    v 0 ∈ halfTangentSpace he u q (Iic 0) atBot a (γ 0) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  obtain ⟨Q, hQ⟩ := exists_tameFamily_zero (e := e) hu hu0 (Fin 0 → ℝ)
  have hqQ : (fun ε => q + Q.map ε) = fun _ => q := by
    funext ε
    rw [hQ, LinearMap.zero_apply, add_zero]
  have hflow (s : ℝ) := exists_isCoulombFlow (hn := hn)
    (hT := solvableOperator_freeOperator (e := e) hu hu0 hn) hu hu0 hq Q s
  rw [hqQ] at hflow
  rcases (hγ.2.1 0).2.1.eq_or_lt with h0 | h0
  · have hr0 (t : ℝ) : (γ t).radius = 0 := ((hγ.2.1 t).2.1.eq_or_lt.resolve_right fun h1 =>
      (hγ.radius_pos hu hu0 hq h1 0).ne h0).symm
    by_cases h1 : (v 0).2.1 = 0
    · obtain ⟨ι, b, lam, J, N, h⟩ := hflow 0
      have hr : IsRegularWithin e.isFrame u q boundaryVariations γ := by
        rcases hT with rfl | ⟨-, rfl⟩
        · exact hr.boundary_of_univ hu hu0 hq (fun t => (hγ.2.1 t).1) hr0
        · exact hr
      have hv := hv.boundary hu hu0 hq hγ.2.1 hr0
      have h2 : v 0 = ((v 0).1, 0, (v 0).2.2) := Prod.ext rfl (Prod.ext h1 rfl)
      rw [h2]
      exact mem_halfTangentSpace_of_isCoulombFlow hu hu0 h hq hab hγ (.inr ⟨rfl, hr0, rfl⟩) hr
        (V := fun t => ((v t).1, 0, (v t).2.2)) (fun _ => rfl) hv (.inr (.inr rfl))
    · obtain rfl : T = univ := hT.resolve_right fun h => h1 ((h.2 ▸ hvT :) 0)
      obtain ⟨ι, b, lam, J, N, h⟩ := hflow 1
      obtain ⟨hv, hv0, c, -, hc, ⟨f, hf, rfl⟩, hl⟩ := hv
      obtain ⟨c', hc', hl'⟩ := hγ.2.2.2.1
      obtain rfl := hc.unique hl'
      have hs := isSmoothField_gaugeDirection e.isFrame hn hc'.1.1.1 hf
      refine (Submodule.smul_mem_iff _ h1).1 (mem_halfTangentSpace_of_isCoulombFlow hu hu0 h hq hab
        hγ (.inl ⟨rfl, rfl⟩) hr (V := fun t => (v 0).2.1 • v t) (mem_univ _)
        ⟨hv.smul contDiff_const, fun t ht => ?_, c, _, hc,
          ⟨(v 0).2.1 • f, contMDiff_const.mul hf, (gaugeDirection_smul c _ hf).symm⟩,
          tendsSmoothly_smul e.isFrame (fun t => (hv.2 t).1.1) hs.1 tendsto_const_nhds hl.1,
          hl.2.1.const_mul _,
          tendsSmoothly_smul e.isFrame (fun t => (hv.2 t).1.2) hs.2 tendsto_const_nhds hl.2.2⟩
        (.inr (.inl ⟨rfl, hr0, mul_self_pos.2 h1⟩)))
      rw [linearisedFlow_smul γ contDiff_const hv.1, hv0 t ht]
      simp
  · have hr0 := hγ.radius_pos hu hu0 hq h0
    obtain rfl : T = univ := hT.resolve_right fun h => h0.ne' (h.1 0)
    obtain ⟨ι, b, lam, J, N, h⟩ := hflow 1
    exact mem_halfTangentSpace_of_isCoulombFlow hu hu0 h hq hab hγ (.inl ⟨rfl, rfl⟩) hr hvT hv
      (.inl ⟨rfl, hr0⟩)

end RefinedNotions
