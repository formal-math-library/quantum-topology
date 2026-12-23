/-
The solution of the linearised equation that leads out of the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.OrderRadius
import Canon.Lemmas.MonopoleFloer.Push.RigidClock
import Canon.Lemmas.MonopoleFloer.Reducible.Dimension

/-!
# The direction out of the boundary

A trajectory in the boundary of the blow-up from a boundary unstable to a boundary stable class is a
boundary point of its moduli space.  In Coulomb gauge the linearised equation has a solution along
which the radius changes.

## Main result

* `MonopoleFloer.IsCoulombFlow.exists_fderiv_orderRadius_ne_zero`
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Set Manifold UniformSpace MeasureTheory
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsLinearSolution IsCircleAction rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

omit [T2Space Y] [ConnectedSpace Y] in
/-- The radius changes in a direction if the spinor is not orthogonal to that of the direction. -/
private theorem fderiv_orderRadius_ne_zero {m : ℕ}
    {x w : Completion (FrameFields e.isFrame SpinorPair)}
    (h : ⟪J ((hT.inclusion ^ m) x), J ((hT.inclusion ^ m) w)⟫ ≠ 0) :
    fderiv ℝ (orderRadius hT J m) x w ≠ 0 := by
  set A := J ∘L hT.inclusion ^ m
  have h0 : A x ≠ 0 := fun h0 => h (by
    rw [show J ((hT.inclusion ^ m) x) = 0 from h0, inner_zero_left])
  have hd : DifferentiableAt ℝ (fun x => ‖A x‖) x := A.differentiableAt.norm ℝ h0
  have h1 := (A.hasFDerivAt (x := x)).norm_sq.unique (hd.hasFDerivAt.pow 2)
  intro h2
  have h3 : fderiv ℝ (fun x => ‖A x‖) x w = 0 := by
    rwa [show orderRadius hT J m = fun x => ‖A x‖ - 1 from rfl, fderiv_sub_const] at h2
  have h4 := DFunLike.congr_fun h1 w
  simp [h3] at h4
  exact h h4

variable {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)

omit [T2Space Y] [ConnectedSpace Y] in
include h hu0 hγ hv in
/-- The spinor of a variation in Coulomb gauge in the direction of the spinor. -/
private theorem inner_phase_eq {t : ℝ} {g : FrameFields e.isFrame SpinorPair} {V : Tangent Y}
    (hV : IsTangent e.toFun (γ t) V) (hg : (extendedSection.symm ⇑g).2 =
      turnedVariation e.isFrame u (γ t) (θ t) V) :
    ⟪J (hT.embed 0 (v t)), J (hT.embed 0 g)⟫ = (1 + (γ t).radius) * V.2.1 := by
  let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection (0, 0, (extendedSection.symm ⇑(v t)).2.2))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const,
      (isSmoothExtended_symm (v t).contMDiff).2.2⟩)
  have h1 : J (J (hT.embed 0 (v t))) = -hT.embed 0 z :=
    phase_phase hu0 h.exists_phase (w := z) rfl 0
  have h2 := (h.isCircleAction_phase hu0).inner_left (J (hT.embed 0 (v t))) (hT.embed 0 g)
  rw [h1, inner_neg_left, neg_inj, hT.embed_zero, hT.embed_zero, Completion.inner_coe] at h2
  have h3 (y : Y) : ⟪z y, g y⟫ = (1 + (γ t).radius) * (V.2.1 * ‖(γ t).spinor y‖ ^ 2 +
      (1 + (γ t).radius) * ⟪(γ t).spinor y, V.2.2 y⟫) := by
    have h4 : (extendedSection.symm ⇑(v t)).2.2 y = (1 + (γ t).radius) •
        SeibergWitten.spinorSMul (direction e.isFrame u y) (Complex.exp (θ t y * Complex.I))
          ((γ t).spinor y) := by
      rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
      rfl
    have h5 : (extendedSection.symm ⇑g).2.2 y =
        SeibergWitten.spinorSMul (direction e.isFrame u y) (Complex.exp (θ t y * Complex.I))
          (V.2.1 • (γ t).spinor y + (1 + (γ t).radius) • V.2.2 y) := by
      rw [hg]
      rfl
    rw [← extendedSection.apply_symm_apply ⇑g, show ⇑z = extendedSection _ from rfl,
      inner_extendedSection, h4, h5, real_inner_smul_left, inner_spinorSMul
        (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y))
        (Complex.norm_exp_ofReal_mul_I _), inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp
  rw [hT.embed_zero g, ← h2, FrameFields.inner_def]
  simp only [h3]
  have hφ := (hγ t).1.2.continuous
  rw [integral_const_mul, integral_add ((integrable_frameVolume e.isFrame
    (hφ.norm.fun_pow 2)).const_mul _) ((integrable_frameVolume e.isFrame
      (hφ.inner hV.1.2.continuous)).const_mul _), integral_const_mul, integral_const_mul,
    (hγ t).2.2, hV.2, mul_one, mul_zero, add_zero]

include h hu hu0 in
/-- **The direction out of the boundary**: along a trajectory in the boundary of the blow-up from a
boundary unstable to a boundary stable class, the linearised equation in Coulomb gauge has a
solution which changes the radius. -/
theorem IsCoulombFlow.exists_fderiv_orderRadius_ne_zero (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}
    {a a' : CriticalClass e.isFrame u (q ε)} (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
      a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
    (ha : a ∈ unstableClasses e.isFrame u (q ε)) (ha' : a' ∈ stableClasses e.isFrame u (q ε))
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (h0 : ∀ t, (γ t).radius = 0)
    (hs : s = 1) {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsCoulombPath u γ θ v) (hθ : IsCoulombGauge e.isFrame u γ θ) (n : ℕ)
    {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hy : ∀ t, hT.embed (n + 2) (v t) = y t) :
    ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N n ε) y 0 w ∧
        fderiv ℝ (orderRadius hT J (n + 2)) (y 0) (w 0) ≠ 0 := by
  -- the solution normal to the boundary
  obtain ⟨L, hL, hl⟩ := (exists_tendsto_rate hu hu0 (hq ε) hγ.2.1 hγ.2.2.2.1).2 ha
  obtain ⟨L', hL', hl'⟩ := (exists_tendsto_rate hu hu0 (hq ε) hγ.2.1 hγ.2.2.2.2).1 ha'
  obtain ⟨c, -, hc₀⟩ := hγ.2.2.2.1
  obtain ⟨c', -, hc₁⟩ := hγ.2.2.2.2
  obtain ⟨-, hV, hV0⟩ := (isSplitAlong_of_isTame hu hu0 (hq ε) hγ.1
    h0).normalPath_mem_decayingSolutions hc₀ hc₁ hL hl hL' hl'
  -- in Coulomb gauge
  obtain ⟨⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩, c₀, c₁, x, x', -, -, -, -, hl, hx, hx'⟩ :=
    h.exists_isFlowLine_of_isCoulombGauge hu hu0 hq hc hγ (.inl hs) hθ hv
  obtain ⟨hJ, hNJ, hJR, -, -⟩ := h.isCircleAction hu hu0 hq
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  obtain ⟨z, φ, hφ, hz, hzV⟩ := h.exists_isLinearSolution_of_isDecaying hu hu0 hq hγ hv hl
    hx.2.1 hx'.2.1 (.inl hs) hθ₀ hθ₁ hl₀ hl₁ hV hV0
  obtain ⟨w, τ, hw, hwz⟩ := (h.isScaleField ε).exists_isLinearSolution_lift hl
    (h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2) hx.2.1 hx'.2.1 hJR hJ h.exists_finset
    (fun x hx => hx) (fun n θ x hx => ⟨hUJ θ x hx, hNJ n ε θ x hx⟩) hz n
  have hyv (t : ℝ) : hT.embed (2 + n) (v t) = y t := by rw [← hy, add_comm]
  simp only [hyv] at hw
  refine ⟨w, hw, fderiv_orderRadius_ne_zero ?_⟩
  obtain ⟨g, F, hg, -, hF0, -, -, hgF⟩ := hzV
  have h1 := isTangent_add_smul e.isFrame (hγ.2.1 0) (hV.1.2 0) (v := _)
    ⟨isSmoothField_gaugeDirection e.isFrame hn (hγ.2.1 0).1 hφ, integral_inner_gaugeDirection _ _⟩ 1
  rw [one_smul] at h1
  have h2 := hgF 0
  rw [hF0, orbitDirection_zero, add_zero] at h2
  have h3 := inner_phase_eq h hu0 hγ.2.1 hv h1 h2
  have h4 : (hT.inclusion ^ (n + 2)) (y 0) = hT.embed 0 (v 0) := by
    rw [← hy, inclusion_pow_embed_self, hT.embed_zero]
  have h5 : (hT.inclusion ^ (n + 2)) (w 0) = hT.embed 0 (g 0) + τ 0 • J (hT.embed 0 (v 0)) := by
    rw [add_comm n, pow_add, mul_apply_eq_comp, hwz, ← hg, map_add, map_smul,
      ← phase_inclusion_pow h.exists_phase, inclusion_pow_embed_self, inclusion_pow_embed_self,
      hT.embed_zero, hT.embed_zero]
  have h6 := hJ.inner_left (J (hT.embed 0 (v 0))) (J (hT.embed 0 (v 0)))
  rw [real_inner_comm] at h6
  rw [h4, h5, map_add, map_smul, inner_add_right, h3, real_inner_smul_right,
    show ⟪J (hT.embed 0 (v 0)), J (J (hT.embed 0 (v 0)))⟫ = 0 by linarith, h0]
  simp [normalPath, gaugeDirection]

end MonopoleFloer
