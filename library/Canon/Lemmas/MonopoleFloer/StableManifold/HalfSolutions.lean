/-
Solutions of the linearised equation at negative times in Coulomb gauge.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.LinearSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombConverse
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombKernel
import Canon.Lemmas.MonopoleFloer.BlownUp.TrajectoryCharts

/-!
# Solutions at negative times in Coulomb gauge

A solution of the linearised equation at negative times, along a regular trajectory, is continued by
a solution with a right side which is zero off the unit interval.  So it is a bounded solution in
Coulomb gauge, up to an infinitesimal gauge transformation.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_isCoulombVariation_of_halfSolution`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A smooth function which is one at negative times and zero after the time one. -/
private theorem exists_cutOff : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ≤ 0, χ t = 1) ∧
    (∀ t, 1 ≤ t → χ t = 0) ∧ ∀ t ∉ Icc (0 : ℝ) 1, deriv χ t = 0 := by
  have h1 (t : ℝ) (ht : t ≤ 0) : Real.smoothTransition (1 - t) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 (t : ℝ) (ht : 1 ≤ t) : Real.smoothTransition (1 - t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨fun t => Real.smoothTransition (1 - t),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), h1, h2, fun t ht => ?_⟩
  rcases lt_or_ge t 0 with h0 | h0
  · refine (EventuallyEq.deriv_eq (f := fun _ => 1) ?_).trans (deriv_const _ _)
    filter_upwards [Iio_mem_nhds h0] with r hr using h1 r (le_of_lt hr)
  · refine (EventuallyEq.deriv_eq (f := fun _ => 0) ?_).trans (deriv_const _ _)
    filter_upwards [Ioi_mem_nhds (not_le.1 fun h1 => ht ⟨h0, h1⟩)] with r hr
    exact h2 r (le_of_lt hr)

/-- Limits of variations depend on the end of the path alone. -/
private theorem tendsToTangent_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {l : Filter ℝ} {V V' : ℝ → Tangent Y}
    {z : Tangent Y} (h : TendsToTangent e l V z) (hV : V =ᶠ[l] V') : TendsToTangent e l V' z :=
  ⟨fun w ε hε => by filter_upwards [h.1 w ε hε, hV] with t h1 h2 using h2 ▸ h1,
    h.2.1.congr' (hV.fun_comp fun V => V.2.1),
    fun w ε hε => by filter_upwards [h.2.2 w ε hε, hV] with t h1 h2 using h2 ▸ h1⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι : Type*}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {s : ℝ}
  {N : ℕ → (Fin 0 → ℝ) → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (h : IsCoulombFlow hT b lam J s (fun _ => q) N)

include hu hu0 hq h

/-- **Solutions at negative times in Coulomb gauge**, along a regular trajectory. -/
theorem IsCoulombFlow.exists_isCoulombVariation_of_halfSolution {a a' : CriticalClass e.isFrame u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u q a a' γ) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin e.isFrame u q T γ) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {x x' : Completion (FrameFields e.isFrame SpinorPair)}
    (hy : IsFlowLine b lam (N 0 0) x x' fun t => hT.embed 2 (v t))
    (hx : IsHyperbolicAt b lam J (N 0 0) x) (hx' : IsHyperbolicAt b lam J (N 0 0) x')
    {θ₀ θ₁ : Y → ℝ} (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀) (hθ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁)
    (hl₀ : TendsSmoothly e.toFun atBot θ θ₀) (hl₁ : TendsSmoothly e.toFun atTop θ θ₁)
    {V : ℝ → Tangent Y} (hVT : V ∈ T) (hV : IsTangentAlong e.toFun γ V)
    (hV0 : ∀ t ≤ 0, linearisedFlow e.isFrame u q γ V t = 0)
    (hVl : ∃ c z, TendsToPoint e.toFun atBot γ c ∧ IsOrbitTangent e.isFrame u c z ∧
      TendsToTangent e.toFun atBot V z) :
    ∃ (f : ℝ → FrameFields e.isFrame SpinorPair)
      (w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (V' : ℝ → Tangent Y) (g : Y → ℝ),
      (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (f t)) ∧ (∀ t, t ∉ Icc 0 1 → f t = 0) ∧
      IsLinearSolution b lam J (N 0 0) (fun t => hT.embed 2 (v t)) (fun t => hT.embed 2 (f t)) w ∧
      V' ∈ T ∧ IsDecaying e.isFrame u γ V' ∧ IsCoulombVariation hT J γ θ v w V' ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      V' 0 = V 0 + gaugeDirection (e := e.toFun) e.isFrame u (γ 0) g := by
  obtain ⟨χ, hχ, hχ1, hχ2, hχd⟩ := exists_cutOff
  have hj := isJetScale_freeOperator hu hu0 hn hT
  -- the solution is cut off after the time zero
  have hV₀ := hV.smul hχ
  have hW := (hV.smul hχ.neg).linearisedFlow hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1
  set W := linearisedFlow e.isFrame u q γ fun t => (-χ t) • V t with hW'
  have hWt (t : ℝ) : W t = -(deriv χ t • V t + χ t • linearisedFlow e.isFrame u q γ V t) := by
    rw [hW', linearisedFlow_smul γ hχ.neg hV.1, deriv.fun_neg, neg_smul, neg_smul, neg_add]
  have hW0 (t : ℝ) (ht : t ∉ Icc 0 1) : W t = 0 := by
    rw [hWt, hχd t ht, zero_smul, zero_add]
    rcases le_or_gt t 0 with h0 | h0
    · rw [hV0 t h0, smul_zero, neg_zero]
    · rw [hχ2 t (le_of_lt (not_le.1 fun h1 => ht ⟨h0.le, h1⟩)), zero_smul, neg_zero]
  have hWT : W ∈ T := by
    rcases hs with ⟨-, rfl⟩ | ⟨-, hγ0, rfl⟩
    · exact mem_univ _
    · intro t
      have h1 (t : ℝ) : (V t).2.1 = 0 := hVT t
      rw [hWt]
      simp [linearisedFlow, tangentTimeDeriv, hessian, blownGradient, BlownUp.move, hγ0, h1]
  -- its right side has a solution along the whole trajectory
  have hE : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection
      ((0 : Y → ℝ), turnedVariation e.isFrame u (γ t) (θ t) (W t)) :=
    isSmoothFamily_extendedSection_iff.2
      ⟨contMDiff_const, isSmoothFamily_turnedVariation hu hu0 hγ.1 hW.1 hv.contMDiff⟩
  set f : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hE t)
  have hf (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (f t) := hj.contDiff_embed hE n
  have hf0 (t : ℝ) (ht : t ∉ Icc 0 1) : f t = 0 := FrameFields.ext' <|
    (congrArg (fun W => extendedSection ((0 : Y → ℝ), turnedVariation e.isFrame u (γ t) (θ t) W))
      (hW0 t ht)).trans (extendedSection_turnedVariation_zero _ _)
  obtain ⟨C, hC⟩ := (hf 2).continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun t ht => by rw [hf0 t ht, map_zero])
  obtain ⟨w₁, hw₁⟩ := h.exists_isLinearSolution_of_isRegularWithin hu hu0 hq hγ hs hr hv hy hx hx'
    (.ofNormedAddCommGroup _ (hf 2).continuous C hC)
  obtain ⟨V₁, hV₁T, hV₁, hV₁W, hwV₁⟩ := h.exists_isCoulombVariation hu hu0 (fun _ => hq)
    ⟨a, a', hγ⟩ hv hy hx hx' hs hWT hW ⟨2, fun t ht => hW0 t fun h1 => by
      rw [abs_of_nonneg h1.1] at ht
      linarith [h1.2]⟩ (fun _ => rfl) hw₁
  -- the sum decays and solves the equation without right side
  have hz (c : BlownUp Y) : IsOrbitTangent e.isFrame u c (0 : Tangent Y) := by
    have h := orbitDirection_zero (he := e.isFrame) (u := u) (x := (c.form, c.spinor))
    exact ⟨0, contMDiff_const,
      Prod.ext (congrArg Prod.fst h.symm :) (Prod.ext rfl (congrArg Prod.snd h.symm :))⟩
  have hV₀d : IsDecaying e.isFrame u γ fun t => χ t • V t := by
    obtain ⟨c, z, hc, hcz, hVz⟩ := hVl
    obtain ⟨c', -, hc'⟩ := hγ.2.2.2.2
    refine ⟨hV₀, ⟨c, z, hc, hcz, tendsToTangent_congr hVz ?_⟩, c', 0, hc', hz _,
      tendsToTangent_congr (V := fun _ => 0) ?_ ?_⟩
    · filter_upwards [Iic_mem_atBot (0 : ℝ)] with t ht
      rw [hχ1 t ht, one_smul]
    · exact ⟨fun w ε hε => .of_forall fun t y => by simpa using hε, tendsto_const_nhds,
        fun w ε hε => .of_forall fun t y => by simpa using hε⟩
    · filter_upwards [Ici_mem_atTop (1 : ℝ)] with t ht
      rw [hχ2 t ht, zero_smul]
  have hD0 : linearisedFlow e.isFrame u q γ (fun t => χ t • V t + V₁ t) = 0 := by
    rw [linearisedFlow_add hu hu0 hq (fun t => (hγ.2.1 t).1) hV₀.1 hV₁.1.1, hV₁W]
    funext t
    rw [Pi.add_apply, linearisedFlow_smul γ hχ hV.1, hWt, add_neg_cancel, Pi.zero_apply]
  obtain ⟨w₂, g, hg, hw₂, hwV₂⟩ := h.exists_isLinearSolution_of_isDecaying hu hu0 (fun _ => hq) hγ
    hv hy hx.2.1 hx'.2.1 (V := fun t => χ t • V t + V₁ t) (by
      rcases hs with ⟨h1, -⟩ | ⟨h1, h2, rfl⟩
      · exact .inl h1
      · refine .inr ⟨h1, h2, fun t => ?_⟩
        have h3 : (V t).2.1 = 0 := hVT t
        have h4 : (V₁ t).2.1 = 0 := hV₁T t
        simp [h3, h4]) hθ₀ hθ₁ hl₀ hl₁ (hV₀d.add hn hγ hV₁) hD0
  refine ⟨fun t => -f t, (1 : ℝ) • w₂ + (-1 : ℝ) • w₁,
    fun t => χ t • V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) g, g, fun n => ?_,
    fun t ht => neg_eq_zero.2 (hf0 t ht),
    SemilinearFlow.isLinearSolution_smul_add_smul hw₂ hw₁ fun t => ?_, ?_,
    hV₀d.add hn hγ (hγ.isDecaying_gaugeDirection hn hg), ?_, hg, ?_⟩
  · simpa only [map_neg] using (hf n).neg
  · simp
  · rcases hs with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · exact mem_univ _
    · intro t
      have h3 : (V t).2.1 = 0 := hVT t
      simp [gaugeDirection, h3]
  · have h1 := hwV₂.smul_add_smul hwV₁ 1 (-1)
    have h2 (t : ℝ) : (1 : ℝ) • (χ t • V t + V₁ t +
        gaugeDirection (e := e.toFun) e.isFrame u (γ t) g) + (-1 : ℝ) • V₁ t =
          χ t • V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) g := by
      rw [one_smul, neg_one_smul]
      abel
    simp only [h2] at h1
    exact h1
  · simp only [hχ1 0 le_rfl, one_smul]

end MonopoleFloer
