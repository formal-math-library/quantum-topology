/-
Variations along half-trajectories in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombConverse
import Canon.Lemmas.RefinedNotions.StableManifolds.HalfLines

/-!
# Half-solutions in Coulomb gauge

Along a trajectory on the blow-up consider a path of variations that decays modulo gauge, and whose
linearised equation fails on a bounded set of times only.  After an infinitesimal gauge
transformation it is a bounded solution, in Coulomb gauge, of the linearised equation with the same
error on the right-hand side.  So a solution on `(-∞, 0]`, cut off after time zero, becomes a
solution on the whole line.

## Main results

* `RefinedNotions.exists_isDecaying_eqOn`: solutions on a half-line, cut off.
* `RefinedNotions.exists_isCoulombVariation_of_isDecaying`: the variations in Coulomb gauge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace RefinedNotions

section Cut

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- **Solutions on a half-line, cut off**: a solution of the linearised equation on `(-∞, 0]` that
decays modulo gauge agrees there with a path on the whole line which decays modulo gauge and solves
the equation outside a bounded set. -/
theorem exists_isDecaying_eqOn {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ T = boundaryVariations) {V : ℝ → Tangent Y} (hVT : V ∈ T)
    (hV : IsHalfSolution he u q γ (Iic 0) atBot V) :
    ∃ V' ∈ T, IsDecaying he u γ V' ∧ (∃ R : ℝ, ∀ t, R ≤ |t| → linearisedFlow he u q γ V' t = 0) ∧
      ∀ t ≤ 0, V' t = V t ∧ linearisedFlow he u q γ V' t = 0 := by
  obtain ⟨hV, h0, hd⟩ := hV
  let χ (t : ℝ) : ℝ := Real.smoothTransition (2 - t)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ1 (t : ℝ) (ht : t ≤ 1) : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hχ2 (t : ℝ) (ht : 2 ≤ t) : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hL (t : ℝ) := linearisedFlow_smul (he := he) (u := u) (q := q) γ hχ hV.1 t
  have h1 (t : ℝ) (ht : t ≤ 0) : χ t • V t = V t ∧
      linearisedFlow he u q γ (fun t => χ t • V t) t = 0 := by
    have hχ' : deriv χ t = 0 := by
      refine ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [gt_mem_nhds (ht.trans_lt one_pos)] with s hs using hχ1 s hs.le
    rw [hL, hχ', hχ1 t (by linarith), h0 t ht]
    simp
  obtain ⟨c, z, hc, hz, h2⟩ := hd
  obtain ⟨c', -, hc'⟩ := hγ.2.2.2.2
  have h3 : gaugeDirection (e := e) he u c' 0 = 0 := by
    have h := orbitDirection_zero (he := he) (u := u) (x := (c'.form, c'.spinor))
    exact Prod.ext (congrArg Prod.fst h :) (Prod.ext rfl (congrArg Prod.snd h :))
  refine ⟨fun t => χ t • V t, ?_, ⟨hV.smul hχ, ⟨c, z, hc, hz, tendsToTangent_congr
    ((eventually_le_atBot 0).mono fun t ht => (h1 t ht).1.symm) h2⟩, c', 0, hc',
      ⟨0, contMDiff_const, h3.symm⟩, tendsToTangent_congr (v := fun _ => 0)
      ((eventually_ge_atTop 2).mono fun t ht => by simp [hχ2 t ht])
        ⟨fun w ε hε => .of_forall fun t x => ?_, tendsto_const_nhds,
          fun w ε hε => .of_forall fun t x => ?_⟩⟩, ⟨3, fun t ht => ?_⟩, h1⟩
  · rcases hT with rfl | rfl
    · exact mem_univ _
    · exact fun t => by simp [hVT t]
  · simpa using hε
  · simpa using hε
  · rcases le_abs.1 ht with ht | ht
    · have hχ' : deriv χ t = 0 := by
        refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [lt_mem_nhds (show 2 < t by linarith)] with s hs using hχ2 s hs.le
      rw [hL, hχ', hχ2 t (by linarith)]
      simp
    · exact (h1 t (by linarith)).2

end Cut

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
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {a a' : CriticalClass e.isFrame u (q ε)}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  {θ₀ θ₁ : Y → ℝ} (hθ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₀) (hθ₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁)
  (hl₀ : TendsSmoothly e.toFun atBot θ θ₀) (hl₁ : TendsSmoothly e.toFun atTop θ θ₁)
  {x x' : Completion (FrameFields e.isFrame SpinorPair)}
  (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
  (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')
  (hr : ∀ f : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
    ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) f w)

include hu hu0 h hq hγ hs hv hθ₀ hθ₁ hl₀ hl₁ hy hx hx' hr

/-- **Decaying variations in Coulomb gauge**: if the linearised flow of a variation has compact
support, then up to an infinitesimal gauge transformation the variation is a bounded solution of the
equation in Coulomb gauge with this right-hand side. -/
theorem exists_isCoulombVariation_of_isDecaying {V : ℝ → Tangent Y} (hVT : V ∈ T)
    (hV : IsDecaying e.isFrame u γ V)
    (hR : ∃ R : ℝ, ∀ t, R ≤ |t| → linearisedFlow e.isFrame u (q ε) γ V t = 0) :
    ∃ (f : ℝ → FrameFields e.isFrame SpinorPair)
      (w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) (κ : Y → ℝ),
      (∀ t, ⇑(f t) = extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t)
        (linearisedFlow e.isFrame u (q ε) γ V t))) ∧
      IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun t => hT.embed 2 (f t)) w ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ ∧ IsCoulombVariation hT J γ θ v w fun t =>
        V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) κ := by
  have hT' : T = univ ∨ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations :=
    hs.imp And.right And.right
  have hL := hV.1.linearisedFlow hu hu0 (hq ε) hγ.1 hγ.2.1 hγ.2.2.1
  have hLT := linearisedFlow_mem (he := e.isFrame) (u := u) (q := q ε) hT' hVT
  set W := linearisedFlow e.isFrame u (q ε) γ V
  obtain ⟨R, hR⟩ := hR
  -- the triples of the right-hand side, with the other sign
  have hF : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection
      ((0 : Y → ℝ), turnedVariation e.isFrame u (γ t) (θ t) ((-1 : ℝ) • W t)) :=
    isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, isSmoothFamily_turnedVariation hu hu0
      hγ.1 (hL.smul (χ := fun _ => -1) contDiff_const).1 hv.contMDiff⟩
  let f (t : ℝ) : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hF t)
  have hc : Continuous fun t => hT.embed 2 (f t) :=
    ((isJetScale_freeOperator hu hu0 hn hT).contDiff_embed hF 2).continuous
  have hf0 (t : ℝ) (ht : t ∉ Icc (-R) R) : hT.embed 2 (f t) = 0 := by
    have h0 : (-1 : ℝ) • W t = 0 := by
      rw [hR t (le_of_not_gt fun h => ht (abs_le.1 h.le)), smul_zero]
    refine (congrArg (hT.embed 2) (FrameFields.ext' ?_)).trans (map_zero _)
    exact (congrArg (fun w => extendedSection (0, turnedVariation e.isFrame u (γ t) (θ t) w))
      h0).trans (extendedSection_turnedVariation_zero _ _)
  obtain ⟨C, hC⟩ := (HasCompactSupport.intro isCompact_Icc hf0).exists_bound_of_continuous hc
  obtain ⟨w₁, hw₁⟩ := hr (.ofNormedAddCommGroup _ hc C hC)
  obtain ⟨V₁, hV₁T, hV₁, hV₁W, hc₁⟩ := h.exists_isCoulombVariation hu hu0 hq ⟨a, a', hγ⟩ hv hy hx
    hx' hs (W := fun t => (-1 : ℝ) • W t) (by
      rcases hT' with rfl | ⟨-, rfl⟩
      · exact mem_univ _
      · exact fun t => by simp [hLT t]) (hL.smul contDiff_const)
    ⟨R, fun t ht => by rw [hR t ht, smul_zero]⟩ (f := f) (fun _ => rfl) hw₁
  -- the sum of both variations is a solution
  obtain ⟨w₂, κ, hκ, hw₂, hc₂⟩ := h.exists_isLinearSolution_of_isDecaying hu hu0 hq hγ hv hy
    hx.2.1 hx'.2.1 (V := fun t => V t + V₁ t) (hs.imp And.left fun h => ⟨h.1, h.2.1, fun t => by
      obtain ⟨-, -, rfl⟩ := h
      simp [hVT t, hV₁T t]⟩) hθ₀ hθ₁ hl₀ hl₁ (hV.add hn hγ hV₁) (by
      rw [linearisedFlow_add hu hu0 (hq ε) (fun t => (hγ.2.1 t).1) hV.1.1 hV₁.1.1, hV₁W]
      funext t
      simp [W])
  refine ⟨fun t => (-1 : ℝ) • f t, w₂ - w₁, κ, fun t => ?_, ?_, hκ, ?_⟩
  · have h1 : ⇑(f t) = extendedSection
        ((0 : Y → ℝ), turnedVariation e.isFrame u (γ t) (θ t) ((-1 : ℝ) • W t)) := rfl
    rw [FrameFields.coe_smul, h1, turnedVariation_smul, ← map_smul, Prod.smul_mk, smul_smul]
    simp
  · refine Eq.mp (congrArg (fun g => IsSolution b lam g ⇑(w₂ - w₁)) (funext fun t => ?_))
      (hw₂.sub hw₁)
    simp only [Pi.sub_apply, map_smul, BoundedContinuousFunction.coe_sub, map_sub,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    module
  · have h1 := hc₂.smul_add_smul hc₁ 1 (-1)
    have h2 : (fun t => (1 : ℝ) • w₂ t + (-1 : ℝ) • w₁ t) = ⇑(w₂ - w₁) := by
      funext t
      simp [sub_eq_add_neg]
    have h3 : (fun t => (1 : ℝ) • (V t + V₁ t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) κ) +
        (-1 : ℝ) • V₁ t) = fun t => V t + gaugeDirection (e := e.toFun) e.isFrame u (γ t) κ := by
      funext t
      rw [one_smul, neg_one_smul]
      abel
    rwa [h2, h3] at h1

end RefinedNotions
