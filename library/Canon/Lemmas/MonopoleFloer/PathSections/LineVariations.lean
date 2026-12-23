/-
Velocities of families of trajectories and of lines in Coulomb gauge.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.LinearSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombConverse
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombKernel
import Canon.Lemmas.MonopoleFloer.DimensionRank
import Canon.Lemmas.MonopoleFloer.Push.GaugedLines

/-!
# Velocities of families of trajectories

In Coulomb gauge the decaying solutions of the linearised equation are its bounded solutions, up to
gauge.  So if the velocities of a family of lines are exactly the bounded solutions, then those of
the family of trajectories are exactly the decaying ones, up to gauge.

## Main results

* `MonopoleFloer.IsTrajectory.add_mem_decayingSolutions`: decaying solutions and gauge directions.
* `MonopoleFloer.IsCoulombFlow.existsUnique_mem_gaugePaths`: **the velocities** of a family.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Filter Set Manifold
open UniformSpace (Completion)
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SemilinearFlow (IsLinearSolution)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [ConnectedSpace Y] in
/-- Infinitesimal gauge transformations that do not depend on the time are decaying solutions. -/
theorem IsTrajectory.add_mem_decayingSolutions {q : Field Y → Field Y} (hq : IsTame e.isFrame u q)
    {a b : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory e.isFrame u q a b γ) {T : Set (ℝ → Tangent Y)}
    (hT : T = univ ∨ T = boundaryVariations) {V W : ℝ → Tangent Y}
    (hV : V ∈ decayingSolutions e.isFrame u q T γ) (hW : W ∈ gaugePaths e.isFrame u γ) :
    V + W ∈ decayingSolutions e.isFrame u q T γ := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨hVT, hV, hV0⟩ := hV
  obtain ⟨f, hf, hW⟩ := hW
  obtain rfl := funext hW
  have hF : FarTopology.InstantonClosed.IsSmoothFamily fun _ : ℝ => f := hf.comp contMDiff_snd
  have hl (l : Filter ℝ) : TendsSmoothly e.toFun l (fun _ => f) f := fun w ε hε =>
    .of_forall fun t y => by simpa using hε
  have hd := hγ.isDecaying_gaugeDirection_path hn hF ⟨f, hf, hl _⟩ ⟨f, hf, hl _⟩
  refine ⟨?_, hV.add hn hγ hd, ?_⟩
  · rcases hT with rfl | rfl
    · exact mem_univ _
    · exact fun t => (add_zero _).trans (hVT t)
  · refine (linearisedFlow_add hu hu0 hq (fun t => (hγ.2.1 t).1) hV.1.1 hd.1.1).trans ?_
    rw [hV0, zero_add]
    funext t
    rw [linearisedFlow_gaugeDirection_path hu hu0 hq hγ.1 hγ.2.2.1 hF]
    have h := orbitDirection_zero (he := e.isFrame) (u := u) (x := ((γ t).form, (γ t).spinor))
    simp only [deriv_const]
    exact Prod.ext (congrArg Prod.fst h :) (Prod.ext rfl (congrArg Prod.snd h :))

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- **The velocities of a family of trajectories** are exactly the decaying solutions of the
linearised equation, up to gauge, if those of the lines in Coulomb gauge are its bounded
solutions. -/
theorem IsCoulombFlow.existsUnique_mem_gaugePaths (h : IsCoulombFlow hT b lam J s q N)
    (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {a a' : CriticalClass e.isFrame u (q ε)}
    (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
      a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
    (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
    {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ)
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) {A : Type*}
    {D : A → ℝ → Tangent Y} {R : A → (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) → Prop}
    (hD : ∀ i, ∃ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) w ∧ R i w)
    (hR : ∀ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) w → ∃! i, R i w)
    (hV : ∀ {i} {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)} {V : ℝ → Tangent Y},
      IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) w → R i w →
      (∀ t, IsTangent e.toFun (γ t) (V t)) → IsCoulombVariation hT J γ θ v w V →
      V - D i ∈ gaugePaths e.isFrame u γ) :
    (∀ i, D i ∈ decayingSolutions e.isFrame u (q ε) T γ) ∧
      ∀ V ∈ decayingSolutions e.isFrame u (q ε) T γ, ∃! i, V - D i ∈ gaugePaths e.isFrame u γ := by
  obtain ⟨⟨θ₀, θ₁, hθ₀, hθ₁, hl₀, hl₁⟩, c₀, c₁, x, x', -, -, -, -, hl, hx, hx'⟩ :=
    h.exists_isFlowLine_of_isCoulombGauge hu hu0 hq hc hγ (hs.imp And.left fun h => ⟨h.1, h.2.1⟩) hθ
      hv
  have hTd : T = univ ∨ T = boundaryVariations := hs.imp And.right fun h => h.2.2
  have h0T : (0 : ℝ → Tangent Y) ∈ T := by
    rcases hTd with rfl | rfl
    exacts [mem_univ _, fun _ => rfl]
  have h0γ : IsTangentAlong e.toFun γ 0 := ⟨⟨⟨contMDiff_const, contMDiff_const⟩, contDiff_const⟩,
    fun t => ⟨⟨contMDiff_const, contMDiff_const⟩, by simp⟩⟩
  have hex {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
      (hw : IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) w) :
      ∃ V ∈ decayingSolutions e.isFrame u (q ε) T γ, IsCoulombVariation hT J γ θ v w V := by
    obtain ⟨V, hVT, hV, hV0, hzV⟩ := h.exists_isCoulombVariation hu hu0 hq ⟨a, a', hγ⟩ hv hl hx hx'
      hs h0T h0γ ⟨0, fun _ _ => rfl⟩ (f := fun _ => 0) (fun t => by
        rw [FrameFields.coe_zero]
        exact (extendedSection_turnedVariation_zero _ _).symm) (w := w) (by simpa using hw)
    exact ⟨V, ⟨hVT, hV, hV0⟩, hzV⟩
  refine ⟨fun i => ?_, fun V hVs => ?_⟩
  · obtain ⟨w, hw, hRw⟩ := hD i
    obtain ⟨V, hVs, hwV⟩ := hex hw
    simpa using hγ.add_mem_decayingSolutions hu hu0 (hq ε) hTd hVs
      (neg_mem (hV hw hRw hVs.2.1.1.2 hwV))
  · obtain ⟨w, f, hf, hw, hwV⟩ := h.exists_isLinearSolution_of_isDecaying hu hu0 hq hγ hv hl
      hx.2.1 hx'.2.1 (hs.imp And.left fun h => ⟨h.1, h.2.1, h.2.2 ▸ hVs.1⟩) hθ₀ hθ₁ hl₀ hl₁ hVs.2.1
        hVs.2.2
    set G : ℝ → Tangent Y := fun t => gaugeDirection (e := e.toFun) e.isFrame u (γ t) f
    have hG : G ∈ gaugePaths e.isFrame u γ := ⟨f, hf, fun _ => rfl⟩
    have hVG := hγ.add_mem_decayingSolutions hu hu0 (hq ε) hTd hVs hG
    obtain ⟨i, hi, hi'⟩ := hR w hw
    refine ⟨i, ?_, fun j hj => hi' j ?_⟩
    · convert sub_mem (hV hw hi hVG.2.1.1.2 hwV) hG using 1
      abel
    · obtain ⟨w', hw', hRw'⟩ := hD j
      obtain ⟨V', hVs', hwV'⟩ := hex hw'
      obtain ⟨g, hg, hgV⟩ : (fun t => (1 : ℝ) • V' t + (-1 : ℝ) • (V + G) t) ∈
          gaugePaths e.isFrame u γ := by
        convert sub_mem (sub_mem (hV hw' hRw' hVs'.2.1.1.2 hwV') hj) hG using 1
        funext t
        simp only [Pi.add_apply, Pi.sub_apply]
        module
      have h1 := h.eq_zero_of_gaugeDirection hu hu0 hq hγ hv hl hx hx'
        (w := (1 : ℝ) • w' + (-1 : ℝ) • w) (SemilinearFlow.isLinearSolution_smul_add_smul hw' hw
          fun _ => by simp) hg (by
            rw [← funext hgV]
            exact hwV'.smul_add_smul hwV 1 (-1))
      rw [one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
      rwa [← h1]

end MonopoleFloer
