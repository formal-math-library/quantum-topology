/-
Steps between the orbits of rest points, and broken trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Limits.LimitTrajectories
import Canon.Lemmas.MonopoleFloer.Push.PointLimits
import Canon.Lemmas.Topology.BrokenLines.Steps

/-!
# Steps between rest points

Lines on the blow-up with bounded rates run between the orbits of rest points.  If the height falls
along them, then chains of such lines are broken trajectories.

## Main definitions

* `MonopoleFloer.restOrbits hT q hJ L`: the orbits of the rest points with rates at most `L`.
* `MonopoleFloer.ratedOrbits hT q hJ A L I`: the orbits along lines with radii in `I`.

## Main results

* `MonopoleFloer.IsTrajectory.eq_of_isConstantModuloGauge`: trajectories which are constant up to
  gauge.
* `MonopoleFloer.exists_isTrajectory_of_isStep`: steps are trajectories.
* `MonopoleFloer.reaches_of_transGen`: **chains of steps** are broken trajectories.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction OrbitSpace)
open BrokenLines (IsDescending IsStep)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) (q : Field Y → Field Y) {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} (hJ : IsCircleAction b lam J) (A L : ℝ)

/-- The orbits of the rest points whose rates are at most `L`. -/
def restOrbits : Set (OrbitSpace hJ) :=
  orbitPoint hJ hT '' {x | coulombField e.isFrame u 1 q (extendedSection.symm ⇑x) = 0 ∧
    0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius ∧
    |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2)| ≤ L}

/-- The orbits along the lines with the bounds `A` and `L` whose radii lie in `I`. -/
def ratedOrbits (I : Set ℝ) : Set (ℝ → OrbitSpace hJ) :=
  (fun v t => orbitPoint hJ hT (v t)) '' {v | (∃ w, IsRatedLine u q A L q v w) ∧
    ∀ t, (pairPoint e.toFun (extendedSection.symm ⇑(v t)).2).radius ∈ I}

variable {hT q hJ A L} [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : IsTame e.isFrame u q)

include hu hu0 hq in
/-- Trajectories which are constant up to gauge begin and end in one class. -/
theorem IsTrajectory.eq_of_isConstantModuloGauge {a b : CriticalClass e.isFrame u q}
    {γ : ℝ → BlownUp Y} (h : IsTrajectory e.isFrame u q a b γ)
    (hγ : IsConstantModuloGauge (e := e.toFun) e.isFrame u γ) : a = b := by
  obtain ⟨c, hc, h₀⟩ := h.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := h.2.2.2.2
  have key {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {c : BlownUp Y}
      (hl : TendsToPoint e.toFun l γ c) (hc : IsConfiguration e.toFun c) :
      AreGaugeEquivalent e.isFrame u (γ 0) c := by
    obtain ⟨τ, hτ⟩ := l.exists_seq_tendsto
    exact (tendsToPair_const (he := e.isFrame) (h.2.1 0).1).areGaugeEquivalent hu hu0
      (hl.tendsToPair e.isFrame h.2.1 hc hτ) (h.2.1 0).1 hc.1
        (Frequently.of_forall fun n => ⟨(h.2.1 0).1, hγ (τ n)⟩)
  have h1 := equivalence_areGaugeEquivalent (e := e.toFun) (he := e.isFrame) hu0
  obtain ⟨g, hg, rfl⟩ := h1.trans (h1.symm (key h₀ hc.1.1)) (key h₁ hc'.1.1)
  exact (hc.gauge hu hu0 hq hg).unique hc'

variable [ConnectedSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily e.isFrame u E} {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => q + Q.map ε) N)
  (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
  {h : OrbitSpace hJ → ℕ} {I : Set ℝ}
  (hW : IsDescending (restOrbits hT q hJ L) (ratedOrbits hT q hJ A L I) h)
  (hh : ∀ (a : CriticalClass e.isFrame u q) p p', a.IsOrbit hT hJ p → a.IsOrbit hT hJ p' →
    h p = h p')

include hu hu0 hq hF hc hW hh

/-- **Steps between orbits of rest points** are trajectories. -/
theorem exists_isTrajectory_of_isStep {p p' : OrbitSpace hJ}
    (hp : IsStep (restOrbits hT q hJ L) (ratedOrbits hT q hJ A L I) p p') :
    ∃ a a' : CriticalClass e.isFrame u q, a.IsOrbit hT hJ p ∧ a'.IsOrbit hT hJ p' ∧
      ∃ γ, IsTrajectory e.isFrame u q a a' γ ∧
        ¬ IsConstantModuloGauge (e := e.toFun) e.isFrame u γ ∧ ∀ t, (γ t).radius ∈ I := by
  have hlt := hW.lt p p' hp
  obtain ⟨⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩, -, ⟨v, ⟨⟨w, hv⟩, hI⟩, rfl⟩, hr, -⟩ := hp
  obtain ⟨γ, θ, a, a', c, c', y, y', hγv, -, -, hγ, hac, hac', hy, hy', hlim⟩ :=
    hv.exists_isTrajectory hu hu0 hq hF hc
  have ha : a.IsOrbit hT hJ (orbitPoint hJ hT x) :=
    CriticalClass.IsOrbit.congr hu hu0 hq hF.exists_phase ⟨c, y, hac, hy, rfl⟩
      (tendsto_nhds_unique_inseparable hr.1 (tendsto_orbitPoint hJ (hlim 2).1))
  have ha' : a'.IsOrbit hT hJ (orbitPoint hJ hT x') :=
    CriticalClass.IsOrbit.congr hu hu0 hq hF.exists_phase ⟨c', y', hac', hy', rfl⟩
      (tendsto_nhds_unique_inseparable hr.2 (tendsto_orbitPoint hJ (hlim 2).2))
  refine ⟨a, a', ha, ha', γ, hγ, fun h1 => ?_, fun t => ?_⟩
  · obtain rfl := hγ.eq_of_isConstantModuloGauge hu hu0 hq h1
    exact hlt.ne (hh a _ _ ha' ha)
  · have h1 := hI t
    rwa [hγv.pairPoint_eq hn hu0 hγ.2.1] at h1

/-- **Chains of steps** are broken trajectories. -/
theorem reaches_of_transGen {p p' : OrbitSpace hJ}
    (hp : Relation.TransGen (IsStep (restOrbits hT q hJ L) (ratedOrbits hT q hJ A L I)) p p')
    {a a' : CriticalClass e.isFrame u q} (ha : a.IsOrbit hT hJ p) (ha' : a'.IsOrbit hT hJ p') :
    Reaches I a a' := by
  have key {p p' : OrbitSpace hJ}
      (hp : IsStep (restOrbits hT q hJ L) (ratedOrbits hT q hJ A L I) p p')
      {a a' : CriticalClass e.isFrame u q} (ha : a.IsOrbit hT hJ p) (ha' : a'.IsOrbit hT hJ p') :
      ∃ γ, IsTrajectory e.isFrame u q a a' γ ∧
        ¬ IsConstantModuloGauge (e := e.toFun) e.isFrame u γ ∧ ∀ t, (γ t).radius ∈ I := by
    obtain ⟨a₁, a₂, h1, h2, h3⟩ := exists_isTrajectory_of_isStep hu hu0 hq hF hc hW hh hp
    obtain rfl := ha.unique hu hu0 hq hF.exists_phase h1 .rfl
    obtain rfl := ha'.unique hu hu0 hq hF.exists_phase h2 .rfl
    exact h3
  induction hp generalizing a' with
  | single hp => exact .single (key hp ha ha')
  | tail hp h1 ih =>
    obtain ⟨a₁, _, h2, -⟩ := exists_isTrajectory_of_isStep hu hu0 hq hF hc hW hh h1
    exact (ih h2).tail (key h1 h2 ha')

end MonopoleFloer
