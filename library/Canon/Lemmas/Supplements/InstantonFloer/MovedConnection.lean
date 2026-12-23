/-
Gauge transformations of determinant one which move a critical connection.
-/
import Canon.InstantonFloer.Admissible.FloerData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Automorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StaticAction

/-!
# Moved connections

A generator of instanton homology is irreducible, so a gauge transformation of determinant one which
is neither `1` nor `-1` at some point moves it.  So its class contains more than one connection on
its bundle.

## Main results

* `Supplements.InstantonFloer.exists_mem_gaugeGroup`: the gauge transformation.
* `Supplements.InstantonFloer.exists_isIso_ne`: the moved connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking InstantonFloer.Admissible
open FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official
open FurtherProofs.PropertyP

noncomputable section

namespace Supplements.InstantonFloer

/-- The Cayley transform of a quaternion which is not real is neither `1` nor `-1`. -/
theorem cayley_ne {q : ℍ[ℝ]} (h : q.im ≠ 0) : cayley 1 q ≠ 1 ∧ cayley 1 q ≠ -1 := by
  refine ⟨fun h2 => h ?_, fun h2 => inv_ne_zero (one_add_ne_zero 1 q) ?_⟩
  · have h3 : (2 : ℝ) • cayleyInv 1 q = (2 : ℝ) • 1 := by
      rw [two_smul ℝ (1 : ℍ[ℝ])]
      exact sub_eq_iff_eq_add.1 h2
    simpa using inv_eq_one.1 (smul_right_injective _ (two_ne_zero (α := ℝ)) h3)
  · have h3 : (2 : ℝ) • cayleyInv 1 q = 0 := by simpa using sub_eq_iff_eq_add.1 h2
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **A gauge transformation which is not central** at a given point. -/
theorem exists_mem_gaugeGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I N n} (F : QuaternionBundle T) (x : N) :
    ∃ u ∈ F.gaugeGroup, u x ≠ 1 ∧ u x ≠ -1 := by
  let q : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let w (y : N) : ℍ[ℝ] := (F.turn (T.index x) y).symm (F.turn (T.index x) x q)
  have hw : ∀ y ∈ T.source (T.index x), F.IsSmoothAt w y := fun y hy =>
    (MetricBundle.isSmoothAt_iff hy).2
      (contMDiffAt_const (c := F.turn (T.index x) x q) |>.congr_of_eventuallyEq
        (.of_forall fun _ => (F.turn (T.index x) _).apply_symm_apply _))
  obtain ⟨f, hf, hfw⟩ := MetricBundle.exists_isSmooth_eventuallyEq (isClosed_singleton (x := x))
    (T.isOpen_source _) (singleton_subset_iff.2 (T.mem_source_index x)) hw
  have h0 : f x = q := ((hfw x rfl).eq_of_nhds).trans ((F.turn (T.index x) x).symm_apply_apply q)
  refine ⟨fun y => cayley 1 (f y), ⟨(F.isParallelMap_cayley 1).isSmooth (contDiff_top_cayley 1) hf,
    fun y => norm_cayley _ _⟩, cayley_ne fun h => ?_⟩
  exact one_ne_zero (congrArg QuaternionAlgebra.imI (h0 ▸ h : q.im = 0))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M}

/-- **Generators are moved** by a gauge transformation of determinant one. -/
theorem exists_isIso_ne (a : FloerData o w) {c : MarkedConnection a.atlas univ w}
    (hc : c.form ∈ criticalForms a.metric a.perturbation c.spin) :
    ∃ (β : FrameOneForm a.atlas) (hβ : c.bundle.IsConnection β) (τ : FrameZeroForm a.atlas),
      c.IsIso ⟨c.bundle, β, hβ, c.spin, c.isMarking⟩ τ ∧
        ∃ i, ∃ x ∈ a.atlas.domain i, ∃ μ, β i x μ ≠ c.form i x μ := by
  have := a.t2Space
  have := a.compactSpace
  have := a.connectedSpace
  borelize M
  have hA i := (a.isPositive i).1
  obtain ⟨S, -, hS, hT⟩ := exists_isRegular a.toWebData hA c
  obtain ⟨u, hu, h1, h2⟩ := exists_mem_gaugeGroup
    (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection) (Classical.arbitrary M)
  have hτ := isBundleIso_sectionTurn a.metric a.isOriented hA c.isConnection hu
  have hl (k : charts a.atlas) (x : M) (hx : x ∈ a.atlas.chart k.1 '' a.atlas.domain k.1) :=
    liftsRotation_sectionTurn (I := I) a.metric a.isOriented hA c.isConnection hu.2 k hx
  have h3 := carries_carriedForm (B := c.form) hτ
  refine ⟨_, isConnection_carriedForm hτ c.isConnection, _, ⟨hτ, h3,
    isCompatible_of_isSmooth a.metric a.isOriented hA c.isConnection c.spin _ hτ hu.1 hl⟩, ?_⟩
  by_contra! h
  have h4 := gaugeTransform_toForm a.metric a.isOriented hA c.isConnection c.isConnection
    c.isConnection (fun i x hx μ => h i x hx μ ▸ h3 i x hx μ) hu.1 hl
  exact (hS.eq_one_or_of_gaugeTransform_eq ((isCritical_toForm_iff a.metric a.isOriented hA
    c.isConnection hT c.isConnection).2 hc) hu h4 _).elim h1 h2

end Supplements.InstantonFloer
