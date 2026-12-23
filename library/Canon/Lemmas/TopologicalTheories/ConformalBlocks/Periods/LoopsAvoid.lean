/-
Dual loops which avoid finitely many points of a closed oriented surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsDual
import Canon.Lemmas.Manifold.PathAvoidThin

/-!
# Dual loops avoiding finitely many points

A loop on a surface is homotopic, with fixed base point, to a loop which avoids finitely many
points other than the base point.  So every class of one component has a dual loop off a given
finite set, and the periods of a closed form may be read on these loops.

## Main results

* `FarTopology.ConformalBlocks.exists_isDualLoop_compl`: the loop.
* `FarTopology.ConformalBlocks.IsClosedField.hasZeroPeriods_compl_iff`: zero periods.
-/

open AlgebraicTopology BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A component of a surface has points outside every finite set. -/
theorem exists_mem_connectedComponent_notMem (p : S.carrier) {Q : Set S.carrier} (hQ : Q.Finite) :
    ∃ x ∈ connectedComponent p, x ∉ Q := by
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  set φ := extChartAt (𝓡 2) p
  obtain ⟨r, hr, -, hsub⟩ := Manifold.exists_chartBall_subset (n := 2) (a := p)
    (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  obtain ⟨r', hr', hball, -⟩ := Manifold.exists_chartBall_subset (n := 2) (a := p)
    (O := univ) univ_mem
  have hinf : (Metric.ball (φ p) (min r r')).Infinite :=
    infinite_of_mem_nhds (φ p) (Metric.ball_mem_nhds _ (lt_min hr hr'))
  obtain ⟨z, hz, hzQ⟩ := (hinf.sdiff (hQ.image φ)).nonempty
  have hzt : z ∈ φ.target := hball (Metric.ball_subset_ball (min_le_right _ _) hz)
  refine ⟨φ.symm z, hsub ⟨φ.map_target hzt, ?_⟩, fun h => hzQ ⟨_, h, φ.right_inv hzt⟩⟩
  rw [mem_preimage, φ.right_inv hzt]
  exact Metric.ball_subset_ball (min_le_left _ _) hz

/-- **Dual loops off a finite set.** -/
theorem exists_isDualLoop_compl (p : S.carrier) {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (ha : a ∈ S.componentClasses p) {Q : Set S.carrier} (hQ : Q.Finite) :
    ∃ γ, IsDualLoop S a γ ∧ range γ ⊆ Qᶜ := by
  obtain ⟨x, hxp, hxQ⟩ := exists_mem_connectedComponent_notMem p hQ
  obtain ⟨q, hq⟩ := exists_dual_path hxp ha
  have := hQ.to_subtype
  obtain ⟨q', hq', hh⟩ := Manifold.exists_homotopic_path_avoid (n := 2)
    (P := EuclideanSpace ℝ (Fin 0)) (D := Qᶜ) (ι := Q) (g := fun i _ => (i : S.carrier))
    (W := fun _ => univ) (by simp) (fun _ => isOpen_univ) (fun _ => contMDiffOn_const)
    (fun z hz => mem_iUnion.2 ⟨⟨z, not_not.1 hz⟩, 0, mem_univ _, rfl⟩) q hxQ hxQ
  refine exists_isDualLoop_of_path hQ.isClosed.isOpen_compl q' hq' ?_
  refine (congrArg (S.IsPoincareDual (q := 1) (p := 1) a) ?_).mp hq
  refine (Hurewicz.cycleClass_single_pathSimplex q).2.trans
    (Eq.trans ?_ (Hurewicz.cycleClass_single_pathSimplex q').2.symm)
  exact congrArg (fun c => Hurewicz.loopClass _ _ (Additive.ofMul (FundamentalGroup.fromPath c)))
    (Quotient.sound hh)

/-- A closed form has zero periods against a subgroup on the loops off a finite set exactly when
all its periods on the subgroup vanish. -/
theorem IsClosedField.hasZeroPeriods_compl_iff {θ : CovectorField S.carrier}
    (h : IsClosedField θ) {Q : Set S.carrier} (hQ : Q.Finite)
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : L = ⨆ p, L ⊓ S.componentClasses p) :
    HasZeroPeriods S θ Qᶜ L ↔ ∀ a ∈ L, h.periodMap a = 0 := by
  constructor
  · intro hz a ha
    suffices hle : L ≤ LinearMap.ker h.periodMap from hle ha
    rw [hL]
    refine iSup_le fun p => fun b hb => ?_
    obtain ⟨γ, hγ, hr⟩ := exists_isDualLoop_compl p hb.2 hQ
    exact LinearMap.mem_ker.2 ((h.pathIntegral_eq_periodMap hγ).symm.trans (hz b hb.1 γ hγ hr))
  · intro hz a ha γ hγ _
    rw [h.pathIntegral_eq_periodMap hγ, hz a ha]

end FarTopology.ConformalBlocks

end
