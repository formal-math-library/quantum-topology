/-
Loops dual to the classes of one component of a closed oriented surface.
-/
import Canon.Lemmas.Bordism.ComponentCup
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Loops
import Canon.Lemmas.FundamentalGroup.EdgeLoops
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Dual loops

A class of the first cohomology of a closed oriented surface which vanishes off a component has
its Poincaré dual in the component, where it is the class of a loop by the Hurewicz theorem; the
loop is homotopic to a smooth loop of period one.  Hence the periods of a closed form with zero
periods against a Lagrangian subgroup vanish on all of the subgroup.

## Main results

* `FarTopology.ConformalBlocks.exists_isDualLoop`: the loop.
* `FarTopology.ConformalBlocks.IsClosedField.hasZeroPeriods_iff`: zero periods.
-/

open AlgebraicTopology BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : ClosedOrientedManifold 2}

/-- A class of one component is dual to a cycle of the component. -/
theorem exists_dual_cycle_component (p : S.carrier) {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (ha : a ∈ S.componentClasses p) :
    ∃ z : singularChain (connectedComponent p) 1,
      singularChainBoundary (connectedComponent p) 1 z = 0 ∧
        S.IsPoincareDual (q := 1) (p := 1) a (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
            (singularChainPush 1 (subsetInclusion (connectedComponent p)) z))) := by
  classical
  obtain ⟨α, rfl, hα⟩ := exists_cocycle_vanishing_off (n := 0) _ a (LinearMap.mem_ker.1 ha)
  obtain ⟨μ⟩ := FundamentalCycle.nonempty S
  set c := capChain 1 1 2 (α : singularCochain S.carrier ℤ 1) μ.chain with hc
  have hmem : c ∈ singularChainsIn S.carrier (connectedComponent p) 1 := by
    rw [hc, capChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ ?_
    rcases toMap_mem_connectedComponent_or σ p with hσ | hσ
    · exact single_mem_singularChainsIn_of_forall_mem _
        (fun t => toMap_map_mem _ _ σ hσ t) _
    · rw [hα _ (fun t => toMap_map_mem _ _ σ hσ t), Finsupp.single_zero]
      exact Submodule.zero_mem _
  rw [singularChainsIn_eq_range_singularChainPush] at hmem
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, singularChainPush_injective 0
    (f := (ContinuousMap.id S.carrier).restrict (connectedComponent p)) Subtype.val_injective ?_,
    ?_⟩
  · refine ((singularChainBoundary_singularChainPush 1 _ z).symm.trans ?_).trans
      (map_zero (singularChainPush 0 _)).symm
    rw [hz]
    exact ClosedOrientedManifold.singularChainBoundary_capChain_cocycle (q := 1) α
      μ.isFundamentalCycle
  · exact (ClosedOrientedManifold.isPoincareDual_mk_iff α μ.isFundamentalCycle).2 <| by rw [hz]

/-- A map of the line which is constant near the ends of the unit interval is smooth when it is
repeated with period one. -/
theorem contMDiff_comp_fract {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {f : ℝ → X} {x : X}
    (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ t ≤ ε, f t = x)
    (h1 : ∀ t, 1 - ε ≤ t → f t = x) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => f (Int.fract t) := by
  intro t
  rcases eq_or_lt_of_le (Int.floor_le t) with h | h
  · refine (contMDiffAt_const (c := x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show t - min ε 1 < t by linarith [lt_min hε one_pos])
      (show t < t + min ε 1 by linarith [lt_min hε one_pos])] with s hs
    have hm := min_le_left ε 1
    have hm' := min_le_right ε 1
    rcases le_or_gt (⌊t⌋ : ℝ) s with hle | hlt
    · exact h0 _ (by
        rw [Int.fract, Int.floor_eq_iff.2 ⟨hle, by linarith [hs.2]⟩]
        linarith [hs.2])
    · exact h1 _ (by
        have e : ⌊s⌋ = ⌊t⌋ - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
        rw [Int.fract, e]
        push_cast
        linarith [hs.1])
  · have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => s - (⌊t⌋ : ℝ) :=
      (contDiff_id.sub contDiff_const).contMDiff
    refine ((hf.comp hlin) t).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h (Int.lt_floor_add_one t)] with s hs
    simp only [Function.comp_apply, Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]

/-- A class of one component is dual to the class of a loop at each point of the component. -/
theorem exists_dual_path {p x : S.carrier} (hx : x ∈ connectedComponent p)
    {a : singularCohomologyB ℤ S.carrier ℤ 1} (ha : a ∈ S.componentClasses p) :
    ∃ q : Path x x, S.IsPoincareDual (q := 1) (p := 1) a
      (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
          (Finsupp.single (Hurewicz.pathSimplex q) 1))) := by
  obtain ⟨z, hz, hd⟩ := exists_dual_cycle_component p ha
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace (connectedComponent p) := by
    rw [← isPathConnected_iff_pathConnectedSpace, ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent
  obtain ⟨g, hg⟩ := Hurewicz.loopClass_surjective
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) (⟨x, hx⟩ : connectedComponent p)
    (cycleClass ℤ (singularChainComplexB ℤ (connectedComponent p)) 1
      ((singularChainLinearEquivFinsupp ℤ (connectedComponent p) 1).symm z))
  induction g using Additive.rec with | ofMul g =>
  obtain ⟨q, hq⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hgq : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := by
    change g = FundamentalGroup.fromPath (Quotient.mk _ q)
    rw [hq]
  obtain ⟨hqz, hqc⟩ := Hurewicz.cycleClass_single_pathSimplex q
  rw [hgq] at hg
  have hpush : cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
        (singularChainPush 1 (subsetInclusion (connectedComponent p)) z)) =
      cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
          (Finsupp.single (Hurewicz.pathSimplex (q.map continuous_subtype_val)) 1)) := by
    rw [← homologyMap_cycleClass_symm _ z hz, ← hg, ← hqc,
      homologyMap_cycleClass_symm _ _ hqz, singularChainPush_single]
    rfl
  exact ⟨q.map continuous_subtype_val,
    (congrArg (S.IsPoincareDual (q := 1) (p := 1) a) hpush).mp hd⟩

/-- A dual loop inside an open set `U` is homotopic to a smooth dual loop inside `U`. -/
theorem exists_isDualLoop_of_path {U : Set S.carrier} (hU : IsOpen U) {x : S.carrier}
    (q : Path x x) (hqU : ∀ t, q t ∈ U) {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (hd : S.IsPoincareDual (q := 1) (p := 1) a
      (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
          (Finsupp.single (Hurewicz.pathSimplex q) 1)))) :
    ∃ γ, IsDualLoop S a γ ∧ range γ ⊆ U := by
  let O : TopologicalSpace.Opens S.carrier := ⟨U, hU⟩
  let x' : O := ⟨x, q.source ▸ hqU 0⟩
  let q' : Path x' x' :=
    ⟨⟨fun t => ⟨q t, hqU t⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source,
      Subtype.ext q.target⟩
  obtain ⟨f, δ, hf, ⟨ε, hε, hf0, hf1⟩, hδ, hh⟩ :=
    Manifold.exists_contMDiff_path_homotopic (I := 𝓡 2) q'
  set γ : ℝ → S.carrier := fun t => (f (Int.fract t)).1 with hγdef
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ :=
    contMDiff_comp_fract (f := fun t => (f t).1) (x := x)
      ((contMDiff_subtype_val (U := O)).comp hf) hε
      (fun t ht => congrArg Subtype.val (hf0 t ht)) fun t ht => congrArg Subtype.val (hf1 t ht)
  have hper : Function.Periodic γ 1 := fun t => by simp [hγdef, Int.fract_add_one]
  refine ⟨γ, ⟨hs, hper, hs.continuous, ?_⟩, range_subset_iff.2 fun t => (f (Int.fract t)).2⟩
  obtain ⟨-, hcl⟩ := loopHomologyClass_eq_cycleClass hs.continuous hper
  refine (congrArg (S.IsPoincareDual (q := 1) (p := 1) a) ?_).mp hd
  refine Eq.trans ?_ hcl.symm
  obtain ⟨-, hq'⟩ := Hurewicz.cycleClass_single_pathSimplex q
  obtain ⟨-, hδ'⟩ := Hurewicz.cycleClass_single_pathSimplex (δ.map continuous_subtype_val)
  have e : q'.map continuous_subtype_val = q := Path.ext rfl
  refine hq'.trans (Eq.trans ?_ (hδ'.symm.trans ?_))
  · refine congrArg (fun c => Hurewicz.loopClass _ _
      (Additive.ofMul (FundamentalGroup.fromPath c))) (Quotient.sound ?_)
    exact e ▸ (hh.map ⟨Subtype.val, continuous_subtype_val⟩).symm
  · refine congrArg (fun σ => cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
      ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (Finsupp.single σ 1)))
      (SingularSimplex.ext_toMap fun s => ?_)
    rw [Hurewicz.pathSimplex_eq_ofPath, Hurewicz.pathSimplex_eq_ofPath,
      SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    set t : unitInterval := ⟨s.1 1, SingularSimplex.coord_one_mem s⟩
    change (δ t).1 = (f (Int.fract (AffineMap.lineMap (0 : ℝ) 1 (t : ℝ)))).1
    rw [hδ, AffineMap.lineMap_apply_module]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    rcases eq_or_lt_of_le t.2.2 with e | e
    · rw [e, Int.fract_one, hf0 0 hε.le, hf1 1 (by linarith)]
    · rw [Int.fract_eq_self.2 ⟨t.2.1, e⟩]

/-- **Dual loops**: every class of one component has a smooth loop of period one dual to it. -/
theorem exists_isDualLoop (p : S.carrier) {a : singularCohomologyB ℤ S.carrier ℤ 1}
    (ha : a ∈ S.componentClasses p) : ∃ γ, IsDualLoop S a γ := by
  obtain ⟨q, hq⟩ := exists_dual_path mem_connectedComponent ha
  obtain ⟨γ, hγ, -⟩ := exists_isDualLoop_of_path isOpen_univ q (fun _ => mem_univ _) hq
  exact ⟨γ, hγ⟩

/-- A closed form has zero periods against a subgroup which is the sum of its parts in the
components exactly when all its periods on the subgroup vanish. -/
theorem IsClosedField.hasZeroPeriods_iff {θ : CovectorField S.carrier} (h : IsClosedField θ)
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hL : L = ⨆ p, L ⊓ S.componentClasses p) :
    HasZeroPeriods S θ univ L ↔ ∀ a ∈ L, h.periodMap a = 0 := by
  constructor
  · intro hz a ha
    suffices hle : L ≤ LinearMap.ker h.periodMap from hle ha
    rw [hL]
    refine iSup_le fun p => fun b hb => ?_
    obtain ⟨γ, hγ⟩ := exists_isDualLoop p hb.2
    exact LinearMap.mem_ker.2
      ((h.pathIntegral_eq_periodMap hγ).symm.trans (hz b hb.1 γ hγ (subset_univ _)))
  · intro hz a ha γ hγ _
    rw [h.pathIntegral_eq_periodMap hγ, hz a ha]

end FarTopology.ConformalBlocks

end
