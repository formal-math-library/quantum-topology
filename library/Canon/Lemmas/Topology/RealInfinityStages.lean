import Canon.Topology.CWComplex.Classical.Basic

/-!
# The topology of `ℝ^∞` through its stages

* `RealInfinity.isOpen_iff_stageTopology`, `RealInfinity.continuous_stage_val`: its consequences.
* `RealInfinity.topologicalSpace_eq`: the topology of `RealInfinity` is the direct limit topology of
  its stages `RealInfinity.stage k`.
-/

open Set Topology

namespace RealInfinity

/-- The topology of `ℝ^∞` is the direct limit topology of its stages. -/
theorem topologicalSpace_eq :
    (inferInstance : TopologicalSpace RealInfinity) =
      Topology.directLimitTopology stage stageTopology := by
  show (⨆ k, TopologicalSpace.coinduced (RealInfty.incl k) inferInstance) =
    ⨆ k, TopologicalSpace.coinduced ((↑) : stage k → RealInfinity) (stageTopology k)
  refine iSup_congr fun k => ?_
  let e : (Fin k → ℝ) → stage k := fun x =>
    ⟨RealInfty.incl k x, fun i hi => Finsupp.extendByZero_apply_of_le k x hi⟩
  let r : stage k → (Fin k → ℝ) := fun x i => (x : RealInfinity) i
  have he : Continuous[_, stageTopology k] e := continuous_induced_rng.2 <|
    continuous_pi fun i => by
      show Continuous fun x => RealInfty.incl k x i
      by_cases hi : i < k
      · exact (continuous_apply (⟨i, hi⟩ : Fin k)).congr fun x =>
          (Finsupp.extendByZero_apply k x ⟨i, hi⟩).symm
      · exact continuous_const.congr fun x =>
          (Finsupp.extendByZero_apply_of_le k x (not_lt.1 hi)).symm
  have hr : Continuous[stageTopology k, _] r := by
    let _ := stageTopology k
    exact continuous_pi fun i => (_root_.continuous_apply (i : ℕ)).comp continuous_induced_dom
  have her : ∀ x, e (r x) = x := fun x => Subtype.ext (Finsupp.ext fun i => by
    by_cases hi : i < k
    · exact Finsupp.extendByZero_apply k _ ⟨i, hi⟩
    · exact (Finsupp.extendByZero_apply_of_le k _ (not_lt.1 hi)).trans (x.2 i (not_lt.1 hi)).symm)
  have h : TopologicalSpace.coinduced e inferInstance = stageTopology k := by
    refine le_antisymm (continuous_iff_coinduced_le.1 he)
      (TopologicalSpace.le_def.2 fun U hU => ?_)
    have hU' : U = r ⁻¹' (e ⁻¹' U) := by
      ext x
      simp only [Set.mem_preimage, her]
    rw [hU']
    exact (@continuous_def _ _ (stageTopology k) _ r).1 hr _ (isOpen_coinduced.1 hU)
  rw [← h, coinduced_compose]
  rfl

/-- A set in `ℝ^∞` is open exactly when its trace on every stage is open. -/
theorem isOpen_iff_stageTopology (U : Set RealInfinity) :
    IsOpen U ↔ ∀ k, IsOpen[stageTopology k] ((↑) ⁻¹' U : Set (stage k)) := by
  show IsOpen[(inferInstance : TopologicalSpace RealInfinity)] U ↔ _
  rw [topologicalSpace_eq, Topology.directLimitTopology, isOpen_iSup_iff]
  simp only [isOpen_coinduced]

/-- The inclusion of each stage in `ℝ^∞` is continuous. -/
theorem continuous_stage_val (k : ℕ) :
    Continuous[stageTopology k, _] ((↑) : stage k → RealInfinity) :=
  (@continuous_def _ _ (stageTopology k) _ _).2 fun U hU => (isOpen_iff_stageTopology U).1 hU k

end RealInfinity
