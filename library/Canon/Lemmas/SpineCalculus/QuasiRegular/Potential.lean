/-
Cocycles modulo two on a simply connected space.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Data.ZMod.Basic

/-!
# Cocycles modulo two on a simply connected space

A cocycle modulo two of an open cover, locally constant on each overlap, is a coboundary on a
simply connected space: the double covering that it defines has a section. Space without a point
is simply connected, so this applies there.

## Main results

* `SpineCalculus.exists_potential`: the cocycle is a coboundary.
* `SpineCalculus.simplyConnectedSpace_compl_origin`: space without the origin.
-/

open Set Filter Topology Metric

namespace SpineCalculus

/-- Space without the origin is simply connected. -/
theorem simplyConnectedSpace_compl_origin :
    SimplyConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ContractibleSpace (Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, mem_Ioi.2 one_pos⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ)) :=
    SimplyConnectedSpace.prod
  exact (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).toHomotopyEquiv.simplyConnectedSpace

variable {A V : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]

/-- On a simply connected space a locally constant cocycle modulo two of an open cover is the
coboundary of locally constant functions. -/
theorem exists_potential {U : V → Set A} (hU : ∀ i, IsOpen (U i)) (hcover : ∀ a, ∃ i, a ∈ U i)
    {g : V → V → A → ZMod 2}
    (hg : ∀ i j, ∀ a ∈ U i ∩ U j, ∀ᶠ b in 𝓝 a, g i j b = g i j a)
    (hcoc : ∀ i j l, ∀ a ∈ U i ∩ U j ∩ U l, g i l a = g i j a + g j l a) :
    ∃ s : V → A → ZMod 2, (∀ i, ∀ a ∈ U i, ∀ᶠ b in 𝓝 a, s i b = s i a) ∧
      ∀ i j, ∀ a ∈ U i ∩ U j, s i a = s j a + g i j a := by
  classical
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hself : ∀ i, ∀ a ∈ U i, g i i a = 0 := fun i a ha => by
    simpa using hcoc i i i a ⟨⟨ha, ha⟩, ha⟩
  let Z : FiberBundleCore V A (ZMod 2) :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := fun a => (hcover a).choose
      mem_baseSet_at := fun a => (hcover a).choose_spec
      coordChange := fun i j a v => v + g i j a
      coordChange_self := fun i a ha v => by simp [hself i a ha]
      continuousOn_coordChange := fun i j p hp => by
        refine (ContinuousAt.continuousWithinAt ?_)
        have h : (fun q : A × ZMod 2 => q.2 + g i j q.1) =ᶠ[𝓝 p] fun q => q.2 + g i j p.1 :=
          (continuous_fst.continuousAt.eventually (hg i j p.1 hp.1)).mono fun q hq => by
            simp only [hq]
        exact ((continuous_of_discreteTopology (f := fun v : ZMod 2 => v + g i j p.1)).comp
          continuous_snd).continuousAt.congr h.symm
      coordChange_comp := fun i j l a ha v => by
        rw [hcoc i j l a ha, add_assoc] }
  have hcov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap (F := ZMod 2) (E := Z.Fiber)
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (.id A) a₀
    ⟨a₀, (0 : ZMod 2)⟩ rfl
  have hFa : ∀ a, (F a).1 = a := fun a => congrFun hF a
  refine ⟨fun i a => (Z.localTriv i (F a)).2, fun i a ha => ?_, fun i j a ha => ?_⟩
  · have hs : F a ∈ (Z.localTriv i).source := by
      rw [(Z.localTriv i).source_eq]
      exact show (F a).1 ∈ U i by rw [hFa]; exact ha
    have hc : ContinuousAt (fun b => (Z.localTriv i (F b)).2) a :=
      continuous_snd.continuousAt.comp
        (((Z.localTriv i).continuousOn.continuousAt
          ((Z.localTriv i).open_source.mem_nhds hs)).comp F.continuous.continuousAt)
    exact hc.eventually (isOpen_discrete {(Z.localTriv i (F a)).2} |>.mem_nhds rfl)
  · have hk : (F a).1 ∈ U (Z.indexAt (F a).1) := Z.mem_baseSet_at _
    have h := hcoc (Z.indexAt (F a).1) i j (F a).1
      ⟨⟨hk, (hFa a).symm ▸ ha.1⟩, (hFa a).symm ▸ ha.2⟩
    have key : ∀ x y z : ZMod 2, x + y = x + (y + z) + z := by decide
    simp only [FiberBundleCore.localTriv_apply, Z]
    rw [h, hFa]
    exact key _ _ _

end SpineCalculus
