/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Locally constant cocycles of an open cover of a simply connected space

A family of locally constant functions on the overlaps of an open cover that satisfies the cocycle
identity wherever three members of the cover meet is a difference of locally constant functions when
the space is simply connected and locally path connected: it glues a covering of the space, and this
covering has a section.

## Main results

* `exists_locallyConstant_sub_eq_of_locallyConstant_cocycle`: locally constant cocycles.
* `exists_locallyConstant_sub_eq_of_cocycle`: constants on the overlaps.
-/

open Set Filter Topology

variable {Q : Type*} [TopologicalSpace Q] [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

/-- On a simply connected, locally path connected space, a locally constant cocycle `c` of an open
cover is a difference of locally constant functions on the members of the cover. -/
theorem exists_locallyConstant_sub_eq_of_locallyConstant_cocycle {ι G : Type*} [AddCommGroup G]
    (U : ι → Set Q) (hU : ∀ i, IsOpen (U i)) (hcov : ∀ q, ∃ i, q ∈ U i) (c : ι → ι → Q → G)
    (hloc : ∀ i j, ∀ q ∈ U i ∩ U j, ∀ᶠ y in 𝓝 q, c i j y = c i j q)
    (hc : ∀ i j k, ∀ q ∈ U i ∩ U j ∩ U k, c i j q + c j k q = c i k q) :
    ∃ h : ι → Q → G, (∀ i, ∀ q ∈ U i, ∀ᶠ y in 𝓝 q, h i y = h i q) ∧
      ∀ i j, ∀ q ∈ U i ∩ U j, h i q + c i j q = h j q := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hself : ∀ i, ∀ q ∈ U i, c i i q = 0 := fun i q hq =>
    add_eq_left.mp (hc i i i q ⟨⟨hq, hq⟩, hq⟩)
  choose idx hidx using hcov
  let Z : FiberBundleCore ι Q G :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun i j q a => a + c i j q
      coordChange_self := fun i q hq a => by simp [hself i q hq]
      continuousOn_coordChange := fun i j => by
        refine continuous_of_discreteTopology (f := fun r : G × G => r.1 + r.2)
          |>.comp_continuousOn (continuousOn_snd.prodMk fun p hp => ?_)
        exact ((continuousAt_const.congr ((hloc i j p.1 hp.1).mono fun y hy => hy.symm)).comp
          (f := Prod.fst) continuousAt_fst).continuousWithinAt
      coordChange_comp := fun i j k q hq a => by rw [add_assoc, hc i j k q hq] }
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨fun _ _ => 0, fun _ q => isEmptyElim q, fun _ _ q => isEmptyElim q⟩
  obtain ⟨q₀⟩ := hQ
  have hcover : IsCoveringMap (Bundle.TotalSpace.proj : Z.TotalSpace → Q) :=
    FiberBundle.isCoveringMap (F := G) (E := Z.Fiber)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcover.existsUnique_continuousMap_lifts (ContinuousMap.id Q) q₀
    (⟨q₀, (0 : G)⟩ : Z.TotalSpace) rfl
  have hproj : ∀ q, (s q).proj = q := fun q => congrFun hs q
  refine ⟨fun i q => (Z.localTriv i (s q)).2, fun i q hq => ?_, fun i j q hq => ?_⟩
  · have hsrc : s q ∈ (Z.localTriv i).source := by
      rw [FiberBundleCore.mem_localTriv_source, hproj]
      exact hq
    have hcont : ContinuousAt (fun y => (Z.localTriv i (s y)).2) q :=
      (continuous_snd.continuousAt.comp
        ((Z.localTriv i).toOpenPartialHomeomorph.continuousAt hsrc)).comp s.continuous.continuousAt
    exact hcont.eventually (f := fun y => (Z.localTriv i (s y)).2)
      ((isOpen_discrete {(Z.localTriv i (s q)).2}).mem_nhds rfl)
  · let a : G := (s q).2
    show a + c (idx (s q).1) i (s q).1 + c i j q = a + c (idx (s q).1) j (s q).1
    rw [add_assoc, ← hc _ i j (s q).1, hproj]
    rw [hproj]
    exact ⟨⟨hidx q, hq.1⟩, hq.2⟩

/-- On a simply connected, locally path connected space, constants `c i j` attached to the overlaps
of an open cover and additive on triple overlaps are differences of locally constant functions on
the members of the cover. -/
theorem exists_locallyConstant_sub_eq_of_cocycle {ι G : Type*} [AddCommGroup G] (U : ι → Set Q)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ q, ∃ i, q ∈ U i) (c : ι → ι → G)
    (hc : ∀ i j k, ∀ q ∈ U i ∩ U j ∩ U k, c i j + c j k = c i k) :
    ∃ h : ι → Q → G, (∀ i, ∀ q ∈ U i, ∀ᶠ y in 𝓝 q, h i y = h i q) ∧
      ∀ i j, ∀ q ∈ U i ∩ U j, h i q + c i j = h j q :=
  exists_locallyConstant_sub_eq_of_locallyConstant_cocycle U hU hcov (fun i j _ => c i j)
    (fun _ _ _ _ => .of_forall fun _ => rfl) hc
