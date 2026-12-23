/-
Continuity of a map patched along charts with disjoint sources.
-/
import Canon.Lemmas.Logic.PartialEquivPatch
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.ContinuousOn

/-!
# Patching a space along charts with disjoint sources

The map `PartialEquiv.patch ψ J` of a space `X`, which acts as `J i` in the chart `ψ i` and is
the identity outside the sources of the charts, is continuous when the charts are finitely many,
with open sources, continuous with continuous inverses, the maps `J i` are continuous on the
targets, and each `J i` does nothing outside a closed subset `C i` of `X` contained in the
source of `ψ i`.  For homeomorphisms `J i` it is a homeomorphism of `X`
(`PartialEquiv.patchHomeomorph`).
-/

open Set Topology

namespace PartialEquiv

variable {ι X P : Type*} [TopologicalSpace X] [TopologicalSpace P] [Finite ι]
  {ψ : ι → PartialEquiv X P}

/-- The patched map is continuous, when each `J i` is continuous on the target of `ψ i` and does
nothing outside a closed set contained in the source of `ψ i`. -/
theorem continuous_patch (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j)
    (hopen : ∀ i, IsOpen (ψ i).source) (hc : ∀ i, ContinuousOn (ψ i) (ψ i).source)
    (hcs : ∀ i, ContinuousOn (ψ i).symm (ψ i).target) {J : ι → P → P}
    (hJc : ∀ i, ContinuousOn (J i) (ψ i).target)
    (hJ : ∀ i p, p ∈ (ψ i).target → J i p ∈ (ψ i).target) {C : ι → Set X}
    (hC : ∀ i, IsClosed (C i)) (hCs : ∀ i, C i ⊆ (ψ i).source)
    (hJC : ∀ i, ∀ x ∈ (ψ i).source, x ∉ C i → J i (ψ i x) = ψ i x) :
    Continuous (patch ψ J) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hex : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hex
    have h1 : ContinuousOn (fun y => (ψ i).symm (J i (ψ i y))) (ψ i).source :=
      (hcs i).comp ((hJc i).comp (hc i) fun y hy => (ψ i).map_source hy)
        fun y hy => hJ i _ ((ψ i).map_source hy)
    refine ((h1 x hi).continuousAt ((hopen i).mem_nhds hi)).congr ?_
    filter_upwards [(hopen i).mem_nhds hi] with y hy
    exact (patch_of_mem hψ J hy).symm
  · push Not at hex
    have hW : IsOpen {y | ∀ i, y ∉ C i} := by
      have : {y | ∀ i, y ∉ C i} = ⋂ i, (C i)ᶜ := by
        ext y
        simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => (hC i).isOpen_compl
    refine continuousAt_id.congr ?_
    filter_upwards [hW.mem_nhds fun i hxi => hex i (hCs i hxi)] with y hy
    exact (patch_eq_self hψ hJC hy).symm

/-- The homeomorphism of `X` which acts in each chart `ψ i` of a finite family of charts with
pairwise disjoint open sources as the homeomorphism `J i` of the model, which preserves the
target of `ψ i` and does nothing outside a closed set `C i` contained in the source of `ψ i`. -/
noncomputable def patchHomeomorph (ψ : ι → PartialEquiv X P)
    (hψ : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j)
    (hopen : ∀ i, IsOpen (ψ i).source) (hc : ∀ i, ContinuousOn (ψ i) (ψ i).source)
    (hcs : ∀ i, ContinuousOn (ψ i).symm (ψ i).target) (J : ι → P ≃ₜ P)
    (hJ : ∀ i p, J i p ∈ (ψ i).target ↔ p ∈ (ψ i).target) (C : ι → Set X)
    (hC : ∀ i, IsClosed (C i)) (hCs : ∀ i, C i ⊆ (ψ i).source)
    (hJC : ∀ i, ∀ x ∈ (ψ i).source, x ∉ C i → J i (ψ i x) = ψ i x) : X ≃ₜ X where
  toEquiv := patchEquiv ψ hψ (fun i => (J i).toEquiv) hJ
  continuous_toFun := continuous_patch hψ hopen hc hcs
    (fun i => (J i).continuous.continuousOn) (fun i p hp => (hJ i p).2 hp) hC hCs hJC
  continuous_invFun := continuous_patch hψ hopen hc hcs
    (fun i => (J i).symm.continuous.continuousOn)
    (fun i p hp => (hJ i _).1 (by rwa [Homeomorph.apply_symm_apply])) hC hCs
    fun i x hx hxC => (J i).symm_apply_eq.2 (hJC i x hx hxC).symm

end PartialEquiv
