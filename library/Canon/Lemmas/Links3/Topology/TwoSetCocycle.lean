/-
Locally constant cocycles of a cover by two open sets of a simply connected space.
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cocycles on a simply connected space covered by two open sets

Let a simply connected and locally path connected space be covered by two open sets `U` and `V`, and
let `φ` be a function on `U ∩ V` with values in a group that is locally constant.  Then `φ` is the
quotient of a locally constant function on `V` by a locally constant function on `U`: they are the
two coordinates of a section of the covering space glued from `U` and `V` by `φ`.

## Main results

* `Published3.exists_eventually_eq_of_cover`
-/

open Topology Set Filter

namespace Published3

variable {Z G : Type*} [TopologicalSpace Z] [Group G] {U V : Set Z} {φ : Z → G}

/-- The covering space glued from two copies of the group over `U` and `V`. -/
private noncomputable def twoSetCore [TopologicalSpace G] [DiscreteTopology G] (hU : IsOpen U)
    (hV : IsOpen V) (h : ∀ z, z ∈ U ∨ z ∈ V) (hφ : ∀ z ∈ U, z ∈ V → ∀ᶠ w in 𝓝 z, φ w = φ z) :
    FiberBundleCore Bool Z G where
  baseSet i := bif i then V else U
  isOpen_baseSet i := by cases i; exacts [hU, hV]
  indexAt z := open Classical in if z ∈ U then false else true
  mem_baseSet_at z := by
    by_cases hz : z ∈ U
    · simp [hz]
    · simpa [hz] using (h z).resolve_left hz
  coordChange i j z g := match i, j with
    | false, true => φ z * g
    | true, false => (φ z)⁻¹ * g
    | _, _ => g
  coordChange_self i z _ g := by cases i <;> rfl
  continuousOn_coordChange i j := by
    have hc : ∀ z ∈ U, z ∈ V → ContinuousAt φ z := fun z hz hz' =>
      continuousAt_const.congr ((hφ z hz hz').mono fun _ hw => hw.symm)
    rcases i with _ | _ <;> rcases j with _ | _
    · exact continuousOn_snd
    · rintro ⟨z, g⟩ ⟨⟨hz, hz'⟩, -⟩
      exact (((hc z hz hz').comp continuousAt_fst).mul continuousAt_snd).continuousWithinAt
    · rintro ⟨z, g⟩ ⟨⟨hz', hz⟩, -⟩
      exact (((hc z hz hz').comp continuousAt_fst).inv.mul continuousAt_snd).continuousWithinAt
    · exact continuousOn_snd
  coordChange_comp i j k z _ g := by
    rcases i with _ | _ <;> rcases j with _ | _ <;> rcases k with _ | _ <;> simp

/-- **Locally constant cocycles on a simply connected space.**  If a simply connected and locally
path connected space is covered by the open sets `U` and `V`, then every function `φ` with values in
a group that is locally constant on `U ∩ V` is `b * a⁻¹` there, with functions `a` and `b` that are
locally constant on `U` and on `V`. -/
theorem exists_eventually_eq_of_cover [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
    (hU : IsOpen U) (hV : IsOpen V) (h : ∀ z, z ∈ U ∨ z ∈ V)
    (hφ : ∀ z ∈ U, z ∈ V → ∀ᶠ w in 𝓝 z, φ w = φ z) :
    ∃ a b : Z → G, (∀ z ∈ U, ∀ᶠ w in 𝓝 z, a w = a z) ∧ (∀ z ∈ V, ∀ᶠ w in 𝓝 z, b w = b z) ∧
      ∀ z ∈ U, z ∈ V → b z = φ z * a z := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let B := twoSetCore hU hV h hφ
  have hcov : IsCoveringMap B.proj := FiberBundle.isCoveringMap
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id Z) z₀
    ⟨z₀, (1 : G)⟩ rfl
  have hs' : ∀ z, (s z).1 = z := fun z => congrFun hs z
  have key : ∀ i, ∀ z ∈ B.baseSet i,
      ∀ᶠ w in 𝓝 z, (B.localTriv i (s w)).2 = (B.localTriv i (s z)).2 := by
    intro i z hz
    have hz' : (s z).1 ∈ B.baseSet i := by rwa [hs']
    have h1 : ContinuousAt (B.localTriv i) (s z) := (B.localTriv i).continuousOn.continuousAt
      ((B.localTriv i).open_source.mem_nhds ((B.localTriv i).mem_source.2 hz'))
    exact (continuousAt_snd.comp (h1.comp s.continuous.continuousAt)).eventually
      (IsOpen.mem_nhds (isOpen_discrete {(B.localTriv i (s z)).2}) rfl)
  refine ⟨fun z => (B.localTriv false (s z)).2, fun z => (B.localTriv true (s z)).2, key false,
    key true, fun z hz hz' => ?_⟩
  rw [← hs' z] at hz hz'
  have h2 := B.coordChange_comp (B.indexAt (s z).1) false true (s z).1
    ⟨⟨B.mem_baseSet_at _, hz⟩, hz'⟩ (s z).2
  exact h2.symm.trans (congrArg (φ · * _) (hs' z))

end Published3
