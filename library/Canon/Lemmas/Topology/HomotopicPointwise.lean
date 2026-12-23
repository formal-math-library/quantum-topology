import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Connected.PathConnected

/-!
# Homotopic maps into a topological group

The homotopy relation between maps into a topological monoid is compatible with their pointwise
products, and, for a topological group, with pointwise inverses and integer powers.

## Main results

* `ContinuousMap.Homotopic.mul`, `ContinuousMap.Homotopic.inv`, `ContinuousMap.Homotopic.zpow`.
* `ContinuousMap.homotopic_const_one`: constant maps into a path-connected monoid are homotopic
  to `1`.
-/

namespace ContinuousMap

variable {X M G : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace G]

section Monoid

variable [Monoid M] [ContinuousMul M]

/-- The pointwise products of homotopic maps into a topological monoid are homotopic. -/
theorem Homotopic.mul {f f' g g' : C(X, M)} (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (f * g).Homotopic (f' * g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨{ toContinuousMap := F.toContinuousMap * G.toContinuousMap
           map_zero_left := fun x => congrArg₂ (· * ·) (F.apply_zero x) (G.apply_zero x)
           map_one_left := fun x => congrArg₂ (· * ·) (F.apply_one x) (G.apply_one x) }⟩

/-- The pointwise powers of homotopic maps into a topological monoid are homotopic. -/
theorem Homotopic.pow {f f' : C(X, M)} (hf : f.Homotopic f') : ∀ n : ℕ,
    (f ^ n).Homotopic (f' ^ n)
  | 0 => by rw [pow_zero, pow_zero]
  | n + 1 => by rw [pow_succ, pow_succ]; exact (Homotopic.pow hf n).mul hf

omit [ContinuousMul M] in
/-- A constant map into a path-connected monoid is homotopic to the constant map `1`. -/
theorem homotopic_const_one [PathConnectedSpace M] (m : M) :
    (ContinuousMap.const X m).Homotopic 1 := by
  let γ := PathConnectedSpace.somePath m (1 : M)
  exact ⟨{ toFun := fun p => γ p.1
           continuous_toFun := γ.continuous.comp continuous_fst
           map_zero_left := fun _ => γ.source
           map_one_left := fun _ => γ.target }⟩

end Monoid

variable [Group G] [IsTopologicalGroup G]

/-- The pointwise inverses of homotopic maps into a topological group are homotopic. -/
theorem Homotopic.inv {f f' : C(X, G)} (hf : f.Homotopic f') : (f⁻¹).Homotopic (f'⁻¹) := by
  obtain ⟨F⟩ := hf
  exact ⟨{ toContinuousMap := F.toContinuousMap⁻¹
           map_zero_left := fun x => congrArg (·⁻¹) (F.apply_zero x)
           map_one_left := fun x => congrArg (·⁻¹) (F.apply_one x) }⟩

/-- The pointwise integer powers of homotopic maps into a topological group are homotopic. -/
theorem Homotopic.zpow {f f' : C(X, G)} (hf : f.Homotopic f') : ∀ n : ℤ,
    (f ^ n).Homotopic (f' ^ n)
  | .ofNat n => by simpa using hf.pow n
  | .negSucc n => by simpa using (hf.pow (n + 1)).inv

end ContinuousMap
