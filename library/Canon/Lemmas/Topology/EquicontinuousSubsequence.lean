/-
Subsequences of equicontinuous sequences of maps.
-/
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Subsequences of equicontinuous sequences

The theorem of Arzelà and Ascoli for a sequence of maps from a space which is the union of countably
many compact sets: a subsequence converges locally uniformly.

## Main result

* `Equicontinuous.exists_subseq_tendstoLocallyUniformly`
-/

open Set Filter Topology Uniformity

/-- **Subsequences of equicontinuous sequences**: if the values at each point lie in a compact set,
a subsequence converges locally uniformly. -/
theorem Equicontinuous.exists_subseq_tendstoLocallyUniformly {Z X : Type*} [TopologicalSpace Z]
    [WeaklyLocallyCompactSpace Z] [SigmaCompactSpace Z] [UniformSpace X] [T2Space X]
    [IsCountablyGenerated (𝓤 X)] {f : ℕ → Z → X} (hf : Equicontinuous f)
    (hQ : ∀ z, ∃ Q, IsCompact Q ∧ ∀ n, f n z ∈ Q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Z → X, Continuous g ∧
      TendstoLocallyUniformly (fun n => f (φ n)) g atTop := by
  choose Q hQ hfQ using hQ
  have hS : IsCompact (closure (range f)) := (isCompact_univ_pi hQ).closure_of_subset (by
    rintro _ ⟨n, rfl⟩ z -
    exact hfQ z n)
  have heq := (equicontinuous_iff_range.1 hf).closure
  have hA : IsCompact {w : C(Z, X) | ⇑w ∈ closure (range f)} := by
    refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ fun z U hU => ?_
    · convert hS
      ext w
      refine ⟨?_, fun hw => ⟨⟨w, heq.continuous ⟨w, hw⟩⟩, hw, rfl⟩⟩
      rintro ⟨w, hw, rfl⟩
      exact hw
    · filter_upwards [heq z U hU] with y hy w using hy ⟨_, w.2⟩
  obtain ⟨g, -, φ, hφ, hg⟩ := hA.tendsto_subseq (x := fun n => ⟨f n, hf.continuous n⟩)
    fun n => subset_closure (mem_range_self n)
  exact ⟨φ, hφ, g, g.continuous, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hg⟩
