/-
Finite generation for the complement of crossed families of spheres.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.ExhaustionWithin
import Canon.Lemmas.SimplyConnectedFour.Proofs.Position.FingerPositions

/-!
# The group of the complement of crossed families is finitely generated

Round each point of their cores crossed families of sphere tubes are in coordinates a plane or two
crossed planes.  In an open set with a tame end in which the complement of either union of cores
is simply connected, the fundamental group of the complement of both is therefore finitely
generated.

## Main results

* `SimplyConnectedFour.fg_fundamentalGroup_diff_cores`: the group is finitely generated.
-/

open Set Function Topology Metric HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {M : ClosedFour} {ι κ : Type*} {F : ι → SphereModel → M.carrier}
  {G : κ → SphereModel → M.carrier}

/-- A plane chart off the other surface, recentred, is a corner chart of the union. -/
private theorem exists_cornerChart {K L S : Set M.carrier} (hS : ∀ x, x ∈ S ↔ x ∈ K ∨ x ∈ L)
    {e : ℂ × ℂ → M.carrier} (he : IsPlaneChart K L e) {y : M.carrier} (hy : y ∈ K)
    (hye : y ∈ range e) : ∃ c f, IsCornerChart S c f ∧ f 0 = y := by
  obtain ⟨⟨z₁, z₂⟩, rfl⟩ := hye
  obtain rfl : z₁ = 0 := (he.mem_iff (z₁, z₂)).1 hy
  refine ⟨0, e ∘ Prod.map id (z₂ + ·), ⟨he.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.addLeft z₂).isOpenEmbedding), Or.inl rfl, fun p => ?_⟩,
    by simp [Prod.zero_eq_mk]⟩
  rw [hS]
  simp [he.mem_iff, he.notMem]

/-- **Finite generation off crossed families.**  In an open set with a tame end, where the
complement of either union of cores of crossed families is simply connected, the fundamental group
of the complement of both is finitely generated. -/
theorem fg_fundamentalGroup_diff_cores [Finite ι] [Finite κ] (hF : ∀ i, IsSphereTube M (F i))
    (hG : ∀ j, IsSphereTube M (G j))
    (hFd : Pairwise (Disjoint on fun i => sphereCore (F i)))
    (hGd : Pairwise (Disjoint on fun j => sphereCore (G j)))
    (hcr : ∀ i j, ∃ s, IsCrossed (F i) (G j) s) {O : Set M.carrier} (hO : IsOpen O)
    (hend : HasTameEnd O) (hFO : ∀ i, sphereCore (F i) ⊆ O) (hGO : ∀ j, sphereCore (G j) ⊆ O)
    (hA : IsSimplyConnected (O \ ⋃ i, sphereCore (F i)))
    (hB : IsSimplyConnected (O \ ⋃ j, sphereCore (G j)))
    (x₀ : ↥(O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ j, sphereCore (G j)))) :
    Group.FG (FundamentalGroup ↥(O \ ((⋃ i, sphereCore (F i)) ∪ ⋃ j, sphereCore (G j))) x₀) := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (closure_chartClasses_cores hF hG hFd hGd hcr hO hFO hGO hA hB rfl).1
  have hAc : IsClosed (⋃ i, sphereCore (F i)) :=
    isClosed_iUnion_of_finite fun i => (hF i).isClosed_core
  have hBc : IsClosed (⋃ j, sphereCore (G j)) :=
    isClosed_iUnion_of_finite fun j => (hG j).isClosed_core
  refine fg_fundamentalGroup_diff hO hend (hAc.union hBc).isCompact
    (union_subset (iUnion_subset hFO) (iUnion_subset hGO)) (fun y hy => ?_)
    (fun x N hN => Port.exists_isOpen_isSimplyConnected_subset (𝓡∂ 4) x N hN) x₀
  by_cases hyA : y ∈ ⋃ i, sphereCore (F i)
  · by_cases hyB : y ∈ ⋃ j, sphereCore (G j)
    · obtain ⟨e, he, -, -, -, z, rfl⟩ :=
        exists_crossChart_cores hF hG hFd hGd hcr hO hyA hyB (iUnion_subset hFO hyA)
      obtain rfl : z = 0 := Prod.ext ((he.mem_iff z).1 hyA) ((he.mem_iff' z).1 hyB)
      exact ⟨1, e, ⟨he.isOpenEmbedding, Or.inr rfl,
        fun p => by simp [he.mem_iff, he.mem_iff']⟩, rfl⟩
    · obtain ⟨e, he, -, -, -, hye⟩ :=
        exists_planeChart_cores hF hFd hBc hO hyA hyB (iUnion_subset hFO hyA)
      exact exists_cornerChart (fun _ => Iff.rfl) he hyA hye
  · have hyB := hy.resolve_left hyA
    obtain ⟨e, he, -, -, -, hye⟩ :=
      exists_planeChart_cores hG hGd hAc hO hyB hyA (iUnion_subset hGO hyB)
    exact exists_cornerChart (fun _ => or_comm) he hyB hye

end SimplyConnectedFour
