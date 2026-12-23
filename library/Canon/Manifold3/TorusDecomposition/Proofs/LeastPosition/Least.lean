import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Transport
import Canon.Manifold3.TorusDecomposition.Proofs.Move

/-!
# A position with the fewest circles

Among the moved copies of one union of tori that are transverse to another there is one with the
fewest circles.  It has no filled pinch: the move across the region would leave fewer circles.

* `NormalSurfaces.TorusUniqueness.exists_isLeastPosition`: such a position exists.
* `NormalSurfaces.TorusUniqueness.IsLeastPosition.false_of_filling`: it has no filled pinch.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff
open Manifold3 (IsTorusDecomposition)

namespace NormalSurfaces.TorusUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A moved copy `B` of `B₀` transverse to `S` that meets it in the fewest circles. -/
def IsLeastPosition (S B₀ B : Set M) : Prop :=
  IsMovedTo univ B₀ B ∧ IsTransverse S B ∧ ∀ B', IsMovedTo univ B₀ B' → IsTransverse S B' →
    (Canon.circlesIn (S ∩ B)).ncard ≤ (Canon.circlesIn (S ∩ B')).ncard

variable [IsManifold (𝓡∂ 3) ∞ M]

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M] {𝒯 𝒯' 𝒮 : Set (Set M)}

/-- A position with the fewest circles exists, and it is a decomposition. -/
theorem exists_isLeastPosition (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯') :
    ∃ 𝒮, IsTorusDecomposition (𝓡∂ 3) 𝒮 ∧ IsLeastPosition (⋃₀ 𝒯) (⋃₀ 𝒯') (⋃₀ 𝒮) := by
  classical
  obtain ⟨B, hB, hBt⟩ := exists_isMovedTo_isTransverse h h'
  have hex : ∃ n, ∃ B, IsMovedTo univ (⋃₀ 𝒯') B ∧ IsTransverse (⋃₀ 𝒯) B ∧
      (Canon.circlesIn (⋃₀ 𝒯 ∩ B)).ncard = n := ⟨_, B, hB, hBt, rfl⟩
  obtain ⟨B, hB, hBt, hn⟩ := Nat.find_spec hex
  obtain ⟨𝒮, h𝒮, rfl⟩ := hB.exists_isTorusDecomposition h'
  exact ⟨𝒮, h𝒮, hB, hBt, fun B' hB' hB't => hn ▸ Nat.find_min' hex ⟨B', hB', hB't, rfl⟩⟩

/-- The circles that are left outside a region that holds a common point are fewer. -/
theorem ncard_circlesIn_lt {S B A W : Set M} (ht : IsTransverse S B) (hA : A = (S ∩ B) \ W)
    {p : M} (hp : p ∈ S ∩ B) (hpW : p ∈ W) :
    (Canon.circlesIn A).ncard < (Canon.circlesIn (S ∩ B)).ncard := by
  subst hA
  refine ncard_lt_ncard ⟨fun c ⟨γ, h1, h2, h3⟩ => ⟨γ, h1, h2, h3.trans sdiff_subset⟩, fun h => ?_⟩
    ht.finite_circlesIn
  obtain ⟨γ, hγ, hpγ, hsub⟩ := ht.exists_crossing.2 p hp
  obtain ⟨-, -, -, h3⟩ := h (show range γ ∈ Canon.circlesIn (S ∩ B) from ⟨γ, hγ, rfl, hsub⟩)
  exact (h3 hpγ).2 hpW

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M] in
/-- A rim point of a filled pinch is a common point in the region. -/
theorem exists_mem_inter_image_region {S B O : Set M} {C : Canon.Crossing S B O} {P : C.Pinch}
    {f : ↥(S ∩ O) × ℝ → M} (hf : P.IsFilling f) (hrim : P.rim.Nonempty) :
    ∃ p ∈ S ∩ B, p ∈ f '' P.region := by
  obtain ⟨p, hp⟩ := hrim
  have hy : C.crossLeft (p, ⟨0, by simp⟩) ∈ P.part :=
    (P.mem_part_iff p hp _ (by simpa using P.width_pos)).2 le_rfl
  exact ⟨p, p.2.1, ⟨(C.crossLeft (p, ⟨0, by simp⟩), 0), ⟨le_rfl, (P.depth_nonneg_iff _).2 hy⟩,
    (hf.apply_zero _ hy).trans (C.crossLeft_zero p)⟩⟩

/-- There is no filled pinch whose region holds a common point and meets the moving set in pairs
of the part only. -/
theorem IsLeastPosition.false_of_filling_of_mem {S B₀ : Set M}
    (hl : IsLeastPosition S B₀ (⋃₀ 𝒮)) (h𝒮 : IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {C : Canon.Crossing S (⋃₀ 𝒮) (Canon.manifoldInterior 3 M)} {P : C.Pinch}
    {f : ↥(S ∩ Canon.manifoldInterior 3 M) × ℝ → M} (hf : P.IsFilling f)
    (hconn : IsPreconnected ((fun y => (P.pair y : M)) '' P.part))
    (hmeet : f '' P.region ∩ ⋃₀ 𝒮 ⊆ (fun y => (P.pair y : M)) '' P.part)
    {p : M} (hp : p ∈ S ∩ ⋃₀ 𝒮) (hpW : p ∈ f '' P.region) : False := by
  obtain ⟨hmov, ht, hmin⟩ := hl
  obtain ⟨B', hB', hSB', hloc⟩ := exists_isMovedTo_of_filling h𝒮 ht P hf hconn
    (eq_depth_of_image_inter_subset hf hmeet)
  obtain ⟨𝒮', h𝒮', rfl⟩ := hB'.exists_isTorusDecomposition h𝒮
  exact (ncard_circlesIn_lt ht hSB' hp hpW).not_ge
    (hmin _ (hmov.trans hB') (ht.of_eventuallyEq h𝒮' hloc))

/-- **No filled pinch.** -/
theorem IsLeastPosition.false_of_filling {S B₀ : Set M} (hl : IsLeastPosition S B₀ (⋃₀ 𝒮))
    (h𝒮 : IsTorusDecomposition (𝓡∂ 3) 𝒮)
    {C : Canon.Crossing S (⋃₀ 𝒮) (Canon.manifoldInterior 3 M)} {P : C.Pinch}
    {f : ↥(S ∩ Canon.manifoldInterior 3 M) × ℝ → M} (hf : P.IsFilling f) (hrim : P.rim.Nonempty)
    (hconn : IsPreconnected ((fun y => (P.pair y : M)) '' P.part))
    (hmeet : f '' P.region ∩ ⋃₀ 𝒮 ⊆ (fun y => (P.pair y : M)) '' P.part) : False :=
  let ⟨_, hp, hpW⟩ := exists_mem_inter_image_region hf hrim
  hl.false_of_filling_of_mem h𝒮 hf hconn hmeet hp hpW

end NormalSurfaces.TorusUniqueness
