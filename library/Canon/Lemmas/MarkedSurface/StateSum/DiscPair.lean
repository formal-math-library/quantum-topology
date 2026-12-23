/-
Two discs of a surface with a common boundary circle meet only in it, or are equal.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.DiskOpen
import Canon.Lemmas.MarkedSurface.Numbering.Hom
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# Two discs with a common boundary circle

Let `B₁` and `B₂` be closed discs of a surface with the same boundary circle `C`, in the sense of
`MarkedSurface.IsDisk`.  The open discs `B₁ \ C` and `B₂ \ C` are open subsets of the surface
(invariance of domain), each is connected, and each is closed in the complement of `C`.  So if
they meet they are equal, and otherwise the two discs have no common point outside of `C`
(`MarkedSurface.IsDisk.inter_eq_circle_of_ne`).  This is the first step in showing that two
different discs with a common boundary circle form a sphere.
-/

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- If the open discs of two closed discs of a surface with a common boundary circle meet, then
the first open disc lies in the second. -/
private theorem IsDisk.diff_subset_diff_of_nonempty (hSM : IsMarkedSurface I S M)
    {B₁ B₂ C : Set S} (h₁ : IsDisk B₁ C) (h₂ : IsDisk B₂ C)
    (h : ((B₁ \ C) ∩ (B₂ \ C)).Nonempty) : B₁ \ C ⊆ B₂ \ C := by
  have hsub : B₁ \ C ⊆ B₂ \ C ∪ B₂ᶜ := fun x hx => by
    by_cases hx₂ : x ∈ B₂
    · exact Or.inl ⟨hx₂, hx.2⟩
    · exact Or.inr hx₂
  rcases (isPreconnected_isDisk_diff h₁).subset_or_subset
    (h₂.isOpen_diff_of_isMarkedSurface hSM) h₂.isClosed_disc.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' hx.1) hsub with h' | h'
  · exact h'
  · obtain ⟨x, hx₁, hx₂⟩ := h
    exact (h' hx₁ hx₂.1).elim

/-- **Two different discs with a common boundary circle meet only in it.**  If two different
closed discs of a surface have the same boundary circle, then the circle is their
intersection. -/
theorem IsDisk.inter_eq_circle_of_ne (hSM : IsMarkedSurface I S M) {B₁ B₂ C : Set S}
    (h₁ : IsDisk B₁ C) (h₂ : IsDisk B₂ C) (hne : B₁ ≠ B₂) : B₁ ∩ B₂ = C := by
  have hC₁ : C ⊆ B₁ := h₁.boundary_subset
  have hC₂ : C ⊆ B₂ := h₂.boundary_subset
  refine Subset.antisymm (fun x hx => ?_) (subset_inter hC₁ hC₂)
  by_contra hxC
  have hmeet : ((B₁ \ C) ∩ (B₂ \ C)).Nonempty := ⟨x, ⟨hx.1, hxC⟩, ⟨hx.2, hxC⟩⟩
  have h12 := h₁.diff_subset_diff_of_nonempty hSM h₂ hmeet
  have h21 := h₂.diff_subset_diff_of_nonempty hSM h₁ (by rwa [inter_comm])
  refine hne (Subset.antisymm (fun y hy => ?_) fun y hy => ?_)
  · by_cases hyC : y ∈ C
    · exact hC₂ hyC
    · exact (h12 ⟨hy, hyC⟩).1
  · by_cases hyC : y ∈ C
    · exact hC₁ hyC
    · exact (h21 ⟨hy, hyC⟩).1

end MarkedSurface
