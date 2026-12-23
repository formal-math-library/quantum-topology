import Canon.Published3.PointConfiguration.Flip

/-!
# Flips and labels

A configuration of points with different labels may be labelled by its own points.  This changes
neither the circuits nor the flips.

## Main results

* `Published3.Links.FlipLabels.isCircuit_image_iff`: circuits of points.
* `Published3.Links.FlipLabels.isFlip_image_iff`: flips between triangulations by points.
-/

open Set Function

namespace Published3.Links.FlipLabels

variable {J E : Type*} [AddCommGroup E] [Module ℝ E] {p : J → E} {P N : Set J} {T T' : Set (Set J)}

/-- **Circuits** of points with different labels. -/
theorem isCircuit_image_iff (hp : Injective p) :
    PointConfiguration.IsCircuit (id : E → E) (p '' P) (p '' N) ↔
      PointConfiguration.IsCircuit p P N := by
  have hind (x : J) : (AffineIndependent ℝ fun y : ↥((p '' P ∪ p '' N) \ {p x}) => id (y : E)) ↔
      AffineIndependent ℝ fun y : ↥((P ∪ N) \ {x}) => p y := by
    rw [← image_union, ← image_singleton, ← image_sdiff hp]
    exact (affineIndependent_equiv (Equiv.Set.image p ((P ∪ N) \ {x}) hp)).symm
  constructor
  · intro H
    refine ⟨(disjoint_image_iff hp).1 H.disjoint, ?_, fun x hx => (hind x).1
      (H.affineIndependent _ (image_union p P N ▸ mem_image_of_mem p hx))⟩
    simpa using H.nonempty_inter
  · intro H
    refine ⟨(disjoint_image_iff hp).2 H.disjoint, by simpa using H.nonempty_inter, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (image_union p P N).symm ▸ hy
    exact (hind x).2 (H.affineIndependent x hx)

/-- **Flips** between families of simplices with different labels of their vertices. -/
theorem isFlip_image_iff (hp : Injective p) :
    PointConfiguration.IsFlip (id : E → E) (p '' P) (p '' N) (image p '' T) (image p '' T') ↔
      PointConfiguration.IsFlip p P N T T' := by
  have hZ (x : J) : (p '' P ∪ p '' N) \ {p x} = p '' ((P ∪ N) \ {x}) := by
    rw [← image_union, ← image_singleton, ← image_sdiff hp]
  have hi : Injective (image (image p)) := hp.image_injective.image_injective
  have e₁ (A : Set J) : {σ ∈ image p '' T | p '' A ⊆ σ} = image p '' {σ ∈ T | A ⊆ σ} := by
    ext σ
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, h⟩
      exact ⟨σ, ⟨hσ, (image_subset_image_iff hp).1 h⟩, rfl⟩
    · rintro ⟨σ, ⟨hσ, h⟩, rfl⟩
      exact ⟨⟨σ, hσ, rfl⟩, image_mono h⟩
  have e₂ (L : Set (Set J)) (A : Set J) : {σ | ∃ τ ∈ image p '' L, σ = p '' A ∪ τ} =
      image p '' {σ | ∃ τ ∈ L, σ = A ∪ τ} := by
    ext σ
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨_, ⟨τ, hτ, rfl⟩, image_union _ _ _⟩
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      exact ⟨_, ⟨τ, hτ, rfl⟩, image_union _ _ _⟩
  have e₃ (L : Set (Set J)) : {σ ∈ image p '' T | ∀ x ∈ p '' P, ¬(p '' P ∪ p '' N) \ {x} ⊆ σ} ∪
      {σ | ∃ x ∈ p '' N, ∃ τ ∈ image p '' L, σ = (p '' P ∪ p '' N) \ {x} ∪ τ} =
      image p '' ({σ ∈ T | ∀ x ∈ P, ¬(P ∪ N) \ {x} ⊆ σ} ∪
        {σ | ∃ x ∈ N, ∃ τ ∈ L, σ = (P ∪ N) \ {x} ∪ τ}) := by
    simp only [forall_mem_image, exists_mem_image, hZ]
    ext σ
    constructor
    · rintro (⟨⟨σ, hσ, rfl⟩, h⟩ | ⟨x, hx, τ, hτ, rfl⟩)
      · exact ⟨σ, Or.inl ⟨hσ, fun x hx h' => h hx (image_mono h')⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨x, hx, τ, hτ, rfl⟩, image_union _ _ _⟩
    · rintro ⟨σ, ⟨hσ, h⟩ | ⟨x, hx, τ, hτ, rfl⟩, rfl⟩
      · exact Or.inl ⟨⟨σ, hσ, rfl⟩, fun x hx h' => h x hx ((image_subset_image_iff hp).1 h')⟩
      · exact Or.inr ⟨x, hx, τ, hτ, image_union _ _ _⟩
  rw [PointConfiguration.IsFlip, PointConfiguration.IsFlip, isCircuit_image_iff hp]
  refine and_congr_right fun hc => ⟨?_, ?_⟩
  · rintro ⟨L, hL, hd, hlink, hT'⟩
    obtain ⟨L, rfl⟩ : ∃ L', L = image p '' L' := by
      obtain ⟨x, hx⟩ : P.Nonempty := by
        simpa using hc.nonempty_inter.mono inter_subset_left
      refine ⟨preimage p '' L, ?_⟩
      rw [image_image]
      conv_lhs => rw [← image_id L]
      refine image_congr fun τ hτ => (image_preimage_eq_of_subset ?_).symm
      obtain ⟨⟨σ, -, hσ⟩, -⟩ := (hlink (p x) (mem_image_of_mem p hx)).superset ⟨τ, hτ, rfl⟩
      exact (subset_union_right.trans hσ.superset).trans (image_subset_range p σ)
    rw [e₃] at hT'
    refine ⟨L, image_nonempty.1 hL, fun τ hτ => ?_, fun x hx => ?_, hi hT'⟩
    · have := hd _ (mem_image_of_mem _ hτ)
      rwa [← image_union, disjoint_image_iff hp] at this
    · have := hlink _ (mem_image_of_mem p hx)
      rw [hZ, e₁, e₂] at this
      exact hi this
  · rintro ⟨L, hL, hd, hlink, rfl⟩
    refine ⟨image p '' L, hL.image _, ?_, ?_, (e₃ L).symm⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [← image_union, disjoint_image_iff hp]
      exact hd τ hτ
    · rintro _ ⟨x, hx, rfl⟩
      rw [hZ, e₁, e₂, hlink x hx]

/-- A flip between families of simplices with labelled vertices is on a circuit of labelled
points. -/
theorem exists_isFlip_image_iff (hp : Injective p) :
    (∃ P N, PointConfiguration.IsFlip (id : E → E) P N (image p '' T) (image p '' T')) ↔
      ∃ P N, PointConfiguration.IsFlip p P N T T' := by
  refine ⟨fun ⟨P, N, H⟩ => ?_, fun ⟨P, N, H⟩ => ⟨_, _, (isFlip_image_iff hp).2 H⟩⟩
  obtain ⟨hc, L, ⟨τ, hτ⟩, -, hlink, hT'⟩ := id H
  obtain ⟨x, hx⟩ : P.Nonempty := by
    simpa using hc.nonempty_inter.mono inter_subset_left
  obtain ⟨y, hy⟩ : N.Nonempty := by
    simpa using hc.nonempty_inter.mono inter_subset_right
  have hrange : P ∪ N ⊆ range p := fun z hz => by
    by_cases hzx : z = x
    · obtain ⟨σ, -, hσ⟩ := hT'.superset (Or.inr ⟨y, hy, τ, hτ, rfl⟩)
      refine image_subset_range p σ (hσ.superset (Or.inl ⟨hz, fun h => ?_⟩))
      exact disjoint_left.1 hc.disjoint hx (hzx ▸ mem_singleton_iff.1 h ▸ hy)
    · obtain ⟨⟨σ, -, hσ⟩, -⟩ := (hlink x hx).superset ⟨τ, hτ, rfl⟩
      exact image_subset_range p σ (hσ.superset (Or.inl ⟨hz, hzx⟩))
  refine ⟨p ⁻¹' P, p ⁻¹' N, (isFlip_image_iff hp).1 ?_⟩
  rwa [image_preimage_eq_of_subset (subset_union_left.trans hrange),
    image_preimage_eq_of_subset (subset_union_right.trans hrange)]

end Published3.Links.FlipLabels
