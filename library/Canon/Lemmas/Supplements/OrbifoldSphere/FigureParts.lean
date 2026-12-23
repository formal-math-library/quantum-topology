/-
The parts of a ribbon diagram in which pieces are replaced.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.AllCubes
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Skein.Module.RibbonCoefficients

/-!
# The parts of a figure

The part of a figure of space in a set, and the parts of a figure whose contents of disjoint sets
are replaced.
-/

open CategoryTheory Set RibbonGraphB FurtherNotions.CubeReplace

noncomputable section

universe v u

namespace Supplements

variable {C : Type u} [Category.{v} C]

/-- The part of a figure of space in a set. -/
def inside (K : Set (ℝ × ℝ × ℝ)) (T : Figure C) : Figure C :=
  ({z ∈ T.1 | z.1 ∈ K}, {w ∈ T.2 | (range w.1 ∩ K).Nonempty})

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The part of the image of a figure in a set is the image of its part in the preimage. -/
theorem part_image (ψ : ℝ × ℝ × ℝ → M) (L : Set M) (T : Figure C) :
    ManifoldFigure.part (Figure.image I ψ T) L = Figure.image I ψ (inside (ψ ⁻¹' L) T) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, h⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, h⟩
  · rintro ⟨⟨y, hy, h1, h2⟩, h⟩
    rw [h2.range_eq, range_comp, ← image_inter_preimage] at h
    exact ⟨y, ⟨hy, h.of_image⟩, h1, h2⟩
  · rintro ⟨y, ⟨hy, h⟩, h1, h2⟩
    refine ⟨⟨y, hy, h1, h2⟩, ?_⟩
    rw [h2.range_eq, range_comp, ← image_inter_preimage]
    exact h.image ψ

/-- The parts of a figure `T` that is replaced by figures `P i` in disjoint sets `K i`. -/
theorem inside_outside_sup {ι : Type*} {K : ι → Set (ℝ × ℝ × ℝ)}
    (hK : Pairwise fun i j => Disjoint (K i) (K j)) {T : Figure C}
    (hT : ∀ w ∈ T.2, ∀ i, Disjoint (range w.1) (K i)) {P : ι → Figure C}
    (hP : ∀ i, (∀ z ∈ (P i).1, z.1 ∈ K i) ∧ ∀ w ∈ (P i).2, range w.1 ⊆ K i) :
    (∀ i, inside (K i) (outside (⋃ i, K i) T ⊔ ⨆ i, P i) = P i) ∧
      inside (⋃ i, K i)ᶜ (outside (⋃ i, K i) T ⊔ ⨆ i, P i) = inside (⋃ i, K i)ᶜ T := by
  have hne : ∀ w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C, (range w.1).Nonempty := fun w =>
    ⟨_, mem_range_self ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have h1 : ∀ z, z ∈ (⨆ i, P i).1 ↔ ∃ i, z ∈ (P i).1 := fun z => by
    rw [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion]
  have h2 : ∀ w, w ∈ (⨆ i, P i).2 ↔ ∃ i, w ∈ (P i).2 := fun w => by
    rw [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion]
  refine ⟨fun i => Prod.ext (Set.ext fun z => ⟨?_, fun h => ?_⟩)
    (Set.ext fun w => ⟨?_, fun h => ?_⟩), Prod.ext (Set.ext fun z => ⟨?_, ?_⟩)
      (Set.ext fun w => ⟨?_, ?_⟩)⟩
  · rintro ⟨h | h, hz⟩
    · exact absurd (mem_iUnion.2 ⟨i, hz⟩) h.2
    · obtain ⟨j, hj⟩ := (h1 z).1 h
      obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hK hne) hz ((hP j).1 z hj)
      exact hj
  · exact ⟨Or.inr ((h1 z).2 ⟨i, h⟩), (hP i).1 z h⟩
  · rintro ⟨h | h, p, hp, hpi⟩
    · exact absurd (mem_iUnion.2 ⟨i, hpi⟩) (disjoint_left.1 h.2 hp)
    · obtain ⟨j, hj⟩ := (h2 w).1 h
      obtain rfl : i = j := by_contra fun hne => disjoint_left.1 (hK hne) hpi ((hP j).2 w hj hp)
      exact hj
  · exact ⟨Or.inr ((h2 w).2 ⟨i, h⟩), by rw [inter_eq_left.2 ((hP i).2 w h)]; exact hne w⟩
  · rintro ⟨h | h, hz⟩
    · exact ⟨h.1, hz⟩
    · obtain ⟨j, hj⟩ := (h1 z).1 h
      exact absurd (mem_iUnion.2 ⟨j, (hP j).1 z hj⟩) hz
  · exact fun h => ⟨Or.inl h, h.2⟩
  · rintro ⟨h | h, hw⟩
    · exact ⟨h.1, hw⟩
    · obtain ⟨j, hj⟩ := (h2 w).1 h
      obtain ⟨p, hp, hp'⟩ := hw
      exact absurd (mem_iUnion.2 ⟨j, (hP j).2 w hj hp⟩) hp'
  · exact fun h => ⟨Or.inl ⟨h.1, disjoint_iUnion_right.2 (hT w h.1)⟩, h.2⟩

end Supplements

end
