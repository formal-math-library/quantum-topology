/-
A stated tangle is determined by the pieces into which it is cut.
-/
import Canon.Skein.TangleGluing

/-!
# The tangle glued from given pieces is unique

When a surface is glued from two pieces, or from one piece glued to itself, a stated tangle of
the glued surface is determined by the stated tangles into which it is cut: the maps of the
gluing are onto, so its bands are the images of the bands of the pieces, and every end of the
tangle is the image of an end of a piece, whose label it carries.  The file imports the gluing
relations only, not the skein relations.

## Main results

* `Skein.StatedTangle.IsGluing.eq_of_pieces`: two stated tangles that are glued from the same
  pair of pieces are equal.
* `Skein.StatedTangle.IsSelfGluing.eq_of_pieces`: two stated tangles that are glued from the
  same piece, by the same self-gluing, are equal.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]
  {L : Type*}

/-- An end of a stated boundary tangle lies over the end locus of the tangle. -/
theorem StatedTangle.fst_mem_of_mem_ends {X : Set S} (T : StatedTangle I X L) {l : L}
    {p : S × ℝ} (hp : p ∈ T.1.2 l) : p.1 ∈ X := by
  obtain ⟨n, m, c, a, σ, h, -, he⟩ := T.2
  rw [he] at hp
  obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hp
  · exact (h.2.1 j 0 (by simp) s hs).1
  · exact (h.2.1 j 1 (by simp) s hs).1

/-- **The tangle glued from two pieces is unique.**  Two stated tangles of a surface glued from
two pieces that are cut into the same stated tangles of the pieces are equal: the bands and the
labels of the ends are those of the pieces. -/
theorem StatedTangle.IsGluing.eq_of_pieces {j₁ : S₁ → S} {j₂ : S₂ → S}
    {T T' : StatedTangle I (I.boundary S) L} {T₁ : StatedTangle I (I.boundary S₁) L}
    {T₂ : StatedTangle I (I.boundary S₂) L} (h : T.IsGluing j₁ j₂ T₁ T₂)
    (h' : T'.IsGluing j₁ j₂ T₁ T₂) : T = T' := by
  obtain ⟨hG, hB₁, hB₂, hl₁, hl₂, -⟩ := h
  obtain ⟨-, hB₁', hB₂', hl₁', hl₂', -⟩ := h'
  have hcover : ∀ x : S, (∃ z, j₁ z = x) ∨ ∃ z, j₂ z = x := fun x => by
    have hx : x ∈ range j₁ ∪ range j₂ := hG.2.2.1 ▸ mem_univ x
    exact hx
  -- the bands of a tangle cut into the pieces `T₁`, `T₂` are determined by them
  have hbands : ∀ {U U' : StatedTangle I (I.boundary S) L},
      T₁.1.1 = Prod.map j₁ id ⁻¹' U.1.1 → T₂.1.1 = Prod.map j₂ id ⁻¹' U.1.1 →
      T₁.1.1 = Prod.map j₁ id ⁻¹' U'.1.1 → T₂.1.1 = Prod.map j₂ id ⁻¹' U'.1.1 →
      U.1.1 ⊆ U'.1.1 := by
    intro U U' e₁ e₂ e₁' e₂' p hp
    rcases hcover p.1 with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hm : (z, p.2) ∈ Prod.map j₁ id ⁻¹' U.1.1 := by
        change (j₁ z, p.2) ∈ U.1.1
        rwa [hz]
      rw [← e₁, e₁'] at hm
      have hm' : (j₁ z, p.2) ∈ U'.1.1 := hm
      rwa [hz] at hm'
    · have hm : (z, p.2) ∈ Prod.map j₂ id ⁻¹' U.1.1 := by
        change (j₂ z, p.2) ∈ U.1.1
        rwa [hz]
      rw [← e₂, e₂'] at hm
      have hm' : (j₂ z, p.2) ∈ U'.1.1 := hm
      rwa [hz] at hm'
  -- and so are the labels of its ends
  have hends : ∀ {U U' : StatedTangle I (I.boundary S) L},
      (∀ l, ∀ p : S₁ × ℝ, j₁ p.1 ∈ I.boundary S → (p ∈ T₁.1.2 l ↔ (j₁ p.1, p.2) ∈ U.1.2 l)) →
      (∀ l, ∀ p : S₂ × ℝ, j₂ p.1 ∈ I.boundary S → (p ∈ T₂.1.2 l ↔ (j₂ p.1, p.2) ∈ U.1.2 l)) →
      (∀ l, ∀ p : S₁ × ℝ, j₁ p.1 ∈ I.boundary S → (p ∈ T₁.1.2 l ↔ (j₁ p.1, p.2) ∈ U'.1.2 l)) →
      (∀ l, ∀ p : S₂ × ℝ, j₂ p.1 ∈ I.boundary S →
        (p ∈ T₂.1.2 l ↔ (j₂ p.1, p.2) ∈ U'.1.2 l)) →
      ∀ l, U.1.2 l ⊆ U'.1.2 l := by
    intro U U' e₁ e₂ e₁' e₂' l p hp
    have hb : p.1 ∈ I.boundary S := U.fst_mem_of_mem_ends hp
    rcases hcover p.1 with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hzb : j₁ (z, p.2).1 ∈ I.boundary S := by rwa [hz]
      have hm : (j₁ z, p.2) ∈ U.1.2 l := by rwa [hz]
      have hm' : (j₁ z, p.2) ∈ U'.1.2 l := (e₁' l (z, p.2) hzb).1 ((e₁ l (z, p.2) hzb).2 hm)
      rwa [hz] at hm'
    · have hzb : j₂ (z, p.2).1 ∈ I.boundary S := by rwa [hz]
      have hm : (j₂ z, p.2) ∈ U.1.2 l := by rwa [hz]
      have hm' : (j₂ z, p.2) ∈ U'.1.2 l := (e₂' l (z, p.2) hzb).1 ((e₂ l (z, p.2) hzb).2 hm)
      rwa [hz] at hm'
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · exact (hbands hB₁ hB₂ hB₁' hB₂').antisymm (hbands hB₁' hB₂' hB₁ hB₂)
  · exact (hends hl₁ hl₂ hl₁' hl₂' l).antisymm (hends hl₁' hl₂' hl₁ hl₂ l)

/-- **The tangle glued from one piece is unique.**  Two stated tangles of a surface obtained by
gluing two boundary components of a surface to each other that are cut open into the same
stated tangle are equal: the bands and the labels of the ends are those of the piece. -/
theorem StatedTangle.IsSelfGluing.eq_of_pieces {j : S₁ → S}
    {T T' : StatedTangle I (I.boundary S) L} {T₁ : StatedTangle I (I.boundary S₁) L}
    (h : T.IsSelfGluing j T₁) (h' : T'.IsSelfGluing j T₁) : T = T' := by
  obtain ⟨hG, hB, hl, -⟩ := h
  obtain ⟨-, hB', hl', -⟩ := h'
  have hsurj : Function.Surjective j := hG.1.surjective
  have hbands : ∀ {U U' : StatedTangle I (I.boundary S) L},
      T₁.1.1 = Prod.map j id ⁻¹' U.1.1 → T₁.1.1 = Prod.map j id ⁻¹' U'.1.1 →
      U.1.1 ⊆ U'.1.1 := by
    intro U U' e e' p hp
    obtain ⟨z, hz⟩ := hsurj p.1
    have hm : (z, p.2) ∈ Prod.map j id ⁻¹' U.1.1 := by
      change (j z, p.2) ∈ U.1.1
      rwa [hz]
    rw [← e, e'] at hm
    have hm' : (j z, p.2) ∈ U'.1.1 := hm
    rwa [hz] at hm'
  have hends : ∀ {U U' : StatedTangle I (I.boundary S) L},
      (∀ l, ∀ p : S₁ × ℝ, j p.1 ∈ I.boundary S → (p ∈ T₁.1.2 l ↔ (j p.1, p.2) ∈ U.1.2 l)) →
      (∀ l, ∀ p : S₁ × ℝ, j p.1 ∈ I.boundary S → (p ∈ T₁.1.2 l ↔ (j p.1, p.2) ∈ U'.1.2 l)) →
      ∀ l, U.1.2 l ⊆ U'.1.2 l := by
    intro U U' e e' l p hp
    have hb : p.1 ∈ I.boundary S := U.fst_mem_of_mem_ends hp
    obtain ⟨z, hz⟩ := hsurj p.1
    have hzb : j (z, p.2).1 ∈ I.boundary S := by rwa [hz]
    have hm : (j z, p.2) ∈ U.1.2 l := by rwa [hz]
    have hm' : (j z, p.2) ∈ U'.1.2 l := (e' l (z, p.2) hzb).1 ((e l (z, p.2) hzb).2 hm)
    rwa [hz] at hm'
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · exact (hbands hB hB').antisymm (hbands hB' hB)
  · exact (hends hl hl' l).antisymm (hends hl' hl l)

end Skein
