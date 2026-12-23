/-
A bordism is determined by its part between the ends.
-/
import Canon.CobordismProgram.CobordismCategory
import Canon.Lemmas.CobordismProgram.StructuredFamily

/-!
# Bordisms from their parts between the ends

At the two ends a bordism is the product with the objects, so it is determined by its part between
them, and a structured family between the ends that is the product near them is the part of a
bordism.

## Main results

* `StableMappingClass.Classifying.mem_iff_mem_of_openPart`
* `StableMappingClass.Classifying.exists_bordism_of_openPart`
-/

open Bundle HigherBord CobordismProgram

noncomputable section

namespace StableMappingClass.Classifying

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l : ℕ} {A B : CobObj F E d l}

/-- At the incoming end a bordism is the incoming object. -/
theorem mem_iff_mem_cylinder_left (W : Bordism A B) {z : GraphInf F E 1 l}
    (h : graphTime z = A.time (graphParam z)) : z ∈ W.graph ↔ z ∈ A.cylinder := by
  obtain ⟨ε, -, hε, hcol⟩ := W.collar_left
  exact hcol z h.ge (by linarith [hε (graphParam z)])

/-- At the outgoing end a bordism is the outgoing object. -/
theorem mem_iff_mem_cylinder_right (W : Bordism A B) {z : GraphInf F E 1 l}
    (h : graphTime z = B.time (graphParam z)) : z ∈ W.graph ↔ z ∈ B.cylinder := by
  obtain ⟨ε, -, hε, hcol⟩ := W.collar_right
  exact hcol z h.le (by linarith [hε (graphParam z)])

/-- Two bordisms agree at a triple when their parts between the ends do. -/
theorem mem_iff_mem_of_openPart (W W' : Bordism A B) {z : GraphInf F E 1 l}
    (h : z.1.1.2 ∈ timeSlab A.time B.time → (z ∈ W.graph ↔ z ∈ W'.graph)) :
    z ∈ W.graph ↔ z ∈ W'.graph := by
  rcases lt_trichotomy (graphTime z) (A.time (graphParam z)) with ha | ha | ha
  · exact iff_of_false (fun hz => (W.time_le_graphTime z hz).not_gt ha)
      fun hz => (W'.time_le_graphTime z hz).not_gt ha
  · rw [mem_iff_mem_cylinder_left W ha, mem_iff_mem_cylinder_left W' ha]
  rcases lt_trichotomy (graphTime z) (B.time (graphParam z)) with hb | hb | hb
  · exact h ⟨ha, hb⟩
  · rw [mem_iff_mem_cylinder_right W hb, mem_iff_mem_cylinder_right W' hb]
  · exact iff_of_false (fun hz => (W.graphTime_le_time z hz).not_gt hb)
      fun hz => (W'.graphTime_le_time z hz).not_gt hb

/-- **A structured family between the ends that is the product near them is the part of a
bordism.** -/
theorem exists_bordism_of_openPart (hlt : ∀ s, A.time s < B.time s)
    {U : Set (GraphInf F E 1 l)} (hU : IsStructuredFamily F E d (timeSlab A.time B.time) U)
    {ε : ExtSimplex l → ℝ} (hε : Continuous ε) (hpos : ∀ s, 0 < ε s)
    (hl : ∀ z : GraphInf F E 1 l, A.time (graphParam z) < graphTime z →
      graphTime z < A.time (graphParam z) + ε (graphParam z) → (z ∈ U ↔ z ∈ A.cylinder))
    (hr : ∀ z : GraphInf F E 1 l, graphTime z < B.time (graphParam z) →
      B.time (graphParam z) - ε (graphParam z) < graphTime z → (z ∈ U ↔ z ∈ B.cylinder)) :
    ∃ W : Bordism A B, W.graph ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} = U := by
  have hdom : ∀ z ∈ U, A.time (graphParam z) < graphTime z ∧
      graphTime z < B.time (graphParam z) := fun z hz => hU.mem_domain hz
  set G : Set (GraphInf F E 1 l) := U ∪
      ({z | graphTime z = A.time (graphParam z) ∧ z ∈ A.cylinder} ∪
    {z | graphTime z = B.time (graphParam z) ∧ z ∈ B.cylinder})
  have hopen : G ∩ {z | z.1.1.2 ∈ timeSlab A.time B.time} = U := by
    refine Set.ext fun z => ⟨?_, fun hz => ⟨Or.inl hz, hdom z hz⟩⟩
    rintro ⟨hz | ⟨hz, -⟩ | ⟨hz, -⟩, h⟩
    · exact hz
    · exact absurd hz h.1.ne'
    · exact absurd hz h.2.ne
  refine ⟨{
    graph := G
    time_lt := hlt
    time_le_graphTime := ?_
    graphTime_le_time := ?_
    collar_left := ⟨fun s => min (ε s) (B.time s - A.time s),
      hε.min (B.continuous_time.sub A.continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (hlt s)), fun z h₁ h₂ => ?_⟩
    collar_right := ⟨fun s => min (ε s) (B.time s - A.time s),
      hε.min (B.continuous_time.sub A.continuous_time),
      fun s => lt_min (hpos s) (sub_pos.2 (hlt s)), fun z h₁ h₂ => ?_⟩
    isFamily := hopen ▸ hU }, hopen⟩
  · rintro z (hz | ⟨hz, -⟩ | ⟨hz, -⟩)
    · exact (hdom z hz).1.le
    · exact hz.ge
    · exact (hlt _).le.trans hz.ge
  · rintro z (hz | ⟨hz, -⟩ | ⟨hz, -⟩)
    · exact (hdom z hz).2.le
    · exact hz.le.trans (hlt _).le
    · exact hz.le
  · have h3 := min_le_left (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    have h4 := min_le_right (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    rcases h₁.eq_or_lt with h | h
    · refine ⟨?_, fun hz => Or.inr (Or.inl ⟨h.symm, hz⟩)⟩
      rintro (hz | ⟨-, hz⟩ | ⟨hz, -⟩)
      · exact absurd h (hdom z hz).1.ne
      · exact hz
      · exact absurd (h.trans hz) (hlt _).ne
    · refine ⟨?_, fun hz => Or.inl ((hl z h (by linarith)).2 hz)⟩
      rintro (hz | ⟨hz, -⟩ | ⟨hz, -⟩)
      · exact (hl z h (by linarith)).1 hz
      · exact absurd hz h.ne'
      · linarith
  · have h3 := min_le_left (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    have h4 := min_le_right (ε (graphParam z)) (B.time (graphParam z) - A.time (graphParam z))
    rcases h₁.eq_or_lt with h | h
    · refine ⟨?_, fun hz => Or.inr (Or.inr ⟨h, hz⟩)⟩
      rintro (hz | ⟨hz, -⟩ | ⟨-, hz⟩)
      · exact absurd h (hdom z hz).2.ne
      · exact absurd (hz.symm.trans h) (hlt _).ne
      · exact hz
    · refine ⟨?_, fun hz => Or.inl ((hr z h (by linarith)).2 hz)⟩
      rintro (hz | ⟨hz, -⟩ | ⟨hz, -⟩)
      · exact (hr z h (by linarith)).1 hz
      · linarith
      · exact absurd hz h.ne

end StableMappingClass.Classifying
