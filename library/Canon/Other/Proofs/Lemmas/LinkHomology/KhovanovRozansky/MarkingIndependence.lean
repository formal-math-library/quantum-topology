import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AddFirstCircleMark

/-!
# The complex does not depend on the marking

Any two markings of a tangle diagram have a common refinement, reached from either by adding marks
one at a time, and one mark more gives an isomorphic complex.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky.Marking

variable {b : ℕ} {D : VirtualTangleDiagram b}

/-- The number of marks that `ν` has more than `μ`, counted place by place. -/
def excess (μ ν : Marking D) : ℕ :=
  ∑ x, (ν.edgeMarks x - μ.edgeMarks x) + ∑ f, (ν.circleMarks f - μ.circleMarks f)

lemma excess_addEdgeMark_lt {μ ν : Marking D} {x : DiagramEdge D}
    (hx : μ.edgeMarks x < ν.edgeMarks x) : excess (μ.addEdgeMark x) ν < excess μ ν := by
  refine Nat.add_lt_add_right ?_ _
  refine Finset.sum_lt_sum (fun z _ => ?_) ⟨x, Finset.mem_univ x, ?_⟩
  · simp only [addEdgeMark]; omega
  · simp only [addEdgeMark, if_true]; omega

lemma excess_addCircleMark_lt {μ ν : Marking D} {f : Fin D.numFreeCircles}
    (hf : μ.circleMarks f < ν.circleMarks f) : excess (μ.addCircleMark f) ν < excess μ ν := by
  refine Nat.add_lt_add_left ?_ _
  refine Finset.sum_lt_sum (fun z _ => ?_) ⟨f, Finset.mem_univ f, ?_⟩
  · simp only [addCircleMark]; omega
  · simp only [addCircleMark, if_true]; omega

variable (n : ℕ) {ε : Fin b → Bool} (hε : D.isInward = ε)

/-- One mark more on a circle does not change the complex. -/
lemma nonempty_tangleComplex_iso_circleMark (μ : Marking D) (f : Fin D.numFreeCircles) :
    Nonempty ((μ.addCircleMark f).tangleComplex n hε ≅ μ.tangleComplex n hε) := by
  obtain hf | hf := Nat.eq_zero_or_pos (μ.circleMarks f)
  · exact μ.nonempty_tangleComplex_iso_addCircleMark f hf n hε
  · obtain ⟨I⟩ := μ.nonempty_insertion_addCircleMark f hf
    exact I.nonempty_tangleComplex_iso n hε

/-- More marks do not change the complex. -/
lemma nonempty_tangleComplex_iso_of_le (μ ν : Marking D)
    (he : ∀ x, μ.edgeMarks x ≤ ν.edgeMarks x) (hc : ∀ f, μ.circleMarks f ≤ ν.circleMarks f) :
    Nonempty (ν.tangleComplex n hε ≅ μ.tangleComplex n hε) := by
  by_cases hx : ∃ x, μ.edgeMarks x < ν.edgeMarks x
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨g⟩ := nonempty_tangleComplex_iso_of_le (μ.addEdgeMark x) ν (fun z => by
      simp only [addEdgeMark]; split
      · next h => subst h; exact hx
      · simpa using he z) hc
    obtain ⟨I⟩ := μ.nonempty_insertion_addEdgeMark x
    obtain ⟨h⟩ := I.nonempty_tangleComplex_iso n hε
    exact ⟨g ≪≫ h⟩
  by_cases hf : ∃ f, μ.circleMarks f < ν.circleMarks f
  · obtain ⟨f, hf⟩ := hf
    obtain ⟨g⟩ := nonempty_tangleComplex_iso_of_le (μ.addCircleMark f) ν he (fun z => by
      simp only [addCircleMark]; split
      · next h => subst h; exact hf
      · simpa using hc z)
    obtain ⟨h⟩ := nonempty_tangleComplex_iso_circleMark n hε μ f
    exact ⟨g ≪≫ h⟩
  push Not at hx hf
  obtain rfl : μ = ν := by
    obtain ⟨e, c, h⟩ := μ
    obtain ⟨e', c', h'⟩ := ν
    obtain rfl : e = e' := funext fun x => le_antisymm (he x) (hx x)
    obtain rfl : c = c' := funext fun f => le_antisymm (hc f) (hf f)
    rfl
  exact ⟨Iso.refl _⟩
  termination_by excess μ ν
  decreasing_by
  · exact excess_addEdgeMark_lt hx
  · exact excess_addCircleMark_lt hf

/-- The complex `C(D)` does not depend on the marking of the diagram, up to isomorphism. -/
theorem nonempty_tangleComplex_iso_marking (μ μ' : Marking D) :
    Nonempty (μ.tangleComplex n hε ≅ μ'.tangleComplex n hε) := by
  let ν : Marking D :=
    { edgeMarks := fun x => max (μ.edgeMarks x) (μ'.edgeMarks x)
      circleMarks := fun f => max (μ.circleMarks f) (μ'.circleMarks f)
      edgeMarks_pos := fun x y z hy hz =>
        lt_of_lt_of_le (μ.edgeMarks_pos x y z hy hz) (le_max_left _ _) }
  obtain ⟨g⟩ := nonempty_tangleComplex_iso_of_le n hε μ ν (fun _ => le_max_left _ _)
    fun _ => le_max_left _ _
  obtain ⟨g'⟩ := nonempty_tangleComplex_iso_of_le n hε μ' ν (fun _ => le_max_right _ _)
    fun _ => le_max_right _ _
  exact ⟨g.symm ≪≫ g'⟩

end Canon.LinkHomology.KhovanovRozansky.Marking
