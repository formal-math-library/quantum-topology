/-
The skein algebra of oriented tangles whose kinks have the value 1 is a skein of unframed diagrams.
-/
import Canon.Lemmas.Links2.Proofs.SlicedTangle.PlainIsotopy
import Canon.Lemmas.MixedLemmas.HomflyTangle.Proofs.Diagrams

/-!
# The skein of oriented diagrams without framings

For `v = x` a kink has the value `1` in the framed Homfly skein of the rectangle.  With `t = x⁻¹`
the skein is that of oriented diagrams up to all Reidemeister moves, the first one included, modulo
`t L₊ - t⁻¹ L₋ = z L₀` and the value of a circle.

## Main results

* `MixedLemmas.Homfly.exists_unframedDiagramClass`: this theorem.
-/

open Finsupp Diagram.Layered Piece
open Published2.LayeredTangle (IsIsotopic)
open Published2.Links.LayeredIsotopy (Generated)
open Published2.Links.SlicedTangle (Loose generated_leftCurl isIsotopic_iff)
open TangleB.LayeredDiagram

namespace MixedLemmas.Homfly

variable {R : Type*} [CommRing R]

/-- **Framings have no influence when a kink has the value `1`.**  The algebra
`MixedLemmas.Homfly.TangleAlgebra` with `x = v = t⁻¹` is the skein of unframed oriented diagrams in
the rectangle.  The diagrams are sequences of crossings, cups and caps, with `n` upward strands
below and above.  Each of them has a class `d D`; the classes span the algebra, and `d D' * d D` is
the class of `D'` above `D`.  The linear relations between the classes are the combinations of
these:

* isotopic diagrams are equal, where the isotopy has all Reidemeister moves, the first one included;
* `t D₁ - t⁻¹ D₂ = z D₃` for a positive crossing, a negative crossing and two straight strands;
* `z` times a circle of either direction is `t - t⁻¹` times the diagram without it. -/
theorem exists_unframedDiagramClass (t : Rˣ) (z : R) (n : ℕ) :
    ∃ d : {D : List (Layer Bool PEmpty.{1}) // IsPath not PEmpty.elim PEmpty.elim
          (List.replicate n false) D (List.replicate n false)} → TangleAlgebra R t⁻¹ t⁻¹ z n,
      Submodule.span R (Set.range d) = ⊤ ∧ (∀ D D' E, E.1 = D.1 ++ D'.1 → d E = d D' * d D) ∧
      LinearMap.ker (linearCombination R d) = Submodule.span R {a |
        (∃ D D', IsIsotopic D D' ∧ a = single D 1 - single D' 1) ∨
        (∃ B C p q D₁ D₂ D₃, D₁.1 = B ++ [(p, cross false false true, q)] ++ C ∧
          D₂.1 = B ++ [(p, cross false false false, q)] ++ C ∧ D₃.1 = B ++ C ∧
          a = (t : R) • single D₁ 1 - (↑t⁻¹ : R) • single D₂ 1 - z • single D₃ 1) ∨
        ∃ B C p q s D D', D.1 = B ++ [(p, cup s, q), (p, cap (!s), q)] ++ C ∧ D'.1 = B ++ C ∧
          a = z • single D 1 - ((t : R) - ↑t⁻¹) • single D' 1} := by
  rw [replicate_eq_upRow]
  refine ⟨diagramClass t⁻¹ t⁻¹ z n, span_range_diagramClass t⁻¹ t⁻¹ z n,
    diagramClass_append t⁻¹ t⁻¹ z, le_antisymm (fun a ha => ?_) ?_⟩
  · refine IsDiagramInvariant.mem_of_linearCombination_eq_zero (x := t⁻¹) (v := t⁻¹) (z := z)
      ⟨fun D D' h => ?_, fun B C p q D₁ D₂ D₃ h₁ h₂ h₃ => ?_, fun B C p q D D' h h' => ?_,
        fun B C p q D D' h h' => ?_, fun B C p q s D D' h h' => ?_⟩ ha <;>
      refine sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_))
    · exact .inl ⟨D, D', h.mono fun _ _ => .inl, rfl⟩
    · exact .inr (.inl ⟨B, C, p, q, D₁, D₂, D₃, h₁, h₂, h₃, by simp⟩)
    · exact .inl ⟨D, D', .rel _ _ (.inr ⟨B, C, _, _, p, q, ⟨false, true, rfl, rfl⟩, h, by simpa⟩),
        by simp⟩
    · refine .inl ⟨D, D', (isIsotopic_iff D D').2 ?_, by simp⟩
      obtain ⟨hB, hC⟩ := isDiagram_parts (isDiagram_curlLeft true false) (List.cons_ne_nil _ _)
        (h ▸ D.2)
      rw [← List.append_assoc] at hB hC
      simpa [h, h', curlLeft] using (generated_leftCurl Bool.not_not false true).inside hB hC
    · exact .inr (.inr ⟨B, C, p, q, s, D, D', h, h', by simp⟩)
  · have hd := isDiagramInvariant_diagramClass t⁻¹ t⁻¹ z (n := n)
    have e (D : RectDiagram (upRow n)) : linearCombination R (diagramClass t⁻¹ t⁻¹ z n)
        (single D 1) = diagramClass t⁻¹ t⁻¹ z n D := by
      rw [linearCombination_single, one_smul]
    rw [Submodule.span_le]
    rintro a (⟨D, D', h, rfl⟩ | ⟨B, C, p, q, D₁, D₂, D₃, h₁, h₂, h₃, rfl⟩ |
      ⟨B, C, p, q, s, D, D', h, h', rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, e, sub_eq_zero]
    · induction h with
      | rel D D' h =>
        obtain h | ⟨B, C, _, _, p, q, ⟨s, o, rfl, rfl⟩, h, h'⟩ := h
        · exact hd.isotopic D D' (.rel _ _ h)
        · rw [hd.scales_curlRight o s B C p q D D' h (by simpa using h')]
          cases o <;> simp [IsDiagramInvariant.factor]
      | refl D => rfl
      | symm D D' _ ih => exact ih.symm
      | trans D D' D'' _ _ ih ih' => exact ih.trans ih'
    · simpa using hd.crossing B C p q D₁ D₂ D₃ h₁ h₂ h₃
    · simpa using hd.circle B C p q s D D' h h'

end MixedLemmas.Homfly
