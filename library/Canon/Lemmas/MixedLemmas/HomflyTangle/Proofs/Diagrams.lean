/-
The skein algebra of oriented tangles is the skein of oriented diagrams in the rectangle.
-/
import Canon.Lemmas.MixedLemmas.HomflyTangle.Proofs.DiagramInvariants

/-!
# The skein of oriented diagrams in the rectangle

Aiston and Morton define the framed Homfly skein of the rectangle by oriented diagrams up to the
second and the third Reidemeister move, modulo the relations of a crossing, a curl and a circle.  It
is the skein algebra of framed oriented tangles.

## Main results

* `MixedLemmas.Homfly.exists_diagramClass`: this theorem.
-/

open Finsupp Diagram.Layered Piece
open TangleB.LayeredDiagram (curlLeft curlRight exists_drawn_eq)

namespace MixedLemmas.Homfly

variable {R : Type*} [CommRing R]

theorem replicate_eq_upRow : ∀ n : ℕ, List.replicate n false = (upRow n : List Bool)
  | 0 => rfl
  | n + 1 => congrArg (List.cons false) (replicate_eq_upRow n)

/-- A relation between the classes of diagrams lies in every submodule that contains the relations
of the source. -/
theorem IsDiagramInvariant.mem_of_linearCombination_eq_zero {x v : Rˣ} {z : R} {n : ℕ}
    {K : Submodule R (RectDiagram (upRow n) →₀ R)}
    (hK : IsDiagramInvariant x v z fun D => K.mkQ (single D 1)) {a : RectDiagram (upRow n) →₀ R}
    (ha : linearCombination R (diagramClass x v z n) a = 0) : a ∈ K := by
  obtain ⟨φ, hφ⟩ := hK.exists_linearMap
  have h : φ ∘ₗ linearCombination R (diagramClass x v z n) = K.mkQ :=
    lhom_ext' fun D => LinearMap.ext_ring (by simpa using hφ D)
  rw [← K.ker_mkQ, ← h, LinearMap.mem_ker, LinearMap.comp_apply, ha, map_zero]

/-- The classes of diagrams span the skein algebra. -/
theorem span_range_diagramClass (x v : Rˣ) (z : R) (n : ℕ) :
    Submodule.span R (Set.range (diagramClass x v z n)) = ⊤ := by
  rw [← top_le_iff, ← TangleAlgebra.span_range_ofTangle, Submodule.span_le]
  rintro _ ⟨T, rfl⟩
  obtain ⟨D, h, rfl⟩ := exists_drawn_eq (u := upRow n) (w := upRow n) T
  exact Submodule.subset_span ⟨⟨D, h⟩, rfl⟩

/-- The class of a diagram above another one is the product of their classes. -/
theorem diagramClass_append (x v : Rˣ) (z : R) {n : ℕ} (D D' E : RectDiagram (upRow n))
    (h : E.1 = D.1 ++ D'.1) :
    diagramClass x v z n E = diagramClass x v z n D' * diagramClass x v z n D := by
  rw [diagramClass_eq x v z E h D.2 D'.2]
  exact map_mul (TangleAlgebra.ofTangle x v z) _ _

/-- **The algebra `MixedLemmas.Homfly.TangleAlgebra` is the skein of oriented diagrams in the
rectangle**, with its relations `MixedLemmas.Homfly.SkeinRelation`, as Aiston and Morton define it.
The diagrams are sequences of crossings, cups and caps, with `n` upward strands below and above.
Each of them has a class `d D`; the classes span the algebra, and `d D' * d D` is the class of `D'`
above `D`.  The linear relations between the classes are the combinations of these:

* diagrams related by plane isotopy and the second and the third Reidemeister move are equal;
* `x⁻¹ D₁ - x D₂ = z D₃` for a positive crossing, a negative crossing and two straight strands;
* a positive curl on the right or on the left of a strand is `x v⁻¹` times the straight strand;
* `z` times a circle of either direction is `v⁻¹ - v` times the diagram without it. -/
theorem exists_diagramClass (x v : Rˣ) (z : R) (n : ℕ) :
    ∃ d : {D : List (Layer Bool PEmpty.{1}) // IsPath not PEmpty.elim PEmpty.elim
          (List.replicate n false) D (List.replicate n false)} → TangleAlgebra R x v z n,
      Submodule.span R (Set.range d) = ⊤ ∧ (∀ D D' E, E.1 = D.1 ++ D'.1 → d E = d D' * d D) ∧
      LinearMap.ker (linearCombination R d) = Submodule.span R {a |
        (∃ D D', RegularIsotopic D D' ∧ a = single D 1 - single D' 1) ∨
        (∃ B C p q D₁ D₂ D₃, D₁.1 = B ++ [(p, cross false false true, q)] ++ C ∧
          D₂.1 = B ++ [(p, cross false false false, q)] ++ C ∧ D₃.1 = B ++ C ∧
          a = (↑x⁻¹ : R) • single D₁ 1 - (x : R) • single D₂ 1 - z • single D₃ 1) ∨
        (∃ B C p q D D', (D.1 = B ++ [(p ++ [false], cup false, q),
            (p, cross false false true, true :: q), (p ++ [false], cap true, q)] ++ C ∨
          D.1 = B ++ [(p, cup true, false :: q), (p ++ [true], cross false false true, q),
            (p, cap false, false :: q)] ++ C) ∧ D'.1 = B ++ C ∧
          a = single D 1 - ((x : R) * ↑v⁻¹) • single D' 1) ∨
        ∃ B C p q s D D', D.1 = B ++ [(p, cup s, q), (p, cap (!s), q)] ++ C ∧ D'.1 = B ++ C ∧
          a = z • single D 1 - ((↑v⁻¹ : R) - v) • single D' 1} := by
  rw [replicate_eq_upRow]
  refine ⟨diagramClass x v z n, span_range_diagramClass x v z n, diagramClass_append x v z,
    le_antisymm (fun a ha => ?_) ?_⟩
  · refine IsDiagramInvariant.mem_of_linearCombination_eq_zero (x := x) (v := v) (z := z)
      ⟨fun D D' h => ?_, fun B C p q D₁ D₂ D₃ h₁ h₂ h₃ => ?_, fun B C p q D D' h h' => ?_,
        fun B C p q D D' h h' => ?_, fun B C p q s D D' h h' => ?_⟩ ha <;>
      refine sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_))
    · exact .inl ⟨D, D', h, rfl⟩
    · exact .inr (.inl ⟨B, C, p, q, D₁, D₂, D₃, h₁, h₂, h₃, rfl⟩)
    · exact .inr (.inr (.inl ⟨B, C, p, q, D, D',
        .inl (by simpa [curlRight, Layer.whisker] using h), h', rfl⟩))
    · exact .inr (.inr (.inl ⟨B, C, p, q, D, D',
        .inr (by simpa [curlLeft, Layer.whisker] using h), h', rfl⟩))
    · exact .inr (.inr (.inr ⟨B, C, p, q, s, D, D', h, h', rfl⟩))
  · have hd := isDiagramInvariant_diagramClass x v z (n := n)
    have e (D : RectDiagram (upRow n)) :
        linearCombination R (diagramClass x v z n) (single D 1) = diagramClass x v z n D := by
      rw [linearCombination_single, one_smul]
    rw [Submodule.span_le]
    rintro a (⟨D, D', h, rfl⟩ | ⟨B, C, p, q, D₁, D₂, D₃, h₁, h₂, h₃, rfl⟩ |
      ⟨B, C, p, q, D, D', h | h, h', rfl⟩ | ⟨B, C, p, q, s, D, D', h, h', rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, e, sub_eq_zero]
    · exact hd.isotopic D D' h
    · exact hd.crossing B C p q D₁ D₂ D₃ h₁ h₂ h₃
    · exact hd.rightCurl B C p q D D' (by simpa [curlRight, Layer.whisker] using h) h'
    · exact hd.leftCurl B C p q D D' (by simpa [curlLeft, Layer.whisker] using h) h'
    · exact hd.circle B C p q s D D' h h'

end MixedLemmas.Homfly
