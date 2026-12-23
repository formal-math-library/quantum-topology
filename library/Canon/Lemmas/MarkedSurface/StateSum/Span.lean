/-
The classes of the irreducible diagrams span the skein algebra of a marked surface.
-/
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Canon.Lemmas.MarkedSurface.StateSum.Ring

/-!
# Irreducible diagrams span the skein algebra

The skein algebra of a marked surface is a ring presented on the curve diagrams.  This file
proves that the classes of the irreducible diagrams span it as a `ℤ`-module, on a Hausdorff
space with a closed set of marked points on which two diagrams can always be put in transverse
position by an ambient isotopy of one of them (general position, a hypothesis here).

* A product of classes of diagrams is the class of a diagram: move the second diagram into
  transverse position to the first and take the union.  So the classes of the diagrams span the
  algebra (`MarkedSurface.SkeinAlgebra.span_range_mk`).
* The class of a diagram is an integer combination of classes of irreducible diagrams, by
  induction along the relations (`MarkedSurface.IsCurveDiagram.mk_mem_span_setOf_isIrreducible`).

## Main statement

* `MarkedSurface.span_mk_isIrreducible`: the classes of the irreducible diagrams span the skein
  algebra.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- If any two diagrams can be brought into transverse position by an ambient isotopy of one of
them, then the classes of the curve diagrams span the skein algebra over `ℤ`: a product of two
such classes is again one. -/
theorem SkeinAlgebra.span_range_mk
    (hG : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L', AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L')) :
    Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)) = ⊤ := by
  -- multiplication by the class of a diagram preserves the span
  have hmul : ∀ (L : Set S), IsCurveDiagram M L →
      ∀ y ∈ Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)),
        y * SkeinAlgebra.mk M L ∈ Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)) := by
    intro L hL y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨K, rfl⟩ := hy
      by_cases hK : IsCurveDiagram M K
      · obtain ⟨L', hiso, ht, hu⟩ := hG K L hK hL
        have hL' : IsCurveDiagram M L' := hiso.isCurveDiagram hL
        rw [SkeinAlgebra.mk_eq_of_ambientIsotopic hL hL' hiso,
          ← SkeinAlgebra.mk_union_of_transverse hK hL' hu ht]
        exact Submodule.subset_span ⟨_, rfl⟩
      · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK, zero_mul]
        exact zero_mem _
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  have key : ∀ f : MvPolynomial (Diagram M) ℤ,
      SkeinAlgebra.ofPolynomial M f ∈ Submodule.span ℤ (Set.range (SkeinAlgebra.mk M)) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have h1 : SkeinAlgebra.ofPolynomial M (MvPolynomial.C a) = a • SkeinAlgebra.mk M ∅ := by
        rw [SkeinAlgebra.mk_empty, eq_intCast MvPolynomial.C a, map_intCast, zsmul_one]
      rw [h1]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨∅, rfl⟩)
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p K hp =>
      rw [map_mul, ← SkeinAlgebra.mk_of_isCurveDiagram K.2]
      exact hmul K.1 K.2 _ hp
  rw [eq_top_iff]
  rintro x -
  obtain ⟨f, rfl⟩ := SkeinAlgebra.ofPolynomial_surjective M x
  exact key f

variable [T2Space S]

/-- On a Hausdorff space with a closed set of marked points, the class of a curve diagram is an
integer combination of classes of irreducible diagrams: resolve the crossings, remove the loops
that bound discs with at most one marked point, discard the diagrams with a monogon. -/
theorem IsCurveDiagram.mk_mem_span_setOf_isIrreducible (hM : IsClosed M) {K : Set S}
    (hK : IsCurveDiagram M K) :
    SkeinAlgebra.mk M K ∈
      Submodule.span ℤ {x | ∃ K, IsIrreducible M K ∧ x = SkeinAlgebra.mk M K} := by
  refine IsCurveDiagram.induction_reduction hM
    (P := fun K => SkeinAlgebra.mk M K ∈
      Submodule.span ℤ {x | ∃ K, IsIrreducible M K ∧ x = SkeinAlgebra.mk M K})
    (fun K hK => Submodule.subset_span ⟨K, hK, rfl⟩) ?_ ?_ ?_ K hK
  · intro K K₁ K₂ p hK hK₁ hK₂ hr h₁ h₂
    rw [SkeinAlgebra.mk_eq_add_of_isResolution hK hK₁ hK₂ hr]
    exact add_mem h₁ h₂
  · rintro K K' Q hK hK' hl (rfl | ⟨p, rfl⟩) h'
    · rw [SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hK hK' hl]
      have h2 : (-2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' =
          (-2 : ℤ) • SkeinAlgebra.mk M K' := by simp
      rw [h2]
      exact Submodule.smul_mem _ _ h'
    · rw [SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hK hK' hl]
      have h2 : (2 : SkeinAlgebra M) * SkeinAlgebra.mk M K' =
          (2 : ℤ) • SkeinAlgebra.mk M K' := by simp
      rw [h2]
      exact Submodule.smul_mem _ _ h'
  · intro K hK hm
    rw [SkeinAlgebra.mk_eq_zero_of_hasMonogon hK hm]
    exact zero_mem _

/-- **Irreducible diagrams span the skein algebra.** On a Hausdorff space with a closed set of
marked points on which any two diagrams can be brought into transverse position by an ambient
isotopy of one of them, the classes of the irreducible diagrams span the skein algebra over
`ℤ`. -/
theorem span_mk_isIrreducible (hM : IsClosed M)
    (hG : ∀ K L, IsCurveDiagram M K → IsCurveDiagram M L →
      ∃ L', AmbientIsotopic M L L' ∧ Transverse M K L' ∧ IsCurveDiagram M (K ∪ L')) :
    Submodule.span ℤ {x | ∃ K, IsIrreducible M K ∧ x = SkeinAlgebra.mk M K} = ⊤ := by
  rw [eq_top_iff, ← SkeinAlgebra.span_range_mk hG, Submodule.span_le]
  rintro _ ⟨K, rfl⟩
  by_cases hK : IsCurveDiagram M K
  · exact hK.mk_mem_span_setOf_isIrreducible hM
  · rw [SkeinAlgebra.mk_of_not_isCurveDiagram hK]
    exact zero_mem _

end MarkedSurface
