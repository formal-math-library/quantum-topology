/-
The skein algebra of a marked manifold need not be commutative: two bands over one marked point
of the thickened half-plane, taken as a marked manifold of dimension three.
-/
import Canon.Skein.MarkedSkein
import Canon.Lemmas.Skein.MarkedOrderThick

/-!
# Two bands over one marked point do not commute in the skein module

The links of a marked manifold `(F, B)` and their stacking are defined for a manifold `F` of any
dimension.  When the dimension of `F` is not two, the thickening `F × ℝ` has no oriented
coordinate ball, so there is no skein relation and the skein module of `(F, B)` is the free
module on the isotopy classes of links: two links have the same class in it only if they have
the same isotopy class.

This is applied to the thickened half-plane `F = EuclideanHalfSpace 2 × ℝ`, of dimension three,
with the three marked points `((0, -3/4), 0)`, `((0, -3/2), 0)` and `((0, 1), 0)` on its
boundary.  Over each semicircular band of the thickened half-plane lies a flat band of
`F × ℝ` at a constant height.  The bands of scales `1` and `3/2` both end over `((0, 1), 0)`,
and the order in which two bands arrive over a marked point is an invariant of isotopy.  So
the two stacks of these bands have different classes in the skein module.

## Main results

* `Skein.MarkedSkeinModule.mk_eq_mk_iff_of_finrank_ne`: in a dimension other than two the classes
  of two links in the skein module are equal only if the links have the same isotopy class.
* `Skein.MarkedSkeinModule.mk_stack_ne_of_thickBand`: the two stacks have different classes in
  the skein module, over any nontrivial ring.
-/

open scoped Manifold ContDiff
open Set Module

namespace Skein

open HalfPlaneBand

section Free

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F}

/-- If the dimension of `F` is not two, the skein module of the marked manifold `(F, B)` over a
nontrivial ring is free on the isotopy classes of links: two links with the same class in the
skein module have the same isotopy class. -/
theorem MarkedSkeinModule.mk_eq_mk_iff_of_finrank_ne (h : finrank ℝ E ≠ 2)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    {L L' : MarkedLink I B} :
    MarkedSkeinModule.mk o R A L = MarkedSkeinModule.mk o R A L' ↔
      MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · have h1 : Finsupp.single (MarkedLinkClass.mk L) (1 : R) -
        Finsupp.single (MarkedLinkClass.mk L') (1 : R) ∈
        Submodule.span R (markedSkeinRelators o B R A) := (Submodule.Quotient.eq _).1 heq
    rw [markedSkeinRelators_eq_empty_of_finrank_ne h, Submodule.span_empty, Submodule.mem_bot,
      sub_eq_zero] at h1
    exact Finsupp.single_left_injective (one_ne_zero : (1 : R) ≠ 0) h1
  · unfold MarkedSkeinModule.mk
    rw [heq]

end Free

/-- In the skein module of the thickened half-plane with its three marked points, over a
nontrivial ring, the classes of the two stacks of the bands of scales `1` and `3/2` are
different: the skein algebra of this marked manifold is not commutative. -/
theorem MarkedSkeinModule.mk_stack_ne_of_thickBand
    (o : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) {z₁ z₂ : ℝ}
    (L₁ L₂ : MarkedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) thickMarkedThree)
    (h₁ : L₁.1 = thickBand 1 z₁ '' bandRect) (h₂ : L₂.1 = thickBand (3 / 2) z₂ '' bandRect) :
    MarkedSkeinModule.mk o R A (L₁.stack L₂) ≠ MarkedSkeinModule.mk o R A (L₂.stack L₁) :=
  fun heq => MarkedLinkClass.mk_stack_ne_of_thickBand L₁ L₂ h₁ h₂
    ((MarkedSkeinModule.mk_eq_mk_iff_of_finrank_ne finrank_thick_ne_two o R A).1 heq)

end Skein
