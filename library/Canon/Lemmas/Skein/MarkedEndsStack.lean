/-
Stacking keeps the ends of the links of a marked surface: the links with two ends over one
marked point span a two-sided ideal of the skein algebra.
-/
import Canon.Lemmas.Skein.MarkedEnds

/-!
# Links with two ends over one marked point

The stack of two links of a marked surface contains a copy of each of the two, moved to other
heights, so it has the ends of both.  Hence a link with two ends over one marked point still
has two ends over that point after another link is stacked below or on top of it.  In the skein
algebra it follows that the product of the class of such a link with any two elements, one on
each side, is a combination of classes of links with two ends over one marked point: a linear
map which vanishes on these classes, such as the functional of
`Skein.exists_functional_simpleEnds`, vanishes on all these products, that is on the two-sided
ideal that these classes generate.

## Main statements

* `Skein.MarkedLink.nontrivial_over_stack_left`, `Skein.MarkedLink.nontrivial_over_stack_right`:
  stacking keeps two ends over one marked point.
* `Skein.MarkedSkeinModule.map_mul_mk_mul_eq_zero`: a linear map which vanishes on the classes
  of the links with two ends over one marked point vanishes on the products of such a class
  with two elements of the skein algebra.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- A link with two points over `b` still has two points over `b` after a link `K` is stacked
below it. -/
theorem MarkedLink.nontrivial_over_stack_left {L : MarkedLink I B} {b : F}
    (h : (L.1 ∩ Prod.fst ⁻¹' {b}).Nontrivial) (K : MarkedLink I B) :
    ((K.stack L).1 ∩ Prod.fst ⁻¹' {b}).Nontrivial := by
  refine (h.image (f := Prod.map id Height.up)
    (Function.Injective.prodMap Function.injective_id Real.exp_injective)).mono ?_
  rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
  exact ⟨Or.inl ⟨q, hq, rfl⟩, hqb⟩

/-- A link with two points over `b` still has two points over `b` after a link `K` is stacked
on top of it. -/
theorem MarkedLink.nontrivial_over_stack_right {L : MarkedLink I B} {b : F}
    (h : (L.1 ∩ Prod.fst ⁻¹' {b}).Nontrivial) (K : MarkedLink I B) :
    ((L.stack K).1 ∩ Prod.fst ⁻¹' {b}).Nontrivial := by
  refine (h.image (f := Prod.map id Height.down)
    (Function.Injective.prodMap Function.injective_id
      (neg_injective.comp (Real.exp_injective.comp neg_injective)))).mono ?_
  rintro _ ⟨q, ⟨hq, hqb⟩, rfl⟩
  exact ⟨Or.inr ⟨q, hq, rfl⟩, hqb⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- A linear map on the skein algebra of a marked surface which vanishes on the classes of the
links with two ends over one marked point vanishes on the product of the class of such a link
with any two elements, one on each side: these classes span a two-sided ideal. -/
theorem MarkedSkeinModule.map_mul_mk_mul_eq_zero (o : Manifold.Orientation I F) {R : Type*}
    [CommRing R] {A : Rˣ} {N : Type*} [AddCommGroup N] [Module R N]
    {ε : MarkedSkeinModule o B R A →ₗ[R] N}
    (hε : ∀ L : MarkedLink I B, (∃ b ∈ B, (L.1 ∩ Prod.fst ⁻¹' {b}).Nontrivial) →
      ε (MarkedSkeinModule.mk o R A L) = 0)
    {L : MarkedLink I B} (hL : ∃ b ∈ B, (L.1 ∩ Prod.fst ⁻¹' {b}).Nontrivial)
    (y z : MarkedSkeinModule o B R A) :
    ε (y * MarkedSkeinModule.mk o R A L * z) = 0 := by
  obtain ⟨b, hb, hn⟩ := hL
  have hspan : ∀ x : MarkedSkeinModule o B R A, x ∈ Submodule.span R (Set.range
      (MarkedSkeinModule.mk o R A : MarkedLink I B → MarkedSkeinModule o B R A)) := fun x => by
    rw [MarkedSkeinModule.span_range_mk]
    exact Submodule.mem_top
  have hy := hspan y
  have hz := hspan z
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨K₁, rfl⟩ := hy
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨K₂, rfl⟩ := hz
      rw [MarkedSkeinModule.mk_mul_mk, MarkedSkeinModule.mk_mul_mk]
      exact hε _ ⟨b, hb, MarkedLink.nontrivial_over_stack_right
        (MarkedLink.nontrivial_over_stack_left hn K₁) K₂⟩
    | zero => rw [mul_zero, map_zero]
    | add u v _ _ hu hv => rw [mul_add, map_add, hu, hv, add_zero]
    | smul r u _ hu => rw [mul_smul_comm, map_smul, hu, smul_zero]
  | zero => rw [zero_mul, zero_mul, map_zero]
  | add u v _ _ hu hv => rw [add_mul, add_mul, map_add, hu, hv, add_zero]
  | smul r u _ hu => rw [smul_mul_assoc, smul_mul_assoc, map_smul, hu, smul_zero]

end Skein
