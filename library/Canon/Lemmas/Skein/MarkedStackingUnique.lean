/-
The bilinear maps on the skein module of a marked surface whose value on the classes of two
links is the class of their stack.
-/
import Canon.Lemmas.Skein.BoundaryParallel

/-!
# The stacking product of a marked surface exists and is unique

The classes of the links span the Kauffman bracket skein module of a marked surface, and the
multiplication of its algebra structure sends the classes of two links to the class of their
stack.  Hence there is exactly one bilinear map on the skein module whose value on the classes
of two links `L₁` and `L₂` is the class of the link made of a copy of `L₁` at the negative
heights and a copy of `L₂` at the positive heights: the multiplication.  The same holds for the
opposite multiplication, with the two halves exchanged or with the two factors exchanged.

## Main statements

* `Skein.MarkedSkeinModule.existsUnique_bilinear_stacked`: the multiplication is the only
  bilinear map with the class of `L₂` stacked on top of `L₁` as value at the classes of `L₁`
  and `L₂`.
* `Skein.MarkedSkeinModule.existsUnique_bilinear_stacked_exchanged`,
  `Skein.MarkedSkeinModule.existsUnique_bilinear_stacked_swap`: the opposite multiplication is
  the only bilinear map with the class of `L₁` stacked on top of `L₂` as value at the classes
  of `L₁` and `L₂`.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] (o : Manifold.Orientation I F) (B : Set F)
  (R : Type*) [CommRing R] (A : Rˣ)

namespace MarkedSkeinModule

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The points of the stack of two links: a copy of the first at the negative heights and a
copy of the second at the positive heights. -/
theorem stack_coe_eq_union (L₁ L₂ : MarkedLink I B) :
    (L₁.stack L₂).1 = (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' L₁.1 ∪
      (fun p : F × ℝ => (p.1, Real.exp p.2)) '' L₂.1 := by
  show Prod.map id Height.up '' L₂.1 ∪ Prod.map id Height.down '' L₁.1 = _
  rw [union_comm]
  rfl

/-- There is exactly one bilinear map on the skein module of a marked surface whose value at
the classes of two links `L₁` and `L₂` is the class of every link made of a copy of `L₁` at the
negative heights and a copy of `L₂` at the positive heights: the multiplication of the skein
algebra. -/
theorem existsUnique_bilinear_stacked :
    ∃! μ : MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A →ₗ[R]
        MarkedSkeinModule o B R A,
      ∀ L₁ L₂ L : MarkedLink I B,
        L.1 = (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' L₁.1 ∪
          (fun p : F × ℝ => (p.1, Real.exp p.2)) '' L₂.1 →
        μ (mk o R A L₁) (mk o R A L₂) = mk o R A L := by
  refine ⟨LinearMap.mk₂ R (fun x y => x * y) (fun x x' y => add_mul x x' y)
    (fun r x y => smul_mul_assoc r x y) (fun x y y' => mul_add x y y')
    (fun r x y => mul_smul_comm r x y), fun L₁ L₂ L hL => ?_, fun ν hν => ?_⟩
  · have e : L₁.stack L₂ = L := Subtype.ext ((stack_coe_eq_union B L₁ L₂).trans hL.symm)
    exact (mk_mul_mk o R A L₁ L₂).trans (congrArg _ e)
  · refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₁, rfl⟩
    refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₂, rfl⟩
    exact (hν L₁ L₂ _ (stack_coe_eq_union B L₁ L₂)).trans (mk_mul_mk o R A L₁ L₂).symm

/-- With the two halves exchanged: there is exactly one bilinear map on the skein module of a
marked surface whose value at the classes of two links `L₁` and `L₂` is the class of every link
made of a copy of `L₁` at the positive heights and a copy of `L₂` at the negative heights: the
opposite of the multiplication of the skein algebra. -/
theorem existsUnique_bilinear_stacked_exchanged :
    ∃! μ : MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A →ₗ[R]
        MarkedSkeinModule o B R A,
      ∀ L₁ L₂ L : MarkedLink I B,
        L.1 = (fun p : F × ℝ => (p.1, Real.exp p.2)) '' L₁.1 ∪
          (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' L₂.1 →
        μ (mk o R A L₁) (mk o R A L₂) = mk o R A L := by
  refine ⟨LinearMap.mk₂ R (fun x y => y * x) (fun x x' y => mul_add y x x')
    (fun r x y => mul_smul_comm r y x) (fun x y y' => add_mul y y' x)
    (fun r x y => smul_mul_assoc r y x), fun L₁ L₂ L hL => ?_, fun ν hν => ?_⟩
  · have e : L₂.stack L₁ = L := Subtype.ext hL.symm
    exact (mk_mul_mk o R A L₂ L₁).trans (congrArg _ e)
  · refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₁, rfl⟩
    refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₂, rfl⟩
    exact (hν L₁ L₂ (L₂.stack L₁) rfl).trans (mk_mul_mk o R A L₂ L₁).symm

/-- With the two factors exchanged: there is exactly one bilinear map on the skein module of a
marked surface whose value at the classes of two links `L₂` and `L₁`, in this order, is the
class of every link made of a copy of `L₁` at the negative heights and a copy of `L₂` at the
positive heights: the opposite of the multiplication of the skein algebra. -/
theorem existsUnique_bilinear_stacked_swap :
    ∃! μ : MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A →ₗ[R]
        MarkedSkeinModule o B R A,
      ∀ L₁ L₂ L : MarkedLink I B,
        L.1 = (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' L₁.1 ∪
          (fun p : F × ℝ => (p.1, Real.exp p.2)) '' L₂.1 →
        μ (mk o R A L₂) (mk o R A L₁) = mk o R A L := by
  refine ⟨LinearMap.mk₂ R (fun x y => y * x) (fun x x' y => mul_add y x x')
    (fun r x y => mul_smul_comm r y x) (fun x y y' => add_mul y y' x)
    (fun r x y => smul_mul_assoc r y x), fun L₁ L₂ L hL => ?_, fun ν hν => ?_⟩
  · have e : L₁.stack L₂ = L := Subtype.ext ((stack_coe_eq_union B L₁ L₂).trans hL.symm)
    exact (mk_mul_mk o R A L₁ L₂).trans (congrArg _ e)
  · refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₂, rfl⟩
    refine LinearMap.ext_on (span_range_mk o R A) ?_
    rintro _ ⟨L₁, rfl⟩
    exact (hν L₁ L₂ _ (stack_coe_eq_union B L₁ L₂)).trans (mk_mul_mk o R A L₁ L₂).symm

end MarkedSkeinModule

end Skein
