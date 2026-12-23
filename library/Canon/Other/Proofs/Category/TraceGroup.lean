import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The trace group of a preadditive category

The trace group receives every endomorphism and identifies the two composites of a pair of
morphisms between two objects; the universal trace is the map to it. It gives complexes of formal
direct sums an Euler characteristic.
-/

namespace CategoryTheory

universe u v

variable (C : Type u) [Category.{v} C] [Preadditive C]

open scoped Classical DirectSum

/-- The differences `f ≫ g - g ≫ f` of the two composites of opposite morphisms, among formal
sums of endomorphisms. -/
noncomputable def traceRelations : AddSubgroup (⨁ X : C, End X) :=
  AddSubgroup.closure (Set.range fun p : Σ (X : C) (Y : C), (X ⟶ Y) × (Y ⟶ X) =>
    DirectSum.of (fun X : C => End X) p.1 (p.2.2.1 ≫ p.2.2.2) -
      DirectSum.of (fun X : C => End X) p.2.1 (p.2.2.2 ≫ p.2.2.1))

/-- The trace group `Ξ(C)` of a preadditive category: the direct sum of the groups of
endomorphisms of all objects modulo the trace relation, that the two composites of morphisms in
opposite directions are equal.

-/
def TraceGroup : Type max u v :=
  (⨁ X : C, End X) ⧸ traceRelations C

noncomputable instance : AddCommGroup (TraceGroup C) :=
  inferInstanceAs (AddCommGroup ((⨁ X : C, End X) ⧸ traceRelations C))

variable {C}

namespace TraceGroup

/-- The universal trace: an endomorphism as a member of the trace group.

-/
noncomputable def universalTrace (X : C) : (X ⟶ X) →+ TraceGroup C :=
  (QuotientAddGroup.mk' (traceRelations C)).comp (DirectSum.of (fun X : C => End X) X)

/-- The trace relation. -/
theorem trace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    universalTrace X (f ≫ g) = universalTrace Y (g ≫ f) := by
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure ?_)
  exact ⟨⟨X, Y, f, g⟩, rfl⟩

/-- The universal Euler characteristic of a complex of formal direct sums: the alternating sum
over the degrees of the traces of the identities of the summands.



-/
noncomputable def eulerCharacteristic (K : CochainComplex (Mat_ C) ℤ) : TraceGroup C :=
  ∑ᶠ r : ℤ, (-1 : ℤˣ) ^ r • ∑ i, universalTrace ((K.X r).X i) (𝟙 _)

end TraceGroup

end CategoryTheory
