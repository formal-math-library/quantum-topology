/-
Automorphisms of the homology of a finite complex with classes, modulo signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.ClassComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.SignedAutomorphisms

/-!
# Automorphisms of the groups of finite complexes

The homology of a complex with a finite basis is finitely generated and has finitely many signs, so
its automorphisms modulo signs are a residually finite group.

## Main results

* `RefinedNotions.SignedNaturality.ClassComplex.residuallyFinite_aut`.
-/

open CategoryTheory

namespace RefinedNotions.SignedNaturality.ClassComplex

variable (C : ClassComplex) [Finite C.basis]

/-- A complex with a finite basis has finitely many signs. -/
theorem finite_signs : Finite C.signs := by
  have : Finite (C.basis → ℤˣ) := Pi.finite
  refine Set.Finite.subset (Set.finite_range fun ε : {ε // C.IsClassSign ε} =>
    ε.2.isMarkedMap.map.toAddMonoidHom) ?_
  rintro δ ⟨ε, h, hδ⟩
  exact ⟨⟨ε, h⟩, AddMonoidHom.ext fun x => (hδ x).symm⟩

/-- **Automorphisms** of the homology of a finite complex are residually finite. -/
theorem residuallyFinite_aut : Group.ResiduallyFinite (Aut C.group) := by
  have : Module.Finite ℤ C.group.carrier := inferInstanceAs (Module.Finite ℤ C.Homology)
  have : Finite C.group.signs := C.finite_signs
  exact C.group.residuallyFinite_aut

end RefinedNotions.SignedNaturality.ClassComplex
