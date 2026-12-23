import Canon.LanglandsStatement.Satake.ConvolutionStructure

/-!
# Sums of intersection cohomology objects

An object of the Satake category that is a finite direct sum of intersection cohomology objects has
one of them as a direct summand, unless it is zero.  An additive functor that vanishes on these
objects vanishes on the sum.

## Main results

* `LanglandsStatement.MatrixRealisation.IsSumOfIntersectionCohomology.exists_retract`: summands.
* `LanglandsStatement.MatrixRealisation.IsSumOfIntersectionCohomology.isZero_obj`: functors.
-/

universe u

open CategoryTheory Limits

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X} {A : ρ.SatakeCategory P}

/-- **A sum that is not zero** has an intersection cohomology object as a direct summand. -/
theorem IsSumOfIntersectionCohomology.exists_retract (h : ρ.IsSumOfIntersectionCohomology P A)
    (hA : ¬ IsZero A) : ∃ l B, P.IsDominant l ∧ ρ.IsIntersectionCohomologySystem P l B ∧
      Nonempty (Retract B A) := by
  obtain ⟨r, l, B, hB, b, rfl, ⟨hb⟩⟩ := h
  obtain ⟨j⟩ : Nonempty (Fin r) := by
    by_contra hr
    rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb] at hA
    exact hA (Finset.sum_eq_zero fun j _ => (hr ⟨j⟩).elim)
  exact ⟨l j, B j, (hB j).1, (hB j).2, ⟨⟨b.ι j, b.π j, bicone_ι_π_self b j⟩⟩⟩

/-- **An additive functor vanishes on a sum** if it does on intersection cohomology objects. -/
theorem IsSumOfIntersectionCohomology.isZero_obj {C : Type*} [Category* C] [Preadditive C]
    (h : ρ.IsSumOfIntersectionCohomology P A) (F : ρ.SatakeCategory P ⥤ C) [F.Additive]
    (hF : ∀ l B, P.IsDominant l → ρ.IsIntersectionCohomologySystem P l B → IsZero (F.obj B)) :
    IsZero (F.obj A) := by
  obtain ⟨r, l, B, hB, b, rfl, ⟨hb⟩⟩ := h
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← IsBilimit.total hb, F.map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [F.map_comp, (hF _ _ (hB j).1 (hB j).2).eq_of_tgt (F.map (b.π j)) 0, zero_comp]

end LanglandsStatement.MatrixRealisation
