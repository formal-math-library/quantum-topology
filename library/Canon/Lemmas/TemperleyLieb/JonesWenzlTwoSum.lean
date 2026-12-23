/-
The coefficients of the Jones–Wenzl element on two strands.
-/
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# The Jones–Wenzl element on two strands

It is `1 - δ⁻¹ e`, so its two coefficients add up to `1 - δ⁻¹`.

## Main results

* `TemperleyLiebB.repr_jonesWenzl_two`: the coefficients.
* `TemperleyLiebB.sum_repr_jonesWenzl_two`: the sum of the coefficients, indexed as the choices
  of a diagram on a single edge.
-/

namespace TemperleyLiebB

variable {k : Type*} [CommRing k] (δ : k)

/-- The element on two strands is `1 - δ⁻¹ e`. -/
theorem jonesWenzl_two :
    jonesWenzl k δ 2 = 1 - Ring.inverse δ • TL.gen k δ 0 (Nat.lt_succ_self 1) := by
  rw [jonesWenzl_add_two, jonesWenzl_one, TL.addStrand_one, one_mul, mul_one]
  simp

/-- The coefficients of the element on two strands. -/
theorem repr_jonesWenzl_two (D : Diagram 2 2) :
    (TL.basis k δ 2).repr (jonesWenzl k δ 2) D =
      if D = Diagram.id 2 then 1 else -Ring.inverse δ := by
  have hD : D = Diagram.id 2 ∨ D = Diagram.cupCap 0 (Nat.lt_succ_self 1) := by
    revert D
    decide
  have hne : Diagram.cupCap 0 (Nat.lt_succ_self 1) ≠ Diagram.id 2 := by decide
  rw [jonesWenzl_two, map_sub, map_smul, ← TL.basis_id, TL.gen, Module.Basis.repr_self,
    Module.Basis.repr_self]
  rcases hD with rfl | rfl
  · simp [hne]
  · simp [hne]

/-- The two coefficients of the element on two strands, summed over the diagrams on one edge. -/
theorem sum_repr_jonesWenzl_two :
    ∑ D : Fin 1 → Diagram 2 2, ∏ e, (TL.basis k δ 2).repr (jonesWenzl k δ 2) (D e) =
      1 - Ring.inverse δ := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Diagram 2 2)).symm]
  simp only [Fintype.prod_unique, Equiv.funUnique_symm_apply, uniqueElim_const,
    repr_jonesWenzl_two]
  have hu : (Finset.univ : Finset (Diagram 2 2)) =
      {Diagram.id 2, Diagram.cupCap 0 (Nat.lt_succ_self 1)} := by decide
  rw [hu, Finset.sum_pair (by decide), if_pos rfl, if_neg (by decide), sub_eq_add_neg]

end TemperleyLiebB
