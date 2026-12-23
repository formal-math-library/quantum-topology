import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.NumberTheory.Ostrowski
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# The rational numbers with the `2`-adic absolute value

The field `ℚ` with the `2`-adic absolute value, as the normed field
`WithAbs (Rat.AbsoluteValue.padic 2)`: its norm is ultrametric, `2` has norm `1 / 2`, and it is
not complete.
-/

namespace RationalTwoAdic

/-- The norm of `2` is `1 / 2`. -/
theorem norm_two : ‖WithAbs.toAbs (Rat.AbsoluteValue.padic 2) (2 : ℚ)‖ = 2⁻¹ := by
  rw [WithAbs.norm_toAbs_eq, Rat.AbsoluteValue.padic_eq_padicNorm,
    show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
  norm_num

/-- The `2`-adic norm of the rational numbers is ultrametric. -/
theorem isUltrametricDist : IsUltrametricDist (WithAbs (Rat.AbsoluteValue.padic 2)) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
    (R := WithAbs (Rat.AbsoluteValue.padic 2)) fun n => ?_
  have h := Rat.AbsoluteValue.padic_le_one 2 (n : ℤ)
  have hn : ((n : ℕ) : WithAbs (Rat.AbsoluteValue.padic 2)) =
      WithAbs.toAbs _ (((n : ℤ) : ℚ)) := rfl
  rw [hn, WithAbs.norm_toAbs_eq]
  exact h

/-- The rational numbers are not complete for the `2`-adic absolute value: they are countable
and have no isolated point. -/
theorem not_completeSpace : ¬ CompleteSpace (WithAbs (Rat.AbsoluteValue.padic 2)) := by
  intro hc
  have hcount : Countable (WithAbs (Rat.AbsoluteValue.padic 2)) :=
    (WithAbs.ofAbs_injective _).countable
  let _ : NontriviallyNormedField (WithAbs (Rat.AbsoluteValue.padic 2)) :=
    { (inferInstance : NormedField (WithAbs (Rat.AbsoluteValue.padic 2))) with
      non_trivial := ⟨(WithAbs.toAbs (Rat.AbsoluteValue.padic 2) (2 : ℚ))⁻¹, by
        rw [norm_inv, norm_two]
        norm_num⟩ }
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : WithAbs (Rat.AbsoluteValue.padic 2) => ({x} : Set _))
    (fun _ => isClosed_singleton) (Set.iUnion_of_singleton _)
  rw [interior_singleton] at hx
  exact Set.not_nonempty_empty hx

end RationalTwoAdic
