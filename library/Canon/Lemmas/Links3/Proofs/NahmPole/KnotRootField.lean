import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Fields
import Canon.Published3.NahmPole.KnotAnsatz

/-!
# The off-diagonal component of the Higgs field along a knot

The proof on the Kapustin–Witten equations along a knot starts from the fields of the official
ansatz.

## Main results

* `Published3.Links.KnotAnsatz.rootField_eq`
-/

universe u

namespace Published3.Links.KnotAnsatz

/-- **The component across the knot** is the official one. -/
theorem rootField_eq {n ι : Type u} [Fintype n] [DecidableEq n] [Fintype ι] (e : ι → Matrix n n ℂ)
    (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (m : ι → ℕ) (Q : KapustinWitten.Coord → Matrix n n ℂ) :
    KapustinWitten.rootField e Λ m Q = knotRootField Λ e m Q := by
  funext z
  rw [KapustinWitten.rootField, knotRootField, Complex.mk_eq_add_mul_I]

end Published3.Links.KnotAnsatz
