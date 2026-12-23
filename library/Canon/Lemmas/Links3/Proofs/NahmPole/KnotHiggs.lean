/-
The Higgs field of a potential along a knot.
-/
import Canon.Lemmas.Links3.Proofs.NahmPole.KnotRootField

/-!
# The Higgs field of a potential along a knot

The proofs on the Kapustin–Witten equations along a knot write the one-form of a potential with the
two parts of the component across the knot. It is the Higgs field of the official ansatz.

## Main results

* `Published3.Links.KnotHiggs.knotHiggs_eq`
-/

universe u

namespace Published3.Links.KnotHiggs

/-- **The Higgs field** of a potential is that of the official ansatz, with the off-diagonal
component of the same potential. -/
theorem knotHiggs_eq {n ι : Type u} [Fintype n] [DecidableEq n] [Fintype ι] (e : ι → Matrix n n ℂ)
    (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (m : ι → ℕ) (Q : KapustinWitten.Coord → Matrix n n ℂ) :
    KapustinWitten.knotHiggs e Λ m Q = knotHiggs (knotRootField Λ e m Q) Q := by
  funext z
  rw [KapustinWitten.knotHiggs, KnotAnsatz.rootField_eq, KapustinWitten.skewPart_apply,
    KapustinWitten.crossPart_apply]
  rfl

end Published3.Links.KnotHiggs
