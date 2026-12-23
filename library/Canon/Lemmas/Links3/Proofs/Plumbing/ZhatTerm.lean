import Canon.Lemmas.Plumbing.ZhatLattice
import Canon.Published3.Plumbing.ZhatTerm

/-!
# The terms of the lattice sum of a plumbing

## Main results

* `Published3.Links.ZhatTerm.latticeTerm_eq`: the terms are the official ones.
-/

namespace Published3.Links.ZhatTerm

/-- The term of a vector in the lattice sum for the q-series of a plumbing graph. -/
theorem latticeTerm_eq {s : ℕ} (Γ : Plumbing.Graph s) (τ : ℂ) (l : Fin s → ℤ) :
    Γ.latticeTerm τ l = zhatTerm Γ τ l :=
  rfl

end Published3.Links.ZhatTerm
