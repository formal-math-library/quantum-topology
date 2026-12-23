/-
The colimit of the cables is the same for all algebras of gl2 foam homology.
-/
import Canon.StatementNotions.CabledColimit.Proofs.Independent

/-!
# The colimit of the cables does not depend on the algebra of foam homology

The cabled Khovanov homology of a framed link is formed with a lasagna algebra of the homology of
`gl₂` foams.  All such algebras have isomorphic colimits.

## Main result

* `StatementNotions.CabledColimit.nonempty_equiv`.
-/

open scoped Manifold
open FoamCat Lasagna Metric

namespace StatementNotions.CabledColimit

variable {k : Type} [Field k] [CharZero k] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
  (α : Fin m → ℤ)

/-- **The colimit of the cables is the same for all algebras of `gl₂` foam homology.** -/
theorem nonempty_equiv (K K' : {A : Theory.{0} k 2 // IsFoamKhRAlgebra A}) :
    Nonempty (CabledColimit K T α ≃ₗ[k] CabledColimit K' T α) :=
  let ⟨_, e, _⟩ := Supplements.exists_cabledColimit_equiv_cabledColimit K K' T α
  ⟨e⟩

end StatementNotions.CabledColimit
