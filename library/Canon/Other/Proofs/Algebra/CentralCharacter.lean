import Canon.Other.Proofs.Algebra.IrreducibleRepresentation
import Canon.Other.Proofs.Lemmas.Algebra.Schur
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer

/-!
# Central characters

The central character of a representation of an algebra, and the map it gives on classes of
finite-dimensional irreducible representations over an algebraically closed field.
-/

namespace Canon

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The algebra map `τ` from the centre to the field is the central character of the representation
`ρ`: every central element `z` acts as the scalar `τ z`.


-/
def IsCentralCharacter {V : Type*} [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V)
    (τ : Subalgebra.center k A →ₐ[k] k) : Prop :=
  ∀ z : Subalgebra.center k A, ρ (z : A) = algebraMap k (Module.End k V) (τ z)

/-- A finite-dimensional irreducible representation over an algebraically closed field has
exactly one central character. -/
theorem FinDimIrrep.existsUnique_isCentralCharacter [IsAlgClosed k] (ρ : FinDimIrrep k A) :
    ∃! τ : Subalgebra.center k A →ₐ[k] k, IsCentralCharacter ρ.rep τ :=
  let ⟨τ, hτ⟩ := exists_algHom_center ρ.isIrreducible
  ⟨τ, hτ, fun _ h => algHom_center_eq_of_equiv ρ.isIrreducible (Representation.Equiv.refl _) h hτ⟩

/-- The central character map, from classes of finite-dimensional irreducible representations over
an algebraically closed field to algebra maps from the centre to the field: the unique `τ` such
that every central `z` acts as `τ z`.

-/
noncomputable def Irrep.centralCharacter [IsAlgClosed k] (x : Irrep k A) :
    Subalgebra.center k A →ₐ[k] k :=
  Quotient.lift (fun ρ => Classical.choose (FinDimIrrep.existsUnique_isCentralCharacter ρ))
    (fun ρ σ h => (h : ρ.IsEquivalent σ).elim fun e =>
      algHom_center_eq_of_equiv σ.isIrreducible e
        (Classical.choose_spec ρ.existsUnique_isCentralCharacter).1
        (Classical.choose_spec σ.existsUnique_isCentralCharacter).1) x

end Canon
