/-
The classical shadow of a class of irreducible representations as the kernel of a central character.
-/
import Canon.RepresentationTheory.ClassicalShadow

/-!
# The classical shadow and the central character

The classical shadow of a class of irreducible representations is the kernel of the central
character of the class, and of every central character of a representation in the class.

* `MatrixRep.Irrep.classicalShadow_mk`: the classical shadow of the class of an irreducible
  representation with central character `τ` is the kernel of `τ`.
* `MatrixRep.Irrep.classicalShadow_eq_kerMaximal`: the classical shadow of a class is the kernel
  of its central character.
-/

namespace MatrixRep

namespace Irrep

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- The classical shadow of the class of an irreducible representation `ρ` with central character
`τ` is the kernel of `τ`. -/
theorem classicalShadow_mk [IsAlgClosed k] {n : ℕ} (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (h : IsIrreducible ρ) (τ : Subalgebra.center k R →ₐ[k] k) (hτ : HasCentralCharacter ρ τ) :
    (mk ρ h).classicalShadow = AlgHom.kerMaximal k (Subalgebra.center k R) τ := by
  obtain ⟨τ', hm, hτ'⟩ := Classical.choose_spec (existsUnique_classicalShadow (mk ρ h)).exists
  rw [show (mk ρ h).classicalShadow = AlgHom.kerMaximal k (Subalgebra.center k R) τ' from hm,
    HasCentralCharacter.unique h.1 (hτ' n ρ h rfl) hτ]

/-- The classical shadow of a class of irreducible representations is the kernel of the central
character of the class. -/
theorem classicalShadow_eq_kerMaximal [IsAlgClosed k] (x : Irrep k R) :
    x.classicalShadow = AlgHom.kerMaximal k (Subalgebra.center k R) x.centralCharacter := by
  obtain ⟨n, ρ, h, rfl⟩ := exists_mk_eq x
  exact classicalShadow_mk ρ h _
    (Classical.choose_spec (existsUnique_centralCharacter (mk ρ h)).exists n ρ h rfl)

end Irrep

end MatrixRep
