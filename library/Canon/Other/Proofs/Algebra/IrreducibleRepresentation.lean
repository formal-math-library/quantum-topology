import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Irreducible

/-!
# Finite-dimensional irreducible representations of algebras

The equivalence classes of finite-dimensional irreducible representations of an algebra over a
field, and their dimensions.
-/

namespace Canon

variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

/-- A finite-dimensional irreducible representation of a `k`-algebra `A`: a dimension `n` and an
algebra map from `A` to the endomorphisms of `kⁿ` without invariant subspaces other than `0` and
`kⁿ`, these two being different.


-/
structure FinDimIrrep where
  /-- The dimension. -/
  dim : ℕ
  /-- The algebra map to the endomorphisms of `kⁿ`. -/
  rep : A →ₐ[k] Module.End k (Fin dim → k)
  /-- The only invariant subspaces are `0` and `kⁿ`, and they differ. -/
  isIrreducible : Representation.IsIrreducible (rep : A →* Module.End k (Fin dim → k))

variable {k A}

/-- Two finite-dimensional irreducible representations are equivalent if some linear isomorphism
intertwines them.

-/
def FinDimIrrep.IsEquivalent (ρ σ : FinDimIrrep k A) : Prop :=
  Nonempty (Representation.Equiv (ρ.rep : A →* Module.End k (Fin ρ.dim → k))
    (σ.rep : A →* Module.End k (Fin σ.dim → k)))

theorem FinDimIrrep.isEquivalent_equivalence :
    Equivalence (FinDimIrrep.IsEquivalent (k := k) (A := A)) :=
  ⟨fun _ => ⟨Representation.Equiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

variable (k A)

/-- The set of equivalence classes of finite-dimensional irreducible representations of `A`.

-/
def Irrep : Type _ :=
  Quotient (⟨FinDimIrrep.IsEquivalent, FinDimIrrep.isEquivalent_equivalence⟩ :
    Setoid (FinDimIrrep k A))

variable {k A}

/-- The class of a finite-dimensional irreducible representation. -/
def Irrep.mk (ρ : FinDimIrrep k A) : Irrep k A :=
  Quotient.mk _ ρ

/-- The dimension of an equivalence class of finite-dimensional irreducible representations.

-/
def Irrep.dim (x : Irrep k A) : ℕ :=
  Quotient.lift FinDimIrrep.dim (fun ρ σ h => by
    obtain ⟨e⟩ := (h : ρ.IsEquivalent σ)
    simpa using e.toLinearEquiv.finrank_eq) x

end Canon
