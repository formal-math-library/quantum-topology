import Canon.FieldTheory.Separable.Perfect
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Irreducible

universe u v

namespace Representation

variable {k : Type u} (K : Type*) {Ks : Type*} {V : Type v} [Field k] [Field K] [Field Ks]
  [Algebra K Ks] [IsSepClosure K Ks] [AddCommGroup V] [Module k V]

/-- An irreducible module `ρ : Representation k G V` of the absolute Galois group
`G = Gal(Ks/K)` of a field `K` is *induced* if there are a nontrivial finite separable
extension `L/K` inside `Ks` (`L ≠ ⊥`, `[L : K] < ∞`) and a module `V₁` of `G₁ = Gal(Ks/L)` (the
subgroup `IntermediateField.fixingSubgroup L` of `G`) such that `V` is isomorphic to the induced
module `f_* V₁ = Ind_{G₁}^{G} V₁ = (k[G] ⊗_k V₁)_{G₁}` (Mathlib's `Representation.ind` along the
inclusion `G₁ →* G`). Irreducibility of `ρ` is part of the definition; irreducibility,
finite-dimensionality and continuity of `V₁` follow (`V₁` is a `G₁`-summand of `V`). When the
inducing module has rank one, `ρ` is *monomial*. For `K` separably closed no module is induced.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, §2.6.2, unnumbered.
Catalogue: rt-def-induced-representation. -/
def IsInducedFromExtension (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V) : Prop :=
  IsIrreducible ρ ∧
    ∃ L : IntermediateField K Ks, FiniteDimensional K L ∧ L ≠ ⊥ ∧
      ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module k W)
        (σ : Representation k L.fixingSubgroup W),
        Nonempty ((σ.ind L.fixingSubgroup.subtype).Equiv ρ)

end Representation
