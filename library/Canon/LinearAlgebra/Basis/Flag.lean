import Canon.LinearAlgebra.Basis.Elementary
import Mathlib.LinearAlgebra.Basis.Flag

namespace Module.Basis

section Adapted

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

/-- A basis `e_1, …, e_n` of `M` is adapted to a flag `F : M ⊃ V^1 ⊃ ⋯ ⊃ V^r ⊃ 0`, given as the
family `F`, if every member of `F` is spanned by an initial segment `e_1, …, e_{d_i}` of the
basis, i.e. is `b.flag k` for some `k`. The family is not required to be a flag; any family
adapted to some basis is a chain.

See more: Clay Math. Proc. 4 (Milne, *Introduction to Shimura Varieties*), Aside 2.3, p. 281.
See more: Milne, *Introduction to Shimura Varieties*, Aside 2.3 (part), p. 24.
Catalogue: nt-def-basis-adapted-to-a-flag. -/
def IsAdaptedTo (b : Basis (Fin n) R M) {κ : Type*} (F : κ → Submodule R M) : Prop :=
  ∀ i, F i ∈ Set.range b.flag

end Adapted

section Primordial

variable {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- An element `w` of a subspace `W` is primordial relative to the basis `b` if `w ≠ 0`, its
support `J(w) = (b.repr w).support` is minimal for inclusion among the supports of the nonzero
elements of `W`, and at least one coefficient of `w` in the basis is `1`.

Original citation: Milne, Class Field Theory, §Primordial.
See more: Wikipedia, Primordial element (algebra).
Catalogue: nt-def-primordial-element. -/
def IsPrimordial (b : Basis ι K V) (W : Submodule K V) (w : V) : Prop :=
  w ∈ W ∧ w ≠ 0 ∧
    Minimal (fun s : Finset ι => ∃ w' ∈ W, w' ≠ 0 ∧ (b.repr w').support = s)
      (b.repr w).support ∧
    ∃ i, b.repr w i = 1

end Primordial

end Module.Basis
