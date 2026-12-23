import Canon.NumberTheory.LocalField.GaloisModule

universe u v

namespace Representation.Sanity

open Representation

/-- Over a separably closed field `K` (so `Ks = K` and `G_K` is trivial) no module of `G_K` is
induced: there is no nontrivial extension `L/K` inside `Ks`. In particular the trivial
one-dimensional module, which is irreducible, is primitive.
Catalogue: rt-def-induced-representation. -/
theorem not_isInducedFromExtension_of_isSepClosed {k : Type u} (K : Type*) {V : Type v}
    [Field k] [Field K] [IsSepClosed K] [AddCommGroup V] [Module k V]
    (ρ : Representation k (Field.absoluteGaloisGroupOf K K) V) :
    ¬ IsInducedFromExtension K ρ := by
  rintro ⟨-, L, -, hL, -⟩
  exact hL (eq_bot_iff.2 fun x _ => IntermediateField.mem_bot.2 ⟨x, rfl⟩)

/-- The zero module (any representation on a subsingleton space) is not induced, whatever the
field `K`: induced modules are irreducible, and the zero module is not, although it is the
induction of the zero module of any `G₁`.
Catalogue: rt-def-induced-representation. -/
theorem not_isInducedFromExtension_of_subsingleton {k : Type u} (K : Type*) {Ks : Type*}
    {V : Type v} [Field k] [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    [AddCommGroup V] [Module k V] [Subsingleton V]
    (ρ : Representation k (Field.absoluteGaloisGroupOf K Ks) V) :
    ¬ IsInducedFromExtension K ρ := by
  rintro ⟨h, -⟩
  rw [irreducible_iff_isSimpleModule_asModule] at h
  obtain ⟨x, y, hxy⟩ := (IsSimpleModule.nontrivial
    (MonoidAlgebra k (Field.absoluteGaloisGroupOf K Ks)) ρ.asModule).exists_pair_ne
  exact hxy (Subsingleton.elim (α := V) x y)

/-- The induction `Ind_{G₁}^{G} σ` of a module `σ` of `G₁ = Gal(Ks/L)`, for any nontrivial finite
extension `L/K` inside `Ks` (not necessarily Galois), is induced as soon as it is irreducible.
Catalogue: rt-def-induced-representation. -/
theorem isInducedFromExtension_ind {k K Ks W : Type u} [Field k] [Field K] [Field Ks]
    [Algebra K Ks] [IsSepClosure K Ks] [AddCommGroup W] [Module k W]
    (L : IntermediateField K Ks) [FiniteDimensional K L] (hL : L ≠ ⊥)
    (σ : Representation k L.fixingSubgroup W)
    (h : IsIrreducible (σ.ind L.fixingSubgroup.subtype)) :
    IsInducedFromExtension K (σ.ind L.fixingSubgroup.subtype) :=
  ⟨h, L, inferInstance, hL, W, inferInstance, inferInstance, σ, ⟨Equiv.refl _⟩⟩

end Representation.Sanity
