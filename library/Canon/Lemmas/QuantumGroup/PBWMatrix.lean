/-
Matrices in the basis of the elements `x_σ` of the quantum group over `ℚ(v)`.
-/
import Canon.QHolonomic.Holonomic
import Canon.QuantumGroup.PBWElement
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.PBW.Theorem
import Canon.Lemmas.RootSystem.LongestWords
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Matrices in the basis of the elements `x_σ`

Facts used to compute with the matrix of a linear operator of the quantum group over `ℚ(v)` in
the elements `x_σ` of a word, and with the filtration of the `q`-Weyl algebra:

* `QuantumGroup.repr_finsum_smul`: the coordinates of a finite combination of the members of a
  basis;
* `QuantumGroup.Uq.mk0_X_zpow_ne_one`: the parameter `v` is not a root of unity;
* `QuantumGroup.Uq.exists_basis_pbwElement_typeA_one`: in type `A₁` the elements `x_σ` of the
  one-letter word are the members of a basis;
* `QHolonomic.QWeylAlgebra.rank_map_degreeLE_lt_aleph0`: the image of the operators of degree at
  most `m` under a linear map has finite rank.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace QHolonomic

namespace QWeylAlgebra

/-- For finitely many variables, the image of the operators of degree at most `m` under a linear
map has finite rank. -/
theorem rank_map_degreeLE_lt_aleph0 {R : Type*} [CommRing R] [Nontrivial R] (q : R)
    (ι : Type*) [Finite ι] {V : Type*} [AddCommGroup V] [Module R V]
    (φ : QWeylAlgebra R q ι →ₗ[R] V) (m : ℕ) :
    Module.rank R ↥(Submodule.map φ (degreeLE q ι m)) < Cardinal.aleph0 := by
  have hfin : {x : QWeylAlgebra R q ι | ∃ l : List (ι ⊕ ι), l.length ≤ m ∧
      x = (l.map (Sum.elim (Q q) (E q))).prod}.Finite := by
    refine ((List.finite_length_le (ι ⊕ ι) m).image
      fun l => (l.map (Sum.elim (Q q) (E q))).prod).subset ?_
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, hl, rfl⟩
  have h1 : (degreeLE q ι m).FG := Submodule.fg_span hfin
  have h2 : Module.Finite R ↥(Submodule.map φ (degreeLE q ι m)) :=
    Module.Finite.iff_fg.2 (h1.map φ)
  exact Module.rank_lt_aleph0 R _

end QWeylAlgebra

end QHolonomic

namespace QuantumGroup

/-- The coordinates of a finite combination of the members of a basis. -/
theorem repr_finsum_smul {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis ι R M) (g : ι → R) (hg : (Function.support g).Finite) (j : ι) :
    b.repr (∑ᶠ i, g i • b i) j = g j := by
  classical
  have hsub : Function.support (fun i => g i • b i) ⊆ ↑hg.toFinset := by
    intro i hi
    rw [Set.Finite.coe_toFinset]
    exact fun h0 => hi (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsub, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Set.Finite.mem_toFinset,
    Function.mem_support, ne_eq, ite_not]
  split_ifs with h
  · exact h.symm
  · rfl

namespace Uq

/-- The parameter `v` of `ℚ(v)` is not a root of unity. -/
theorem mk0_X_zpow_ne_one (n : ℤ) (hn : n ≠ 0) :
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^ n ≠ 1 := by
  intro h
  have h2 : (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with hn' | hn'
    · rw [← zpow_natCast, ← hn', h]
    · rw [← zpow_natCast, ← inv_inj, ← zpow_neg, ← hn', h, inv_one]
  exact IntegrableModule.mk0_X_pow_ne_one n.natAbs (Int.natAbs_ne_zero.mpr hn) h2

/-- In type `A₁` the elements `x_σ` of the one-letter word are the members of a basis of the
quantum group over `ℚ(v)`. -/
theorem exists_basis_pbwElement_typeA_one :
    ∃ b : Module.Basis ((Fin 1 → ℕ) × (Fin 1 →₀ ℤ) × (Fin 1 → ℕ)) (RatFunc ℚ)
        (Uq (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 1))),
      ∀ σ, b σ = pbwElement (CartanDatum.typeA 1) [0] σ := by
  obtain ⟨-, -, -, b, hb⟩ := pbw_basis_of_isLongestWord (k := RatFunc ℚ)
    (CartanDatum.IsLongestWord.isFiniteType _ CartanDatum.isLongestWord_typeA_one)
    IntegrableModule.mk0_X_pow_ne_one CartanDatum.isLongestWord_typeA_one
  exact ⟨b, fun σ => hb σ.1 σ.2.1 σ.2.2⟩

end Uq

end QuantumGroup
