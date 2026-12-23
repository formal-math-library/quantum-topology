import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section

open scoped TensorProduct

namespace AddCommGroup

variable (M : Type*) [AddCommGroup M]

/-- The cokernel `M^{(m)} = M / mM` of multiplication by the integer `m` on the abelian group `M`.
See more: milne-adt, Notations and Conventions, p. vii, prose.
Catalogue: nt-def-m-torsion-subgroup. -/
abbrev QuotientZSMul (m : ℤ) : Type _ :=
  M ⧸ (zsmulAddGroupHom (α := M) m).range

/-- The `m`-divisible subgroup `M_{m-div} = ⋂ₙ mⁿ M` of the abelian group `M`: the elements
divisible by every power of `m`.
See more: milne-adt, Notations and Conventions, p. vii, prose.
Catalogue: nt-def-m-primary-component. -/
def divisibleSubgroupBy (m : ℤ) : AddSubgroup M :=
  ⨅ n : ℕ, (zsmulAddGroupHom (α := M) (m ^ n)).range

/-- The divisible subgroup `M_div = ⋂_{m ≠ 0} M_{m-div}` of the abelian group `M`, in the
source's usage: the elements divisible by every nonzero integer.
See more: milne-adt, Notations and Conventions, p. vii, prose.
Catalogue: nt-def-m-primary-component. -/
def divisibleSubgroup : AddSubgroup M :=
  ⨅ (m : ℤ) (_ : m ≠ 0), divisibleSubgroupBy M m

/-- An abelian group `M` is of cofinite type if it is a torsion group and its `m`-torsion subgroup
`M_m` is finite for every nonzero integer `m`.
See more: milne-adt, Notations and Conventions, p. vii, prose.
Catalogue: nt-def-group-of-cofinite-type. -/
def IsCofiniteType : Prop :=
  IsAddTorsion M ∧ ∀ m : ℤ, m ≠ 0 → Finite (AddSubgroup.torsionBy M m)

/-- The `m`-adic completion `lim_n M/mⁿM` of the abelian group `M`, the inverse limit along the
quotient maps `M/m^{n+1}M → M/mⁿM`; it is the `(m)`-adic completion of `M` as a `ℤ`-module.
See more: milne-adt, §0, unnumbered (introduction to Proposition 0.19).
Catalogue: nt-def-m-adic-completion. -/
abbrev AdicCompletionInt (m : ℤ) : Type _ :=
  AdicCompletion (Ideal.span {m}) M

/-- The Tate module `T_m M = lim_n M_{mⁿ}` of the abelian group `M`, the inverse limit of the
`mⁿ`-torsion subgroups along multiplication by `m`, realised as the group of sequences
`(xₙ)` with `mⁿ xₙ = 0` and `m x_{n+1} = xₙ`.
See more: milne-adt, Notations and Conventions, p. vii, prose.
Catalogue: nt-con-tate-module-5. -/
def tateModule (m : ℤ) : AddSubgroup (ℕ → M) where
  carrier := {x | (∀ n, m ^ n • x n = 0) ∧ ∀ n, m • x (n + 1) = x n}
  add_mem' {x y} hx hy := ⟨fun n => by simp [smul_add, hx.1 n, hy.1 n],
    fun n => by simp [smul_add, hx.2 n, hy.2 n]⟩
  zero_mem' := ⟨fun n => by simp, fun n => by simp⟩
  neg_mem' {x} hx := ⟨fun n => by simp [hx.1 n], fun n => by simp [hx.2 n]⟩

/-- Membership in the Tate module `T_m M`.
See more: milne-adt, Notations and Conventions, p. vii, prose.
Catalogue: nt-con-tate-module-5. -/
@[simp]
theorem mem_tateModule (m : ℤ) (x : ℕ → M) :
    x ∈ tateModule M m ↔ (∀ n, m ^ n • x n = 0) ∧ ∀ n, m • x (n + 1) = x n :=
  Iff.rfl

end AddCommGroup

/-- The ring `ℤ_m = ∏_{ℓ ∈ S} ℤ_ℓ` of `S`-adic integers, for a set `S` of primes; for `S` the
primes dividing `m ≠ 0` it is the `m`-adic completion of `ℤ`.
See more: milne-adt, §0, unnumbered (introduction to Proposition 0.19).
Catalogue: nt-not-notation-z-m-and-q-m-for-a-set-of-primes-m. -/
def IntAtPrimes (S : Set Nat.Primes) : Type :=
  ∀ ℓ : S, @PadicInt (ℓ : ℕ) ⟨(ℓ : Nat.Primes).2⟩

/-- The ring structure of `ℤ_m`: the product ring.
See more: milne-adt, §0, unnumbered (introduction to Proposition 0.19).
Catalogue: nt-not-notation-z-m-and-q-m-for-a-set-of-primes-m. -/
instance IntAtPrimes.instCommRing (S : Set Nat.Primes) : CommRing (IntAtPrimes S) :=
  @Pi.commRing S (fun ℓ => @PadicInt (ℓ : ℕ) ⟨(ℓ : Nat.Primes).2⟩)
    fun ℓ => @PadicInt.instCommRing (ℓ : ℕ) ⟨(ℓ : Nat.Primes).2⟩

/-- The ring `ℚ_m = ℚ ⊗_ℤ ℤ_m` for a set `S` of primes (`= ℤ_m ⊗_ℤ ℚ`).
See more: milne-adt, §0, unnumbered (introduction to Proposition 0.19).
Catalogue: nt-not-notation-z-m-and-q-m-for-a-set-of-primes-m. -/
abbrev RatAtPrimes (S : Set Nat.Primes) : Type :=
  ℚ ⊗[ℤ] IntAtPrimes S

end
