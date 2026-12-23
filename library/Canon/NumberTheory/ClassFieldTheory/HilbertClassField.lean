import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification

open scoped nonZeroDivisors

namespace NumberField

namespace InfinitePlace

variable {K : Type*} [Field K]

/-- An element `a` of `K` is positive at the real prime `v` if `σ(a) > 0` for the real embedding
`σ : K → ℝ` of `v` (`embedding_of_isReal hv`). The inequality is strict: `0` is positive at no real
prime.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Kedlaya, Notes on class field theory, Definitions 2.1.2, 2.2.3; Sharifi, Algebraic Number
Theory, Definition 12.1.4; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-def-positive-at-a-real-prime. -/
def IsPositiveAt {v : InfinitePlace K} (hv : v.IsReal) (a : K) : Prop :=
  0 < embedding_of_isReal hv a

variable (L : Type*) [Field L] [Algebra K L]

/-- A real prime `v` of `K` splits in the extension `L / K` if every prime of `L` lying over it is
real. The definition requires `v` to be real: a complex place does not split.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Kedlaya, Notes on class field theory, Definitions 2.1.2, 2.2.3; Sharifi, Algebraic Number
Theory, Definition 12.1.4; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-def-splitting-and-ramification-of-a-real-prime-in-an-extension. -/
def IsSplitIn (v : InfinitePlace K) : Prop :=
  v.IsReal ∧ ∀ w : InfinitePlace L, w.comap (algebraMap K L) = v → w.IsReal

/-- A real prime `v` of `K` ramifies in the extension `L / K` if it does not split, i.e. some prime
of `L` lying over it is complex. A complex place does not ramify.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Kedlaya, Notes on class field theory, Definitions 2.1.2, 2.2.3; Sharifi, Algebraic Number
Theory, Definition 12.1.4; Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-def-splitting-and-ramification-of-a-real-prime-in-an-extension. -/
def IsRamifiedIn (v : InfinitePlace K) : Prop :=
  v.IsReal ∧ ¬v.IsSplitIn L

end InfinitePlace

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The (finite) extension `L / K` of number fields is unramified at all
primes of `K`: every nonzero prime of `𝓞 L` has ramification index `1` over `𝓞 K`, and every real
prime of `K` splits in `L` (every real embedding of `K` extends only to real embeddings of `L`).
The predicate is stated for any field extension (`𝓞` the integral closure of `ℤ`); the usual
case is that of number fields.
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Kedlaya, Notes on class field theory, Definition 2.1.2.
Catalogue: nt-def-unramified-extension-6. -/
def IsUnramifiedEverywhere : Prop :=
  (∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 K) = 1) ∧
    ∀ v : InfinitePlace K, v.IsReal → v.IsSplitIn L

variable {K} in
/-- Let `H` be a subgroup of the ideal class group `C` of `K` and `H~` its preimage in the group
`I` of fractional ideals. A finite unramified abelian extension `L` of `K` is a class field for `H`
if the nonzero prime ideals of `𝓞 K` splitting (completely: `e = f = 1` at every prime above) in
`L` are exactly those in `H~`. The predicate includes that `L / K` is abelian and unramified
(`IsUnramifiedEverywhere`, at the real primes too).
Original citation: Milne (2020), Class Field Theory, p. 4.
See more: Kedlaya, Notes on class field theory, Definition 2.1.2.
Catalogue: nt-def-class-field-2. -/
def IsClassFieldFor (H : Subgroup (ClassGroup (𝓞 K))) : Prop :=
  IsUnramifiedEverywhere K L ∧ IsAbelianGalois K L ∧
    ∀ (p : Ideal (𝓞 K)) (_ : p.IsPrime) (hp : p ≠ ⊥),
      (∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p →
          P.ramificationIdx (𝓞 K) = 1 ∧ P.inertiaDeg (𝓞 K) = 1) ↔
        FractionalIdeal.mk0 K ⟨p, mem_nonZeroDivisors_of_ne_zero hp⟩ ∈
          H.comap (ClassGroup.mk K)

end NumberField
