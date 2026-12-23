import Canon.LinearAlgebra.SuperVectorSpace.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
# Tests for `SuperVectorSpace`

The structure is the same as an internal direct sum decomposition indexed by `ℤ/2` in Mathlib's
sense. Every vector is the sum of an even and an odd vector in one way only, a non-zero vector
lies in at most one part, and the dimension is the sum of the dimensions of the parts. The
standard space `k^{m|n}` has an even part of dimension `m` and an odd part of dimension `n`, and
parity reversal exchanges the parts. Two parts that are both everything, or both zero, do not
decompose a non-zero space.
-/

namespace SuperVectorSpace

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

/-! ### Comparison with Mathlib's internal direct sums -/

/-- The two elements of `ℤ/2`. -/
theorem univ_eq : (Set.univ : Set (ZMod 2)) = {0, 1} := by
  refine Set.ext fun i ↦ ⟨fun _ ↦ ?_, fun _ ↦ Set.mem_univ i⟩
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The parts of a super vector space form an internal direct sum decomposition indexed by
`ℤ/2`. -/
theorem isInternal (S : SuperVectorSpace k V) : DirectSum.IsInternal S.part :=
  (DirectSum.isInternal_submodule_iff_isCompl S.part zero_ne_one univ_eq).mpr S.isCompl

/-- An internal direct sum decomposition indexed by `ℤ/2` is a super vector space. -/
def ofIsInternal (part : ZMod 2 → Submodule k V) (h : DirectSum.IsInternal part) :
    SuperVectorSpace k V :=
  ⟨part, (DirectSum.isInternal_submodule_iff_isCompl part zero_ne_one univ_eq).mp h⟩

/-! ### First properties -/

/-- A non-zero vector lies in at most one of the two parts, so a non-zero homogeneous vector has
a well-defined degree. -/
theorem degree_unique (S : SuperVectorSpace k V) {x : V} (hx : x ≠ 0) {i j : ZMod 2}
    (hi : x ∈ S.part i) (hj : x ∈ S.part j) : i = j := by
  by_contra hij
  have h01 : x ∈ S.part 0 ⊓ S.part 1 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨hi, hj⟩
    · exact ⟨hj, hi⟩
    · exact absurd rfl hij
  rw [S.isCompl.inf_eq_bot] at h01
  exact hx ((Submodule.mem_bot k).mp h01)

/-- The zero vector lies in both parts: it is homogeneous, with no determined degree. -/
theorem zero_mem_part (S : SuperVectorSpace k V) (i : ZMod 2) : (0 : V) ∈ S.part i :=
  Submodule.zero_mem _

/-- Every vector is the sum of an even vector and an odd vector, in exactly one way. -/
theorem existsUnique_add (S : SuperVectorSpace k V) (x : V) :
    ∃! p : S.part 0 × S.part 1, (p.1 : V) + (p.2 : V) = x :=
  Submodule.existsUnique_add_of_isCompl_prod S.isCompl x

/-- The dimension of a finite-dimensional super vector space is the sum of the dimensions of its
even and odd parts. -/
theorem finrank_eq [FiniteDimensional k V] (S : SuperVectorSpace k V) :
    Module.finrank k V = Module.finrank k (S.part 0) + Module.finrank k (S.part 1) :=
  (Submodule.finrank_add_eq_of_isCompl S.isCompl).symm

/-! ### Examples -/

/-- The standard super vector space `k^{m|n}`: pairs of an `m`-tuple and an `n`-tuple, with the
pairs `(v, 0)` even and the pairs `(0, w)` odd. -/
def standard (k : Type*) [Field k] (m n : ℕ) : SuperVectorSpace k ((Fin m → k) × (Fin n → k)) where
  part i := if i = 0 then LinearMap.range (LinearMap.inl k (Fin m → k) (Fin n → k))
    else LinearMap.range (LinearMap.inr k (Fin m → k) (Fin n → k))
  isCompl := LinearMap.isCompl_range_inl_inr

/-- The even part of `k^{m|n}` has dimension `m` and its odd part has dimension `n`. -/
theorem finrank_part_standard (m n : ℕ) :
    Module.finrank k ((standard k m n).part 0) = m ∧
      Module.finrank k ((standard k m n).part 1) = n := by
  have h0 : (standard k m n).part 0 = LinearMap.range (LinearMap.inl k (Fin m → k) (Fin n → k)) :=
    rfl
  have h1 : (standard k m n).part 1 = LinearMap.range (LinearMap.inr k (Fin m → k) (Fin n → k)) :=
    rfl
  rw [h0, h1, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
    LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_fin_fun,
    Module.finrank_fin_fun]
  exact ⟨rfl, rfl⟩

/-- In `k^{1|1}` the vector `(1, 0)` is even and the vector `(0, 1)` is odd. -/
theorem mem_part_standard :
    ((fun _ ↦ 1, 0) : (Fin 1 → k) × (Fin 1 → k)) ∈ (standard k 1 1).part 0 ∧
      ((0, fun _ ↦ 1) : (Fin 1 → k) × (Fin 1 → k)) ∈ (standard k 1 1).part 1 :=
  ⟨⟨fun _ ↦ 1, rfl⟩, ⟨fun _ ↦ 1, rfl⟩⟩

/-- In `k^{1|1}` the vector `(1, 1)` lies neither in the even part nor in the odd part. -/
theorem not_mem_part_standard :
    ¬ (((fun _ ↦ 1, fun _ ↦ 1) : (Fin 1 → k) × (Fin 1 → k)) ∈ (standard k 1 1).part 0 ∨
      ((fun _ ↦ 1, fun _ ↦ 1) : (Fin 1 → k) × (Fin 1 → k)) ∈ (standard k 1 1).part 1) := by
  rintro (⟨v, hv⟩ | ⟨w, hw⟩)
  · exact zero_ne_one (congrFun (congrArg Prod.snd hv) 0)
  · exact zero_ne_one (congrFun (congrArg Prod.fst hw) 0)

/-- Every vector space is a super vector space with everything even. -/
def purelyEven (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] :
    SuperVectorSpace k V where
  part i := if i = 0 then ⊤ else ⊥
  isCompl := isCompl_top_bot

/-- In a purely even space every vector is even. -/
theorem mem_part_zero_purelyEven (x : V) : x ∈ (purelyEven k V).part 0 :=
  Submodule.mem_top

/-- Parity reversal: the even and the odd part change places. -/
def parityReversal (S : SuperVectorSpace k V) : SuperVectorSpace k V where
  part i := S.part (i + 1)
  isCompl := S.isCompl.symm

/-- Parity reversal makes the odd part even and the even part odd. -/
theorem part_parityReversal (S : SuperVectorSpace k V) :
    S.parityReversal.part 0 = S.part 1 ∧ S.parityReversal.part 1 = S.part 0 :=
  ⟨rfl, rfl⟩

/-! ### Pairs of subspaces that are not decompositions -/

/-- On a non-zero space the two parts cannot both be the whole space: the sum would not be
direct. -/
theorem not_top_top [Nontrivial V] (S : SuperVectorSpace k V) :
    ¬ (S.part 0 = ⊤ ∧ S.part 1 = ⊤) := by
  rintro ⟨h0, h1⟩
  have h := S.isCompl.inf_eq_bot
  rw [h0, h1, inf_idem] at h
  exact top_ne_bot h

/-- On a non-zero space the two parts cannot both be zero: they would not span the space. -/
theorem not_bot_bot [Nontrivial V] (S : SuperVectorSpace k V) :
    ¬ (S.part 0 = ⊥ ∧ S.part 1 = ⊥) := by
  rintro ⟨h0, h1⟩
  have h := S.isCompl.sup_eq_top
  rw [h0, h1, sup_idem] at h
  exact bot_ne_top h

end SuperVectorSpace
