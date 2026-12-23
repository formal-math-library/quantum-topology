import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Growth of the space of shifts of a discrete function

For a function `F` on the lattice `ι → ℤ` with values in a field `K` and a unit `v` of `K`, the
operators `Q_i` (multiplication by `v ^ x i`) and `E_i` (shift of the `i`-th variable by one)
generate a `q`-Weyl algebra of operators.  This file introduces the span `shiftSpan v m F` of
the functions obtained from `F` by at most `m` applications of each `Q_i^{±1}`, `E_i^{±1}`, and
the predicate `HasGrowth v d F`: the dimension of this span is bounded by a constant times
`(m + 1) ^ d`.  For `d` equal to the number of variables this is the elementary form of
`q`-holonomicity used in the proof that coloured Jones functions are `q`-holonomic.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset
open scoped Pointwise

noncomputable section

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-- The character `x ↦ v ^ (a ⬝ x)` of the lattice `ι → ℤ`, where `a ⬝ x = ∑ i, a i * x i`. -/
def qchar (v : Kˣ) (a x : ι → ℤ) : K :=
  ((v ^ (∑ i, a i * x i) : Kˣ) : K)

/-- The character with exponent vector zero is constantly `1`. -/
theorem qchar_zero_left (v : Kˣ) (x : ι → ℤ) : qchar v 0 x = 1 := by
  simp [qchar]

/-- The character of a sum of exponent vectors is the product of the characters. -/
theorem qchar_add_left (v : Kˣ) (a a' x : ι → ℤ) :
    qchar v (a + a') x = qchar v a x * qchar v a' x := by
  simp only [qchar, Pi.add_apply, add_mul, Finset.sum_add_distrib, zpow_add, Units.val_mul]

/-- A character is multiplicative in the lattice point. -/
theorem qchar_add_right (v : Kˣ) (a x y : ι → ℤ) :
    qchar v a (x + y) = qchar v a x * qchar v a y := by
  simp only [qchar, Pi.add_apply, mul_add, Finset.sum_add_distrib, zpow_add, Units.val_mul]

/-- A character has no zero. -/
theorem qchar_ne_zero (v : Kˣ) (a x : ι → ℤ) : qchar v a x ≠ 0 :=
  Units.ne_zero _

variable [DecidableEq ι]

/-- The box of lattice points all of whose coordinates have absolute value at most `N`. -/
def box (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

/-- A lattice point lies in the box of size `N` exactly when all its coordinates have absolute value
at most `N`. -/
theorem mem_box {N : ℕ} {a : ι → ℤ} : a ∈ box ι N ↔ ∀ i, |a i| ≤ N := by
  simp [box, Fintype.mem_piFinset, abs_le]

/-- The box of size `N` in `d` variables has `(2 N + 1) ^ d` points. -/
theorem card_box (N : ℕ) : (box ι N).card = (2 * N + 1) ^ Fintype.card ι := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
  congr 1
  omega

/-- The boxes grow with their size. -/
theorem box_mono {N N' : ℕ} (h : N ≤ N') : box ι N ⊆ box ι N' := by
  intro a ha
  rw [mem_box] at ha ⊢
  exact fun i => (ha i).trans (by exact_mod_cast h)

/-- The origin lies in every box. -/
theorem zero_mem_box (N : ℕ) : (0 : ι → ℤ) ∈ box ι N := by
  simp [mem_box]

/-- The sum of a point of the box of size `N` and a point of the box of size `N'` lies in the box of
size `N + N'`. -/
theorem add_mem_box {N N' : ℕ} {a a' : ι → ℤ} (ha : a ∈ box ι N) (ha' : a' ∈ box ι N') :
    a + a' ∈ box ι (N + N') := by
  rw [mem_box] at ha ha' ⊢
  intro i
  have := abs_add_le (a i) (a' i)
  have h1 := ha i
  have h2 := ha' i
  push_cast
  simp only [Pi.add_apply]
  linarith

/-- The finite set of characters of degree at most `N`. -/
def charSet (v : Kˣ) (ι : Type*) [Fintype ι] [DecidableEq ι] [DecidableEq ((ι → ℤ) → K)] (N : ℕ) :
    Finset ((ι → ℤ) → K) :=
  (box ι N).image (qchar v)

open Classical in
/-- The span of the characters of degree at most `N`: the Laurent polynomials in the functions
`x ↦ v ^ x i` whose exponents have absolute value at most `N`. -/
def polySpan (v : Kˣ) (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Submodule K ((ι → ℤ) → K) :=
  Submodule.span K (charSet v ι N : Set ((ι → ℤ) → K))

/-- A character whose exponent vector lies in the box of size `N` is a Laurent polynomial of degree
at most `N`. -/
theorem qchar_mem_polySpan (v : Kˣ) {N : ℕ} {a : ι → ℤ} (ha : a ∈ box ι N) :
    qchar v a ∈ polySpan v ι N := by
  classical
  exact Submodule.subset_span (by simp only [charSet, coe_image, Set.mem_image, mem_coe]; exact ⟨a, ha, rfl⟩)

/-- The spaces of Laurent polynomials of bounded degree grow with the bound. -/
theorem polySpan_mono (v : Kˣ) {N N' : ℕ} (h : N ≤ N') : polySpan v ι N ≤ polySpan v ι N' := by
  classical
  exact Submodule.span_mono (by
    simp only [charSet, coe_image]
    exact Set.image_mono (by exact_mod_cast box_mono h))

/-- The constant function `1` is a Laurent polynomial of every degree bound. -/
theorem one_mem_polySpan (v : Kˣ) (N : ℕ) : (1 : (ι → ℤ) → K) ∈ polySpan v ι N := by
  have h := qchar_mem_polySpan v (zero_mem_box (ι := ι) N)
  have h1 : qchar v (0 : ι → ℤ) = 1 := by
    funext x
    simp [qchar_zero_left]
  rwa [h1] at h

/-- The product of the spaces of Laurent polynomials of degrees at most `N` and `N'` lies in the
space of degree at most `N + N'`. -/
theorem polySpan_mul_le (v : Kˣ) (N N' : ℕ) :
    polySpan v ι N * polySpan v ι N' ≤ polySpan v ι (N + N') := by
  classical
  rw [polySpan, polySpan, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, g, hg, rfl⟩
  simp only [charSet, coe_image, Set.mem_image, mem_coe] at hf hg
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨a', ha', rfl⟩ := hg
  have : qchar v a * qchar v a' = qchar v (a + a') := by
    funext x
    simp [qchar_add_left]
  show qchar v a * qchar v a' ∈ _
  rw [this]
  exact qchar_mem_polySpan v (add_mem_box ha ha')

/-- The product of Laurent polynomials of degrees at most `N` and `N'` has degree at most
`N + N'`. -/
theorem mul_mem_polySpan (v : Kˣ) {N N' : ℕ} {f g : (ι → ℤ) → K} (hf : f ∈ polySpan v ι N)
    (hg : g ∈ polySpan v ι N') : f * g ∈ polySpan v ι (N + N') :=
  polySpan_mul_le v N N' (Submodule.mul_mem_mul hf hg)

/-- The space of the functions `p * Φ` with `p` a Laurent polynomial of degree at most `N` in
the `v ^ x i` and `Φ` in the span of the finite set `S`. -/
def twistSpan (v : Kˣ) (N : ℕ) (S : Finset ((ι → ℤ) → K)) : Submodule K ((ι → ℤ) → K) :=
  polySpan v ι N * Submodule.span K (S : Set ((ι → ℤ) → K))

/-- The spaces `twistSpan v N S` grow with the degree bound `N`. -/
theorem twistSpan_mono_left (v : Kˣ) {N N' : ℕ} (h : N ≤ N') (S : Finset ((ι → ℤ) → K)) :
    twistSpan v N S ≤ twistSpan v N' S :=
  mul_le_mul' (polySpan_mono v h) le_rfl

/-- The product of a Laurent polynomial of degree at most `N` and a member of `S` lies in
`twistSpan v N S`. -/
theorem mul_mem_twistSpan (v : Kˣ) {N : ℕ} {S : Finset ((ι → ℤ) → K)} {p Φ : (ι → ℤ) → K}
    (hp : p ∈ polySpan v ι N) (hΦ : Φ ∈ S) : p * Φ ∈ twistSpan v N S :=
  Submodule.mul_mem_mul hp (Submodule.subset_span hΦ)

/-- Multiplying `twistSpan v N' S` by Laurent polynomials of degree at most `N` lands in
`twistSpan v (N + N') S`. -/
theorem polySpan_mul_twistSpan_le (v : Kˣ) (N N' : ℕ) (S : Finset ((ι → ℤ) → K)) :
    polySpan v ι N * twistSpan v N' S ≤ twistSpan v (N + N') S := by
  rw [twistSpan, ← mul_assoc]
  exact mul_le_mul' (polySpan_mul_le v N N') le_rfl

open Classical in
/-- The product of two spaces `twistSpan` lies in the space `twistSpan` of the sum of the degree
bounds and the pointwise product of the two finite sets. -/
theorem twistSpan_mul_le (v : Kˣ) (N N' : ℕ) (S S' : Finset ((ι → ℤ) → K)) :
    twistSpan v N S * twistSpan v N' S' ≤ twistSpan v (N + N') (S * S') := by
  rw [twistSpan, twistSpan, twistSpan, mul_mul_mul_comm, Submodule.span_mul_span,
    ← Finset.coe_mul]
  exact mul_le_mul' (polySpan_mul_le v N N') le_rfl

open Classical in
/-- The dimension of `twistSpan v N S` is at most `(2 N + 1) ^ d` times the number of elements of
`S`, with `d` the number of variables. -/
theorem finrank_twistSpan_le (v : Kˣ) (N : ℕ) (S : Finset ((ι → ℤ) → K)) :
    Module.finrank K (twistSpan v N S) ≤ (2 * N + 1) ^ Fintype.card ι * S.card := by
  rw [twistSpan, polySpan, Submodule.span_mul_span, ← Finset.coe_mul]
  refine (finrank_span_finset_le_card _).trans ?_
  refine (Finset.card_mul_le).trans ?_
  gcongr
  exact (Finset.card_image_le).trans (card_box N).le

/-- The spaces `twistSpan v N S` are finite-dimensional. -/
theorem finiteDimensional_twistSpan (v : Kˣ) (N : ℕ) (S : Finset ((ι → ℤ) → K)) :
    FiniteDimensional K (twistSpan v N S) := by
  classical
  rw [twistSpan, polySpan, Submodule.span_mul_span, ← Finset.coe_mul]
  exact FiniteDimensional.span_finset _ _

/-- The span of the functions `x ↦ v ^ (a ⬝ x) * F (x + b)` for `a`, `b` in the box of size
`m`: the image of `F` under the operators of degree at most `m` in each `Q_i^{±1}`,
`E_i^{±1}`. -/
def shiftSpan (v : Kˣ) (m : ℕ) (F : (ι → ℤ) → K) : Submodule K ((ι → ℤ) → K) :=
  Submodule.span K
    {g | ∃ a b : ι → ℤ, a ∈ box ι m ∧ b ∈ box ι m ∧ g = fun x => qchar v a x * F (x + b)}

/-- `HasGrowth v d F`: the spaces `shiftSpan v m F` have dimension at most a constant times
`(m + 1) ^ d`.  With `d` the number of variables, this is an elementary form of the statement
that `F` is `q`-holonomic. -/
def HasGrowth (v : Kˣ) (d : ℕ) (F : (ι → ℤ) → K) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, Module.finrank K (shiftSpan v m F) ≤ C * (m + 1) ^ d

/-- If every translate of `F` by a point of the box of size `m` lies in `twistSpan v N S`, then
`shiftSpan v m F` lies in `twistSpan v (m + N) S`. -/
theorem shiftSpan_le_twistSpan (v : Kˣ) {m N : ℕ} {F : (ι → ℤ) → K}
    {S : Finset ((ι → ℤ) → K)}
    (h : ∀ b ∈ box ι m, (fun x => F (x + b)) ∈ twistSpan v N S) :
    shiftSpan v m F ≤ twistSpan v (m + N) S := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, b, ha, hb, rfl⟩
  have h1 : (fun x => qchar v a x * F (x + b)) = qchar v a * fun x => F (x + b) := rfl
  rw [h1]
  exact polySpan_mul_twistSpan_le v m N S
    (Submodule.mul_mem_mul (qchar_mem_polySpan v ha) (h b hb))

end QHolonomic

end
