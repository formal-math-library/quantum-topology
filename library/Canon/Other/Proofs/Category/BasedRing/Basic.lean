import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Based rings and fusion rings

A `ℤ₊`-ring is a ring with a distinguished `ℤ`-basis in which all structure constants are
non-negative. A based ring has in addition an involution of the index set which induces an
anti-involution of the ring and computes the pairing `τ (x * y)`, where `τ` adds up the
coefficients at the basis elements occurring in `1`. Being based is a property of the basis, so
all notions below are predicates on a `Module.Basis ι ℤ A`.

## Main definitions

* `Canon.IsZPlusBasis`, `Canon.IsZPlusRing`, `Canon.IsUnitalZPlusRing`;
* `Canon.IsBasedRing`, `Canon.IsMultifusionRing`, `Canon.IsFusionRing`;
* `Canon.BasedRingEquiv`: a ring isomorphism which carries one basis onto the other;
* `Canon.IsBasedRing.dual`: the involution of a based ring.
-/

noncomputable section

namespace Canon

open Module

variable {ι ι' A A' : Type*} [Ring A] [Ring A']

/-- A basis of a ring over the integers is a `ℤ₊`-basis when the product of two basis elements
is a combination of basis elements with non-negative coefficients.

-/
def IsZPlusBasis (b : Basis ι ℤ A) : Prop :=
  ∀ i j k, 0 ≤ b.repr (b i * b j) k

/-- A ring with a fixed basis is a `ℤ₊`-ring when the basis is a `ℤ₊`-basis and the coefficients
of `1` are non-negative.

-/
structure IsZPlusRing (b : Basis ι ℤ A) : Prop where
  /-- The structure constants are non-negative. -/
  isZPlusBasis : IsZPlusBasis b
  /-- The coefficients of `1` are non-negative. -/
  repr_one_nonneg : ∀ k, 0 ≤ b.repr 1 k

/-- A `ℤ₊`-ring is unital when `1` is itself one of the basis elements.

-/
structure IsUnitalZPlusRing (b : Basis ι ℤ A) : Prop extends IsZPlusRing b where
  /-- Some basis element equals `1`. -/
  one_mem_basis : ∃ i, b i = 1

open scoped Classical in
/-- The functional `τ`: it sends a basis element to `1` if that element occurs in the expansion
of `1`, and to `0` otherwise.

-/
def unitTrace (b : Basis ι ℤ A) : A →ₗ[ℤ] ℤ :=
  b.constr ℤ fun i => if b.repr 1 i ≠ 0 then 1 else 0

open scoped Classical in
/-- An involution `σ` of the index set exhibits the based structure of a `ℤ₊`-ring when its
linear extension reverses products and `τ (b i * b j)` is `1` for `i = σ j` and `0` otherwise.

-/
structure IsBasedInvolution (b : Basis ι ℤ A) (σ : ι → ι) : Prop where
  /-- `σ` is an involution. -/
  involutive : Function.Involutive σ
  /-- The linear extension of `σ` reverses products of basis elements. -/
  constr_mul : ∀ i j, b.constr ℤ (fun k => b (σ k)) (b i * b j) = b (σ j) * b (σ i)
  /-- The pairing of two basis elements detects whether they are dual. -/
  unitTrace_mul : ∀ i j, unitTrace b (b i * b j) = if i = σ j then 1 else 0

/-- A based ring: a `ℤ₊`-ring whose basis admits an involution that induces an anti-involution
and computes the pairing given by `τ`. The basis may be infinite and `1` need not belong to it.

-/
structure IsBasedRing (b : Basis ι ℤ A) : Prop extends IsZPlusRing b where
  /-- The involution; it is unique by `IsBasedInvolution.eq`. -/
  exists_involution : ∃ σ, IsBasedInvolution b σ

/-- A multifusion ring is a based ring of finite rank.

-/
structure IsMultifusionRing (b : Basis ι ℤ A) : Prop extends IsBasedRing b where
  /-- The rank is finite. -/
  finite : Finite ι

/-- A fusion ring is a based ring of finite rank in which `1` is a basis element.

-/
structure IsFusionRing (b : Basis ι ℤ A) : Prop extends IsMultifusionRing b where
  /-- Some basis element equals `1`. -/
  one_mem_basis : ∃ i, b i = 1

/-- An isomorphism of based rings: a ring isomorphism which maps the distinguished basis of the
source bijectively onto that of the target. It makes sense for any two rings with `ℤ`-bases and
carries a based structure on one to a based structure on the other.


-/
@[ext]
structure BasedRingEquiv (b : Basis ι ℤ A) (b' : Basis ι' ℤ A') extends A ≃+* A' where
  /-- The bijection of the index sets. -/
  indexEquiv : ι ≃ ι'
  /-- Basis elements go to the corresponding basis elements. -/
  map_basis : ∀ i, toRingEquiv (b i) = b' (indexEquiv i)

variable {b : Basis ι ℤ A}

theorem unitTrace_apply (b : Basis ι ℤ A) (i : ι) [Decidable (b.repr 1 i ≠ 0)] :
    unitTrace b (b i) = if b.repr 1 i ≠ 0 then 1 else 0 := by
  classical
  rw [unitTrace, Basis.constr_basis]
  split_ifs <;> rfl

open scoped Classical in
/-- The pairing extracts coefficients: `τ (x * b (σ i))` is the coefficient of `x` at `i`. -/
theorem IsBasedInvolution.unitTrace_mul_dual {σ : ι → ι} (h : IsBasedInvolution b σ) (x : A)
    (i : ι) : unitTrace b (x * b (σ i)) = b.repr x i := by
  have key : (unitTrace b).comp (LinearMap.mulRight ℤ (b (σ i))) = b.coord i := by
    refine b.ext fun j => ?_
    simp [h.unitTrace_mul, h.involutive i, Finsupp.single_apply]
  simpa using LinearMap.congr_fun key x

/-- A based ring has only one involution of this kind. -/
theorem IsBasedInvolution.eq {σ σ' : ι → ι} (h : IsBasedInvolution b σ)
    (h' : IsBasedInvolution b σ') : σ = σ' := by
  classical
  funext j
  by_contra hne
  have h1 := h.unitTrace_mul (σ j) j
  rw [h'.unitTrace_mul, if_pos rfl, if_neg hne] at h1
  exact zero_ne_one h1

/-- The duality involution `i ↦ i*` of a based ring.


-/
def IsBasedRing.dual (h : IsBasedRing b) : ι → ι :=
  h.exists_involution.choose

theorem IsBasedRing.isBasedInvolution_dual (h : IsBasedRing b) :
    IsBasedInvolution b h.dual :=
  h.exists_involution.choose_spec

theorem IsBasedRing.dual_eq (h : IsBasedRing b) {σ : ι → ι} (hσ : IsBasedInvolution b σ) :
    h.dual = σ :=
  h.isBasedInvolution_dual.eq hσ

end Canon
