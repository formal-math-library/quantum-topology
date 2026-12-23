/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Sector
import Mathlib.RingTheory.Idempotents

/-!
# The large algebra of a connection

Let `α` be a biunitary connection from the graph `K` to the graph `L`.  Its sector is a
homomorphism of the string algebra of `K` into the matrices, indexed by the vertical edges of
`α`, over the string algebra of `L`; it preserves the star but not the unit, and the image of `1`
is a self-adjoint idempotent.  The *large algebra* of `α` is the corner of the matrix algebra cut
down by this idempotent.  It is a star-algebra over `ℂ` with unit the idempotent, it contains the
string algebra of `K` through the sector, it carries the trace of the string algebra of `L`
summed over the diagonal and normalised, and it is the union of the levels formed by the matrices
with entries in one level of the string algebra of `L`.

## Main definitions

* `Subfactor.Connection.Big α`: the large algebra, with `Subfactor.Connection.Big.mk`.
* `Subfactor.Connection.ι α`: the inclusion of the string algebra of `K`.
* `Subfactor.Connection.bigTr α`: the trace of the large algebra.
* `Subfactor.Connection.bigLevel α n`: the levels of the large algebra.

## Main results

* `Subfactor.Connection.bigTr_ι`: the trace of the large algebra restricts to the trace of the
  string algebra of `K`.
* `Subfactor.Connection.bigTr_mul_comm`, `Subfactor.Connection.bigTr_star`,
  `Subfactor.Connection.bigTr_star_mul_self_nonneg`,
  `Subfactor.Connection.eq_zero_of_bigTr_star_mul_self`: it is a faithful positive trace.
* `Subfactor.Connection.exists_mem_bigLevel`, `Subfactor.Connection.finiteDimensional_bigLevel`:
  the levels exhaust the large algebra and are finite-dimensional.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (α : Connection K L)

/-- The image of `1` under the sector of a connection is an idempotent. -/
theorem isIdempotentElem_sector_one : IsIdempotentElem (α.sector 1) := by
  rw [IsIdempotentElem, ← map_mul, one_mul]

/-- The image of `1` under the sector of a connection is self-adjoint. -/
theorem star_sector_one : star (α.sector 1) = α.sector 1 := by
  rw [← sector_star, star_one]

/-- The large algebra of a connection `α` from `K` to `L`: the matrices over the string algebra
of `L`, indexed by the vertical edges, cut down on both sides by the idempotent `α.sector 1`
(the strings made of a vertical edge followed by a horizontal path). -/
def Big : Type :=
  α.isIdempotentElem_sector_one.Corner

/-- The ring structure of `α.Big`, that of the underlying matrices. -/
noncomputable instance : Ring α.Big :=
  inferInstanceAs (Ring α.isIdempotentElem_sector_one.Corner)

namespace Big

variable {α}

/-- The element of the large algebra with a given matrix that the idempotent fixes on both
sides. -/
def mk (m : Matrix α.E α.E L.Alg) (h : α.sector 1 * m * α.sector 1 = m) : α.Big :=
  ⟨m, m, h⟩

/-- The matrix underlying `mk m h` is `m`. -/
@[simp]
theorem mk_val (m : Matrix α.E α.E L.Alg) (h : α.sector 1 * m * α.sector 1 = m) :
    (mk m h).1 = m :=
  rfl

/-- Two elements of the large algebra with the same matrix are equal. -/
theorem ext {y z : α.Big} (h : y.1 = z.1) : y = z :=
  Subtype.ext h

/-- The idempotent fixes the matrix of an element of the large algebra on the left. -/
theorem sector_one_mul (y : α.Big) : α.sector 1 * y.1 = y.1 :=
  ((Subsemigroup.mem_corner_iff α.isIdempotentElem_sector_one).mp y.2).1

/-- The idempotent fixes the matrix of an element of the large algebra on the right. -/
theorem mul_sector_one (y : α.Big) : y.1 * α.sector 1 = y.1 :=
  ((Subsemigroup.mem_corner_iff α.isIdempotentElem_sector_one).mp y.2).2

/-- The idempotent fixes the matrix of an element of the large algebra on both sides. -/
theorem sector_one_mul_mul_sector_one (y : α.Big) : α.sector 1 * y.1 * α.sector 1 = y.1 := by
  rw [sector_one_mul, mul_sector_one]

/-- The matrix underlying a product in `α.Big` is the product of the matrices. -/
@[simp] theorem coe_mul (y z : α.Big) : (y * z).1 = y.1 * z.1 := rfl

/-- The matrix underlying a sum in `α.Big` is the sum of the matrices. -/
@[simp] theorem coe_add (y z : α.Big) : (y + z).1 = y.1 + z.1 := rfl

/-- The matrix of an element of the large algebra, as an additive map. -/
def valHom : α.Big →+ Matrix α.E α.E L.Alg where
  toFun y := y.1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The map from `α.Big` to matrices is injective. -/
theorem valHom_injective : Function.Injective (valHom (α := α)) := fun _ _ h => ext h

/-- The matrix underlying a finite sum in `α.Big` is the sum of the matrices. -/
@[simp]
theorem coe_sum {A : Type*} (s : Finset A) (f : A → α.Big) :
    (∑ a ∈ s, f a).1 = ∑ a ∈ s, (f a).1 :=
  map_sum valHom f s

/-- The adjoint on `α.Big`, taken on the underlying matrices. -/
noncomputable instance : Star α.Big where
  star y := mk (star y.1) (by
    conv_rhs => rw [← sector_one_mul_mul_sector_one y, star_mul, star_mul, star_sector_one]
    rw [mul_assoc])

/-- The matrix underlying an adjoint in `α.Big` is the adjoint of the matrix. -/
@[simp] theorem coe_star (y : α.Big) : (star y).1 = star y.1 := rfl

/-- `α.Big` is a star ring. -/
noncomputable instance : StarRing α.Big where
  star_involutive y := ext (star_star y.1)
  star_mul y z := ext (star_mul y.1 z.1)
  star_add y z := ext (star_add y.1 z.1)

/-- Multiplication of elements of `α.Big` by complex scalars. -/
noncomputable instance : SMul ℂ α.Big where
  smul c y := mk (c • y.1) (by
    rw [mul_smul_comm, smul_mul_assoc, sector_one_mul_mul_sector_one])

/-- The matrix underlying a scalar multiple in `α.Big` is the scalar multiple of the matrix. -/
@[simp] theorem coe_smul (c : ℂ) (y : α.Big) : (c • y).1 = c • y.1 := rfl

/-- `α.Big` is a complex vector space. -/
noncomputable instance : Module ℂ α.Big :=
  valHom_injective.module ℂ valHom fun _ _ => rfl

/-- `α.Big` is a complex algebra. -/
noncomputable instance : Algebra ℂ α.Big :=
  Algebra.ofModule (fun c y z => ext (smul_mul_assoc c y.1 z.1))
    fun c y z => ext (mul_smul_comm c y.1 z.1)

/-- The adjoint on `α.Big` is conjugate-linear. -/
instance : StarModule ℂ α.Big where
  star_smul c y := ext (star_smul c y.1)

/-- The matrix underlying the scalar `c` in `α.Big` is `c • α.sector 1`. -/
theorem coe_algebraMap (c : ℂ) : (algebraMap ℂ α.Big c).1 = c • α.sector 1 := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

end Big

/-- The inclusion of the string algebra of `K` in the large algebra of a connection from `K`:
the sector of the connection. -/
noncomputable def ι : K.Alg →⋆ₐ[ℂ] α.Big where
  toFun x := Big.mk (α.sector x) (by rw [← map_mul, ← map_mul, one_mul, mul_one])
  map_one' := rfl
  map_mul' x y := Big.ext (map_mul α.sector x y)
  map_zero' := Big.ext (map_zero α.sector)
  map_add' x y := Big.ext (map_add α.sector x y)
  commutes' c := Big.ext (by
    rw [Big.coe_algebraMap, Big.mk_val, Algebra.algebraMap_eq_smul_one, map_smul])
  map_star' x := Big.ext (α.sector_star x)

/-- The matrix underlying `α.ι x` is `α.sector x`. -/
@[simp] theorem coe_ι (x : K.Alg) : (α.ι x).1 = α.sector x := rfl

/-! ### The trace -/

/-- The trace of the large algebra: the normalised sum of the traces of the diagonal entries. -/
noncomputable def bigTr : α.Big →ₗ[ℂ] ℂ where
  toFun y := ((L.mass / (α.dim * K.mass) : ℝ) : ℂ) * ∑ e, L.tr (y.1 e e)
  map_add' y z := by
    simp only [Big.coe_add, Matrix.add_apply, map_add, Finset.sum_add_distrib, mul_add]
  map_smul' c y := by
    simp only [Big.coe_smul, Matrix.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply,
      ← Finset.mul_sum]
    ring

/-- The trace on `α.Big` is the sum of the traces of the diagonal entries, times `L.mass / (α.dim *
K.mass)`. -/
theorem bigTr_apply (y : α.Big) :
    α.bigTr y = ((L.mass / (α.dim * K.mass) : ℝ) : ℂ) * ∑ e, L.tr (y.1 e e) :=
  rfl

include α in
/-- A connection from a graph with an initial vertex reaches an initial vertex of the lower
graph, so the total weight of the initial vertices of the lower graph is positive. -/
theorem mass_pos [Nonempty {v // K.start v}] : 0 < L.mass := by
  obtain ⟨v, hv⟩ := ‹Nonempty {v // K.start v}›
  have h1 : 0 < ∑ e, (if α.s e = v then L.μ (α.t e) else 0) := by
    rw [α.sum_μ_t v]
    exact mul_pos α.dim_pos (K.μ_pos v)
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
  have hs : α.s e = v := by
    by_contra hne
    exact he (if_neg hne)
  exact L.mass_pos_of_start ((α.start_iff e).mp (hs ▸ hv))

/-- The trace of the large algebra restricts to the trace of the string algebra of `K`. -/
theorem bigTr_ι [Nonempty {v // K.start v}] (x : K.Alg) : α.bigTr (α.ι x) = K.tr x := by
  have hK : (K.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr K.mass_pos.ne'
  have hL : (L.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr α.mass_pos.ne'
  have hd : (α.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr α.dim_pos.ne'
  rw [bigTr_apply]
  simp only [coe_ι]
  rw [sum_tr_sector]
  push_cast
  field_simp

/-- The trace of the unit of the large algebra is `1`. -/
theorem bigTr_one [Nonempty {v // K.start v}] : α.bigTr 1 = 1 := by
  rw [← map_one α.ι, bigTr_ι, K.tr_one]

/-- The trace of the large algebra is a trace. -/
theorem bigTr_mul_comm (y z : α.Big) : α.bigTr (y * z) = α.bigTr (z * y) := by
  rw [bigTr_apply, bigTr_apply]
  congr 1
  simp only [Big.coe_mul, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => L.tr_mul_comm _ _

/-- The trace of the large algebra commutes with the star. -/
theorem bigTr_star (y : α.Big) : α.bigTr (star y) = conj (α.bigTr y) := by
  rw [bigTr_apply, bigTr_apply, map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Big.coe_star, Matrix.star_apply, L.tr_star]

/-- The trace of `y⋆ y` in the large algebra, as a sum over the entries of `y`. -/
theorem bigTr_star_mul_self (y : α.Big) :
    α.bigTr (star y * y) = ((L.mass / (α.dim * K.mass) : ℝ) : ℂ) *
      ∑ e, ∑ e', L.tr (star (y.1 e' e) * y.1 e' e) := by
  rw [bigTr_apply]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Big.coe_mul, Matrix.mul_apply, map_sum]
  rfl

/-- The trace of the large algebra is positive. -/
theorem bigTr_star_mul_self_nonneg [Nonempty {v // K.start v}] (y : α.Big) :
    0 ≤ (α.bigTr (star y * y)).re ∧ (α.bigTr (star y * y)).im = 0 := by
  have hc : 0 ≤ L.mass / (α.dim * K.mass) :=
    div_nonneg L.mass_nonneg (mul_pos α.dim_pos K.mass_pos).le
  rw [bigTr_star_mul_self, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum,
    Complex.im_sum]
  simp only [Complex.re_sum, Complex.im_sum]
  refine ⟨mul_nonneg hc (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun e' _ =>
    (L.tr_star_mul_self_nonneg _).1), ?_⟩
  rw [Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun e' _ =>
    (L.tr_star_mul_self_nonneg _).2, mul_zero]

/-- The trace of the large algebra is faithful. -/
theorem eq_zero_of_bigTr_star_mul_self [Nonempty {v // K.start v}] (y : α.Big)
    (h : α.bigTr (star y * y) = 0) : y = 0 := by
  have hc : 0 < L.mass / (α.dim * K.mass) :=
    div_pos α.mass_pos (mul_pos α.dim_pos K.mass_pos)
  rw [bigTr_star_mul_self] at h
  have h1 : ∑ e, ∑ e', (L.tr (star (y.1 e' e) * y.1 e' e)).re = 0 := by
    have h2 := congrArg Complex.re h
    rw [Complex.re_ofReal_mul, Complex.zero_re, Complex.re_sum] at h2
    simp only [Complex.re_sum] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc.ne'
  have h3 : ∀ e e', (L.tr (star (y.1 e' e) * y.1 e' e)).re = 0 := fun e e' => by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => Finset.sum_nonneg fun e' _ =>
      (L.tr_star_mul_self_nonneg (y.1 e' e)).1).mp h1 e (Finset.mem_univ e)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
      (L.tr_star_mul_self_nonneg (y.1 e' e)).1).mp h4 e' (Finset.mem_univ e')
  refine Big.ext (Matrix.ext fun e' e => ?_)
  exact L.eq_zero_of_tr_star_mul_self _
    (Complex.ext (h3 e e') (L.tr_star_mul_self_nonneg (y.1 e' e)).2)

/-- The inclusion of the string algebra of `K` in the large algebra is injective. -/
theorem ι_injective [Nonempty {v // K.start v}] : Function.Injective α.ι := by
  refine (injective_iff_map_eq_zero α.ι).mpr fun x hx => ?_
  refine K.eq_zero_of_tr_star_mul_self x ?_
  rw [← bigTr_ι α, map_mul, map_star, hx, mul_zero, map_zero]

/-! ### The levels -/

/-- The levels of the large algebra: the matrices with entries in one level of the string
algebra of `L`. -/
noncomputable def bigLevel (n : ℕ) : StarSubalgebra ℂ α.Big where
  carrier := {y | ∀ e e', y.1 e e' ∈ L.level n}
  mul_mem' {y z} hy hz e e' := by
    rw [Big.coe_mul, Matrix.mul_apply]
    exact Subalgebra.sum_mem _ fun f _ => mul_mem (hy e f) (hz f e')
  one_mem' e e' := α.sector_mem_level (L := L) ((K.level n).one_mem) e e'
  add_mem' {y z} hy hz e e' := add_mem (hy e e') (hz e e')
  zero_mem' e e' := zero_mem _
  algebraMap_mem' c e e' := by
    rw [Big.coe_algebraMap, Matrix.smul_apply]
    exact (L.level n).smul_mem (α.sector_mem_level ((K.level n).one_mem) e e') c
  star_mem' {y} hy e e' := by
    rw [Big.coe_star, Matrix.star_apply]
    exact star_mem (hy e' e)

/-- The levels of the large algebra increase. -/
theorem bigLevel_mono : Monotone α.bigLevel := fun _ _ h _ hy e e' => L.level_mono h (hy e e')

/-- The levels exhaust the large algebra. -/
theorem exists_mem_bigLevel (y : α.Big) : ∃ n, y ∈ α.bigLevel n := by
  choose f hf using fun p : α.E × α.E => L.exists_mem_level (y.1 p.1 p.2)
  refine ⟨Finset.univ.sup f, fun e e' => ?_⟩
  exact L.level_mono (Finset.le_sup (f := f) (Finset.mem_univ (e, e'))) (hf (e, e'))

/-- The inclusion of the string algebra of `K` respects the levels. -/
theorem ι_mem_bigLevel {n : ℕ} {x : K.Alg} (hx : x ∈ K.level n) : α.ι x ∈ α.bigLevel n :=
  fun e e' => α.sector_mem_level hx e e'

/-- The levels of the large algebra are finite-dimensional. -/
instance finiteDimensional_bigLevel (n : ℕ) : FiniteDimensional ℂ (α.bigLevel n) := by
  let g : α.bigLevel n →ₗ[ℂ] (α.E → α.E → L.level n) :=
    { toFun := fun y e e' => ⟨y.1.1 e e', y.2 e e'⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective g fun y z h => Subtype.ext (Big.ext (Matrix.ext fun e e' => ?_))
  exact congrArg Subtype.val (congrFun (congrFun h e) e')

end Connection

end Subfactor
