/-
The Jones tower of a conditional expectation with a finite quasi-basis, built algebraically.
-/
import Canon.Lemmas.Subfactor.JonesRestriction
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The algebraic Jones tower

A *finite-index datum* on a complex `*`-algebra `A` consists of a conditional expectation `E`
of `A` onto its range, a positive normalised trace `tr` with `tr ∘ E = tr`, and a finite
quasi-basis `u` (`∑ u i * E (star (u i) * x) = x`) whose index `∑ u i * star (u i)` is a scalar
`τ⁻¹`. This is the algebraic content of a finite-index inclusion of `II₁` factors with its
trace-preserving conditional expectation and a Pimsner–Popa basis.

The basic construction is realised without Hilbert spaces as the algebra `D.Next` of
endomorphisms of `A` that are right-linear over the range of `E`; it contains `A` (left
multiplications `D.lam`) and the Jones projection `D.e = E`, it is spanned by the elements
`lam a * e * lam b`, and it carries a star, a positive trace and a conditional expectation onto
`A` with quasi-basis `τ^(-1/2) • lam (u i) * e` and the same index (`Datum.next`). Iterating
(`Tower`, `exists_tower`) gives projections satisfying the Temperley–Lieb–Jones relations with a
Markov trace, and `JonesRestriction.jones_restriction_of_lt` then yields
`Datum.restriction`: `τ ≤ 1/4` or `τ⁻¹ = 4 cos² (π/n)` for an integer `n ≥ 3`.
-/

universe u v

namespace AlgebraicTower

/-- A finite-index datum on a complex `*`-algebra `A`: a conditional expectation `E` onto its
range (unital, bimodular over the range, `*`-preserving), a normalised positive trace `tr`
preserved by `E`, and a finite quasi-basis `u` with `∑ u i * E (star (u i) * x) = x` whose
index `∑ u i * star (u i)` is the scalar `τ⁻¹`. -/
structure Datum (A : Type u) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (ι : Type v) [Fintype ι] where
  /-- the conditional expectation -/
  E : A →ₗ[ℂ] A
  /-- the trace -/
  tr : A →ₗ[ℂ] ℂ
  /-- the quasi-basis -/
  u : ι → A
  /-- the inverse of the index -/
  τ : ℝ
  τ_pos : 0 < τ
  E_one : E 1 = 1
  E_mul_left : ∀ x y, E (E x * y) = E x * E y
  E_mul_right : ∀ x y, E (x * E y) = E x * E y
  E_star : ∀ x, E (star x) = star (E x)
  tr_comm : ∀ x y, tr (x * y) = tr (y * x)
  tr_one : tr 1 = 1
  tr_pos : ∀ x, 0 ≤ (tr (star x * x)).re
  tr_E : ∀ x, tr (E x) = tr x
  basis : ∀ x, ∑ i, u i * E (star (u i) * x) = x
  index : ∑ i, u i * star (u i) = ((τ⁻¹ : ℝ) : ℂ) • (1 : A)

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {ι : Type v} [Fintype ι]

namespace Datum

variable (D : Datum A ι)

/-- The expectation of a datum is idempotent. -/
theorem E_idem (x : A) : D.E (D.E x) = D.E x := by
  have := D.E_mul_left x 1
  rwa [mul_one, D.E_one, mul_one] at this

/-- The adjoint form of the quasi-basis identity: `∑ E (x * u i) * star (u i) = x`. -/
theorem basis' (x : A) : ∑ i, D.E (x * D.u i) * star (D.u i) = x := by
  have h := congrArg star (D.basis (star x))
  rw [star_sum, star_star] at h
  have h2 : ∀ i, star (D.u i * D.E (star (D.u i) * star x)) = D.E (x * D.u i) * star (D.u i) := by
    intro i
    rw [star_mul, ← D.E_star, star_mul, star_star, star_star]
  calc ∑ i, D.E (x * D.u i) * star (D.u i)
      = ∑ i, star (D.u i * D.E (star (D.u i) * star x)) :=
        Finset.sum_congr rfl fun i _ => (h2 i).symm
    _ = x := h

/-- The algebra of right-`E`-linear endomorphisms of `A`: the next level of the tower. -/
def nextSub : Subalgebra ℂ (Module.End ℂ A) where
  carrier := {T | ∀ x y, T (x * D.E y) = T x * D.E y}
  mul_mem' := by
    intro S T hS hT x y
    rw [Module.End.mul_apply, hT, hS, Module.End.mul_apply]
  add_mem' := by
    intro S T hS hT x y
    rw [LinearMap.add_apply, hS, hT, LinearMap.add_apply, add_mul]
  algebraMap_mem' := by
    intro c x y
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, smul_mul_assoc]

/-- The adjoint of a right-`E`-linear map with respect to the `E`-valued inner product,
written with the quasi-basis: `x ↦ ∑ u i * E (star (T (u i)) * x)`. -/
def starMap (T : Module.End ℂ A) : Module.End ℂ A :=
  ∑ i, LinearMap.mulLeft ℂ (D.u i) ∘ₗ D.E ∘ₗ LinearMap.mulLeft ℂ (star (T (D.u i)))

/-- The value of `starMap T` at `x` is `∑ u i * E (star (T (u i)) * x)`. -/
theorem starMap_apply (T : Module.End ℂ A) (x : A) :
    D.starMap T x = ∑ i, D.u i * D.E (star (T (D.u i)) * x) := by
  simp [starMap, LinearMap.sum_apply]

/-- Right-`E`-linear maps commute with the quasi-basis expansion. -/
theorem apply_eq_sum {T : Module.End ℂ A} (hT : T ∈ D.nextSub) (x : A) :
    T x = ∑ i, T (D.u i) * D.E (star (D.u i) * x) := by
  conv_lhs => rw [← D.basis x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => hT _ _

/-- The defining property of `starMap`: `E (star (T x) * y) = E (star x * starMap T y)`. -/
theorem E_star_apply_mul {T : Module.End ℂ A} (hT : T ∈ D.nextSub) (x y : A) :
    D.E (star (T x) * y) = D.E (star x * D.starMap T y) := by
  rw [starMap_apply, Finset.mul_sum, map_sum]
  have h1 : ∀ i, D.E (star x * (D.u i * D.E (star (T (D.u i)) * y)))
      = D.E (star (T (D.u i) * D.E (star (D.u i) * x)) * y) := by
    intro i
    rw [← mul_assoc, D.E_mul_right, ← D.E_mul_left, star_mul, ← D.E_star, star_mul, star_star,
      mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← map_sum, ← Finset.sum_mul, ← star_sum,
    ← D.apply_eq_sum hT]

/-- The `E`-valued inner product is non-degenerate. -/
theorem eq_of_E_star_mul {y y' : A} (h : ∀ x, D.E (star x * y) = D.E (star x * y')) : y = y' := by
  rw [← D.basis y, ← D.basis y']
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- The map `starMap T` is right-`E`-linear, for every endomorphism `T` of `A`. -/
theorem starMap_mem (T : Module.End ℂ A) : D.starMap T ∈ D.nextSub := by
  intro x y
  rw [starMap_apply, starMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, D.E_mul_right, mul_assoc]

/-- `starMap T` is the only map adjoint to `T`. -/
theorem starMap_unique {T S : Module.End ℂ A} (hT : T ∈ D.nextSub)
    (h : ∀ x y, D.E (star (T x) * y) = D.E (star x * S y)) : S = D.starMap T := by
  refine LinearMap.ext fun y => D.eq_of_E_star_mul fun x => ?_
  rw [← h, D.E_star_apply_mul hT]

/-- On right-`E`-linear maps `starMap` is an involution. -/
theorem starMap_starMap {T : Module.End ℂ A} (hT : T ∈ D.nextSub) :
    D.starMap (D.starMap T) = T := by
  refine (D.starMap_unique (D.starMap_mem T) fun x y => ?_).symm
  have h := congrArg star (D.E_star_apply_mul hT y x)
  rw [← D.E_star, ← D.E_star, star_mul, star_star, star_mul, star_star] at h
  exact h.symm

/-- `starMap` reverses the product of two right-`E`-linear maps. -/
theorem starMap_mul {S T : Module.End ℂ A} (hS : S ∈ D.nextSub) (hT : T ∈ D.nextSub) :
    D.starMap (S * T) = D.starMap T * D.starMap S := by
  refine (D.starMap_unique (D.nextSub.mul_mem hS hT) fun x y => ?_).symm
  rw [Module.End.mul_apply, D.E_star_apply_mul hS, D.E_star_apply_mul hT, Module.End.mul_apply]

/-- `starMap` is additive. -/
theorem starMap_add (S T : Module.End ℂ A) :
    D.starMap (S + T) = D.starMap S + D.starMap T := by
  refine LinearMap.ext fun x => ?_
  simp only [starMap_apply, LinearMap.add_apply, star_add, add_mul, map_add, mul_add,
    Finset.sum_add_distrib]

/-- `starMap` is conjugate-linear: `starMap (c • T) = star c • starMap T`. -/
theorem starMap_smul (c : ℂ) (T : Module.End ℂ A) :
    D.starMap (c • T) = star c • D.starMap T := by
  refine LinearMap.ext fun x => ?_
  simp only [starMap_apply, LinearMap.smul_apply, star_smul, smul_mul_assoc, map_smul,
    mul_smul_comm, Finset.smul_sum]

/-- The next level of the tower, as a type: right-`E`-linear endomorphisms of `A`. -/
def Next : Type u := D.nextSub

/-- The next level is a ring: its product is the composition of endomorphisms. -/
instance : Ring D.Next := inferInstanceAs (Ring D.nextSub)

/-- The next level is a complex algebra. -/
instance : Algebra ℂ D.Next := inferInstanceAs (Algebra ℂ D.nextSub)

/-- The underlying endomorphism of an element of the next level. -/
def Next.toEnd (T : D.Next) : Module.End ℂ A := T.1

/-- Two elements of the next level that take the same values on `A` are equal. -/
theorem Next.ext {S T : D.Next} (h : ∀ x, Next.toEnd D S x = Next.toEnd D T x) : S = T :=
  Subtype.ext (LinearMap.ext h)

/-- The endomorphism underlying an element of the next level is right-`E`-linear. -/
theorem Next.mem (T : D.Next) : Next.toEnd D T ∈ D.nextSub := T.2

/-- A product in the next level acts on `A` by composition. -/
@[simp] theorem Next.toEnd_mul (S T : D.Next) (x : A) :
    Next.toEnd D (S * T) x = Next.toEnd D S (Next.toEnd D T x) := rfl

/-- A sum in the next level acts on `A` pointwise. -/
@[simp] theorem Next.toEnd_add (S T : D.Next) (x : A) :
    Next.toEnd D (S + T) x = Next.toEnd D S x + Next.toEnd D T x := rfl

/-- The unit of the next level acts on `A` as the identity. -/
@[simp] theorem Next.toEnd_one (x : A) : Next.toEnd D (1 : D.Next) x = x := rfl

/-- A scalar multiple in the next level acts on `A` pointwise. -/
@[simp] theorem Next.toEnd_smul (c : ℂ) (T : D.Next) (x : A) :
    Next.toEnd D (c • T) x = c • Next.toEnd D T x := rfl

/-- The zero of the next level acts on `A` as zero. -/
@[simp] theorem Next.toEnd_zero (x : A) : Next.toEnd D (0 : D.Next) x = 0 := rfl

/-- A finite sum in the next level acts on `A` pointwise. -/
theorem Next.toEnd_sum {κ : Type*} (s : Finset κ) (f : κ → D.Next) (x : A) :
    Next.toEnd D (∑ k ∈ s, f k) x = ∑ k ∈ s, Next.toEnd D (f k) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Next.toEnd_add, ih]

/-- The star of the next level: the adjoint `starMap` for the `E`-valued inner product. -/
instance : Star D.Next := ⟨fun T => ⟨D.starMap T.1, D.starMap_mem T.1⟩⟩

/-- The adjoint of `T` sends `x` to `∑ u i * E (star (T (u i)) * x)`. -/
theorem Next.toEnd_star (T : D.Next) (x : A) :
    Next.toEnd D (star T) x = ∑ i, D.u i * D.E (star (Next.toEnd D T (D.u i)) * x) :=
  D.starMap_apply T.1 x

/-- With the adjoint as star, the next level is a star-ring. -/
instance : StarRing D.Next where
  star_involutive T := Subtype.ext (D.starMap_starMap T.2)
  star_mul S T := Subtype.ext (D.starMap_mul S.2 T.2)
  star_add S T := Subtype.ext (D.starMap_add S.1 T.1)

/-- The star of the next level is conjugate-linear. -/
instance : StarModule ℂ D.Next where
  star_smul c T := Subtype.ext (D.starMap_smul c T.1)

/-- The adjoint property of the star on the next level. -/
theorem Next.E_star_apply_mul (T : D.Next) (x y : A) :
    D.E (star (Next.toEnd D T x) * y) = D.E (star x * Next.toEnd D (star T) y) :=
  D.E_star_apply_mul T.2 x y

/-- A map adjoint to `T` is `star T`. -/
theorem Next.eq_star {S T : D.Next}
    (h : ∀ x y, D.E (star (Next.toEnd D T x) * y) = D.E (star x * Next.toEnd D S y)) :
    S = star T :=
  Subtype.ext (D.starMap_unique T.2 h)

/-- Left multiplication, from `A` to the next level. -/
def lam : A →ₐ[ℂ] D.Next :=
  (Algebra.lmul ℂ A).codRestrict D.nextSub fun a x y => by
    simp [mul_assoc]

/-- The element `lam a` acts on `A` as left multiplication by `a`. -/
@[simp] theorem toEnd_lam (a x : A) : Next.toEnd D (D.lam a) x = a * x := rfl

/-- Left multiplication preserves the star: `lam (star a) = star (lam a)`. -/
theorem lam_star (a : A) : D.lam (star a) = star (D.lam a) :=
  Next.eq_star D fun x y => by
    rw [toEnd_lam, toEnd_lam, star_mul, mul_assoc]

/-- The Jones projection of the datum: the expectation itself, as an element of the next level. -/
def e : D.Next := ⟨D.E, fun x y => D.E_mul_right x y⟩

/-- The Jones projection acts on `A` as the expectation `E`. -/
@[simp] theorem toEnd_e (x : A) : Next.toEnd D D.e x = D.E x := rfl

/-- The Jones projection is idempotent. -/
theorem e_idem : IsIdempotentElem D.e :=
  Next.ext D fun x => by simp [D.E_idem]

/-- The Jones projection is self-adjoint. -/
theorem e_selfAdjoint : IsSelfAdjoint D.e :=
  (Next.eq_star D fun x y => by
    rw [toEnd_e, toEnd_e, ← D.E_star, D.E_mul_left, D.E_mul_right]).symm

/-- The Jones projection implements the expectation: `e * lam x * e = lam (E x) * e`. -/
theorem e_lam_e (x : A) : D.e * D.lam x * D.e = D.lam (D.E x) * D.e :=
  Next.ext D fun y => by simp [D.E_mul_right]

/-- The Jones projection commutes with left multiplication by an element of the range of `E`. -/
theorem e_comm_lam_E (x : A) : Commute D.e (D.lam (D.E x)) :=
  Next.ext D fun y => by simp [D.E_mul_left]

/-- Elements of the next level commute with the quasi-basis expansion. -/
theorem Next.apply_eq_sum (T : D.Next) (x : A) :
    Next.toEnd D T x = ∑ i, Next.toEnd D T (D.u i) * D.E (star (D.u i) * x) :=
  D.apply_eq_sum T.2 x

/-- Every element of the next level is a sum of terms `lam a * e * lam b`. -/
theorem Next.eq_sum (T : D.Next) :
    T = ∑ i, D.lam (Next.toEnd D T (D.u i)) * D.e * D.lam (star (D.u i)) :=
  Next.ext D fun x => by
    rw [Next.toEnd_sum]
    simp only [Next.toEnd_mul, toEnd_lam, toEnd_e]
    exact D.apply_eq_sum T.2 x

/-- The element `lam a * e * lam b` sends `x` to `a * E (b * x)`. -/
theorem toEnd_lam_e_lam (a b x : A) :
    Next.toEnd D (D.lam a * D.e * D.lam b) x = a * D.E (b * x) := by
  simp

/-- The quasi-basis resolves the identity of the next level:
`∑ lam (u i) * e * lam (star (u i)) = 1`. -/
theorem sum_lam_e_lam : ∑ i, D.lam (D.u i) * D.e * D.lam (star (D.u i)) = 1 :=
  Next.ext D fun x => by
    rw [Next.toEnd_sum]
    simp only [toEnd_lam_e_lam, Next.toEnd_one]
    exact D.basis x

/-- The coefficient map `T ↦ τ • ∑ T (u i) * star (u i)` from the next level to `A`;
the next expectation is `lam ∘ cexp` and the next trace is `tr ∘ cexp`. -/
def cexp : D.Next →ₗ[ℂ] A where
  toFun T := (D.τ : ℂ) • ∑ i, Next.toEnd D T (D.u i) * star (D.u i)
  map_add' S T := by
    simp only [Next.toEnd_add, add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c T := by
    simp only [Next.toEnd_smul, smul_mul_assoc, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

/-- The value of the coefficient map: `cexp T = τ • ∑ T (u i) * star (u i)`. -/
theorem cexp_apply (T : D.Next) :
    D.cexp T = (D.τ : ℂ) • ∑ i, Next.toEnd D T (D.u i) * star (D.u i) := rfl

/-- As complex numbers, `τ * τ⁻¹ = 1`. -/
theorem τ_mul_inv : (D.τ : ℂ) * ((D.τ⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ D.τ_pos.ne', Complex.ofReal_one]

/-- The coefficient map is a left inverse of left multiplication: `cexp (lam a) = a`. -/
theorem cexp_lam (a : A) : D.cexp (D.lam a) = a := by
  rw [cexp_apply]
  simp only [toEnd_lam, mul_assoc]
  rw [← Finset.mul_sum, D.index, mul_smul_comm, mul_one, smul_smul, D.τ_mul_inv, one_smul]

/-- The coefficient map is left-linear over `A`: `cexp (lam a * T) = a * cexp T`. -/
theorem cexp_lam_mul (a : A) (T : D.Next) : D.cexp (D.lam a * T) = a * D.cexp T := by
  rw [cexp_apply, cexp_apply, mul_smul_comm, Finset.mul_sum]
  simp only [Next.toEnd_mul, toEnd_lam, mul_assoc]

/-- The coefficient map is right-linear over `A`: `cexp (T * lam b) = cexp T * b`. -/
theorem cexp_mul_lam (T : D.Next) (b : A) : D.cexp (T * D.lam b) = D.cexp T * b := by
  rw [cexp_apply, cexp_apply, smul_mul_assoc]
  congr 1
  simp only [Next.toEnd_mul, toEnd_lam]
  calc ∑ i, Next.toEnd D T (b * D.u i) * star (D.u i)
      = ∑ i, (∑ k, Next.toEnd D T (D.u k) * D.E (star (D.u k) * (b * D.u i))) * star (D.u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Next.apply_eq_sum D T]
    _ = ∑ i, ∑ k, Next.toEnd D T (D.u k) * (D.E (star (D.u k) * b * D.u i) * star (D.u i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, mul_assoc (star (D.u k)) b]
    _ = ∑ k, ∑ i, Next.toEnd D T (D.u k) * (D.E (star (D.u k) * b * D.u i) * star (D.u i)) :=
        Finset.sum_comm
    _ = ∑ k, Next.toEnd D T (D.u k) * (star (D.u k) * b) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum, D.basis']
    _ = (∑ k, Next.toEnd D T (D.u k) * star (D.u k)) * b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

/-- The coefficient map sends the Jones projection to the scalar `τ`. -/
theorem cexp_e : D.cexp D.e = (D.τ : ℂ) • (1 : A) := by
  rw [cexp_apply]
  congr 1
  have := D.basis' 1
  simpa using this

/-- The coefficient map preserves the star. -/
theorem cexp_star (T : D.Next) : D.cexp (star T) = star (D.cexp T) := by
  rw [cexp_apply, cexp_apply, star_smul, star_sum]
  congr 1
  · exact (Complex.conj_ofReal _).symm
  · calc ∑ k, Next.toEnd D (star T) (D.u k) * star (D.u k)
        = ∑ k, ∑ i, D.u i * (D.E (star (Next.toEnd D T (D.u i)) * D.u k) * star (D.u k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Next.toEnd_star, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = ∑ i, ∑ k, D.u i * (D.E (star (Next.toEnd D T (D.u i)) * D.u k) * star (D.u k)) :=
          Finset.sum_comm
      _ = ∑ i, star (Next.toEnd D T (D.u i) * star (D.u i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, D.basis', star_mul, star_star]

/-- The conditional expectation of the next level onto the image of `A`. -/
def nextE : D.Next →ₗ[ℂ] D.Next := D.lam.toLinearMap ∘ₗ D.cexp

/-- The next expectation of `T` is left multiplication by `cexp T`. -/
theorem nextE_apply (T : D.Next) : D.nextE T = D.lam (D.cexp T) := rfl

/-- The trace of the next level. -/
def nextTr : D.Next →ₗ[ℂ] ℂ := D.tr ∘ₗ D.cexp

/-- The next trace of `T` is the trace of `cexp T`. -/
theorem nextTr_apply (T : D.Next) : D.nextTr T = D.tr (D.cexp T) := rfl

/-- The next trace extends the trace of `A`: `nextTr (lam a) = tr a`. -/
theorem nextTr_lam (a : A) : D.nextTr (D.lam a) = D.tr a := by
  rw [nextTr_apply, cexp_lam]

/-- The next expectation fixes the image of `A`. -/
theorem nextE_lam (a : A) : D.nextE (D.lam a) = D.lam a := by
  rw [nextE_apply, cexp_lam]

/-- The next expectation sends the Jones projection to the scalar `τ`. -/
theorem nextE_e : D.nextE D.e = (D.τ : ℂ) • (1 : D.Next) := by
  rw [nextE_apply, cexp_e, map_smul, map_one]

/-- The Markov property of the next trace: `tr₁ (lam x * e) = τ * tr x`. -/
theorem nextTr_lam_mul_e (x : A) : D.nextTr (D.lam x * D.e) = (D.τ : ℂ) * D.tr x := by
  rw [nextTr_apply, cexp_lam_mul, cexp_e, mul_smul_comm, mul_one, map_smul, smul_eq_mul]

/-- The next trace of a product `S * T` is `τ` times the double sum over the quasi-basis of
`tr (E (star (u k) * S (u i)) * E (star (u i) * T (u k)))`. -/
theorem nextTr_mul (S T : D.Next) :
    D.nextTr (S * T) = (D.τ : ℂ) * ∑ k, ∑ i,
      D.tr (D.E (star (D.u k) * Next.toEnd D S (D.u i))
        * D.E (star (D.u i) * Next.toEnd D T (D.u k))) := by
  rw [nextTr_apply, cexp_apply, map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Next.toEnd_mul, D.tr_comm, Next.apply_eq_sum D S (Next.toEnd D T (D.u k)), Finset.mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← D.tr_E, ← mul_assoc, D.E_mul_right]

/-- The next trace is a trace: `nextTr (S * T) = nextTr (T * S)`. -/
theorem nextTr_comm (S T : D.Next) : D.nextTr (S * T) = D.nextTr (T * S) := by
  rw [nextTr_mul, nextTr_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [D.tr_comm]

/-- The next trace of `star T * T` is `τ * ∑ tr (star (T (u k)) * T (u k))`. -/
theorem nextTr_star_mul_self (T : D.Next) :
    D.nextTr (star T * T) = (D.τ : ℂ) * ∑ k,
      D.tr (star (Next.toEnd D T (D.u k)) * Next.toEnd D T (D.u k)) := by
  rw [nextTr_apply, cexp_apply, map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Next.toEnd_mul, D.tr_comm, ← D.tr_E, ← Next.E_star_apply_mul, D.tr_E]

/-- The next trace is positive: the real part of `nextTr (star T * T)` is non-negative. -/
theorem nextTr_pos (T : D.Next) : 0 ≤ (D.nextTr (star T * T)).re := by
  rw [nextTr_star_mul_self, Complex.re_ofReal_mul, Complex.re_sum]
  exact mul_nonneg D.τ_pos.le (Finset.sum_nonneg fun k _ => D.tr_pos _)

/-- The quasi-basis of the next level: `τ^(-1/2) • lam (u i) * e`. -/
noncomputable def nextU (i : ι) : D.Next :=
  (((Real.sqrt D.τ)⁻¹ : ℝ) : ℂ) • (D.lam (D.u i) * D.e)

/-- The adjoint of `nextU i` is `τ^(-1/2) • e * lam (star (u i))`. -/
theorem star_nextU (i : ι) :
    star (D.nextU i) = (((Real.sqrt D.τ)⁻¹ : ℝ) : ℂ) • (D.e * D.lam (star (D.u i))) := by
  rw [nextU, star_smul, star_mul, D.e_selfAdjoint.star_eq, ← D.lam_star]
  congr 1
  exact Complex.conj_ofReal _

/-- As complex numbers, the square of `τ^(-1/2)` is `τ⁻¹`. -/
theorem sqrt_inv_mul_self :
    (((Real.sqrt D.τ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt D.τ)⁻¹ : ℝ) : ℂ) = ((D.τ⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt D.τ_pos.le]

/-- The family `nextU` is a quasi-basis of the next level for the next expectation. -/
theorem nextU_basis (T : D.Next) : ∑ i, D.nextU i * D.nextE (star (D.nextU i) * T) = T := by
  have h1 : ∀ i, D.nextU i * D.nextE (star (D.nextU i) * T)
      = D.lam (D.u i) * D.e
        * D.lam (∑ k, D.E (star (D.u i) * Next.toEnd D T (D.u k)) * star (D.u k)) := by
    intro i
    rw [star_nextU, smul_mul_assoc, map_smul, nextE_apply, nextU, smul_mul_smul_comm,
      sqrt_inv_mul_self, cexp_apply, map_smul, mul_smul_comm, smul_smul, mul_comm,
      D.τ_mul_inv, one_smul]
    simp only [Next.toEnd_mul, toEnd_e, toEnd_lam]
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  refine Next.ext D fun x => ?_
  rw [Next.toEnd_sum]
  simp only [toEnd_lam_e_lam]
  calc ∑ i, D.u i * D.E ((∑ k, D.E (star (D.u i) * Next.toEnd D T (D.u k)) * star (D.u k)) * x)
      = ∑ i, ∑ k, D.u i * D.E (star (D.u i) * Next.toEnd D T (D.u k)) * D.E (star (D.u k) * x) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc (D.E _), D.E_mul_left, mul_assoc]
    _ = ∑ k, ∑ i, D.u i * D.E (star (D.u i) * Next.toEnd D T (D.u k)) * D.E (star (D.u k) * x) :=
        Finset.sum_comm
    _ = ∑ k, Next.toEnd D T (D.u k) * D.E (star (D.u k) * x) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, D.basis]
    _ = Next.toEnd D T x := (Next.apply_eq_sum D T x).symm

/-- The index of the quasi-basis `nextU` is again the scalar `τ⁻¹`. -/
theorem nextU_index : ∑ i, D.nextU i * star (D.nextU i) = ((D.τ⁻¹ : ℝ) : ℂ) • (1 : D.Next) := by
  have h1 : ∀ i, D.nextU i * star (D.nextU i)
      = ((D.τ⁻¹ : ℝ) : ℂ) • (D.lam (D.u i) * D.e * D.lam (star (D.u i))) := by
    intro i
    rw [star_nextU, nextU, smul_mul_smul_comm, sqrt_inv_mul_self, mul_assoc, ← mul_assoc D.e,
      D.e_idem.eq, ← mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum, D.sum_lam_e_lam]

/-- The basic construction of a datum is again a datum, with the same index. -/
noncomputable def next : Datum D.Next ι where
  E := D.nextE
  tr := D.nextTr
  u := D.nextU
  τ := D.τ
  τ_pos := D.τ_pos
  E_one := by rw [← map_one D.lam, nextE_lam]
  E_mul_left S T := by
    rw [nextE_apply, nextE_apply, nextE_apply, cexp_lam_mul, map_mul]
  E_mul_right S T := by
    rw [nextE_apply, nextE_apply, nextE_apply, cexp_mul_lam, map_mul]
  E_star T := by rw [nextE_apply, nextE_apply, cexp_star, lam_star]
  tr_comm := D.nextTr_comm
  tr_one := by rw [← map_one D.lam, nextTr_lam, D.tr_one]
  tr_pos := D.nextTr_pos
  tr_E T := by rw [nextE_apply, nextTr_lam, nextTr_apply]
  basis := D.nextU_basis
  index := D.nextU_index

end Datum

/-- The first `K` levels of the Jones tower of a datum, realised in one `*`-algebra `B`:
an embedding `j` of `A`, a positive normalised trace extending `tr`, and projections
`e 0, …, e (K-1)` with the Jones relations and the Markov property. -/
structure Tower (D : Datum A ι) (K : ℕ) where
  /-- the top algebra -/
  B : Type u
  [instRing : Ring B]
  [instStarRing : StarRing B]
  [instAlgebra : Algebra ℂ B]
  [instStarModule : StarModule ℂ B]
  /-- the embedding of the bottom algebra -/
  j : A →ₐ[ℂ] B
  /-- the trace of the top algebra -/
  trB : B →ₗ[ℂ] ℂ
  /-- the Jones projections -/
  e : ℕ → B
  j_star : ∀ x, j (star x) = star (j x)
  tr_comm : ∀ x y, trB (x * y) = trB (y * x)
  tr_one : trB 1 = 1
  tr_pos : ∀ x, 0 ≤ (trB (star x * x)).re
  tr_j : ∀ x, trB (j x) = D.tr x
  e_idem : ∀ i, i < K → IsIdempotentElem (e i)
  e_sa : ∀ i, i < K → IsSelfAdjoint (e i)
  e_zero : 0 < K → ∀ x, e 0 * j x * e 0 = j (D.E x) * e 0
  e_zero_comm : 0 < K → ∀ x, Commute (e 0) (j (D.E x))
  e_succ_comm : ∀ i, 1 ≤ i → i < K → ∀ x, Commute (e i) (j x)
  TL : ∀ i, i + 1 < K → e (i + 1) * e i * e (i + 1) = (D.τ : ℂ) • e (i + 1)
  comm : ∀ i k, i + 2 ≤ k → k < K → Commute (e i) (e k)
  markov : ∀ n, n < K → ∀ w ∈ Algebra.adjoin ℂ (Set.range j ∪ e '' Set.Iio n),
    trB (w * e n) = (D.τ : ℂ) * trB w

attribute [local instance] Tower.instRing Tower.instStarRing Tower.instAlgebra Tower.instStarModule

/-- The tower of height zero: the algebra itself. -/
def Tower.zero (D : Datum A ι) : Tower D 0 where
  B := A
  j := AlgHom.id ℂ A
  trB := D.tr
  e := fun _ => 0
  j_star _ := rfl
  tr_comm := D.tr_comm
  tr_one := D.tr_one
  tr_pos := D.tr_pos
  tr_j _ := rfl
  e_idem i h := absurd h (Nat.not_lt_zero i)
  e_sa i h := absurd h (Nat.not_lt_zero i)
  e_zero h := absurd h (Nat.lt_irrefl 0)
  e_zero_comm h := absurd h (Nat.lt_irrefl 0)
  e_succ_comm i _ h := absurd h (Nat.not_lt_zero i)
  TL _ h := absurd h (Nat.not_lt_zero _)
  comm _ k _ h := absurd h (Nat.not_lt_zero k)
  markov n h := absurd h (Nat.not_lt_zero n)

/-- A tower of height `K` over the basic construction gives a tower of height `K + 1`. -/
noncomputable def Tower.succ (D : Datum A ι) {K : ℕ} (T : Tower D.next K) : Tower D (K + 1) where
  B := T.B
  j := T.j.comp D.lam
  trB := T.trB
  e := fun i => Nat.casesOn i (T.j D.e) T.e
  j_star x := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, D.lam_star, T.j_star]
  tr_comm := T.tr_comm
  tr_one := T.tr_one
  tr_pos := T.tr_pos
  tr_j x := by
    rw [AlgHom.comp_apply, T.tr_j]
    exact D.nextTr_lam x
  e_idem i h := by
    cases i with
    | zero => exact D.e_idem.map T.j
    | succ i => exact T.e_idem i (Nat.lt_of_succ_lt_succ h)
  e_sa i h := by
    cases i with
    | zero =>
      show star (T.j D.e) = T.j D.e
      rw [← T.j_star, D.e_selfAdjoint.star_eq]
    | succ i => exact T.e_sa i (Nat.lt_of_succ_lt_succ h)
  e_zero _ x := by
    show T.j D.e * T.j (D.lam x) * T.j D.e = T.j (D.lam (D.E x)) * T.j D.e
    rw [← map_mul, ← map_mul, D.e_lam_e, map_mul]
  e_zero_comm _ x := by
    show Commute (T.j D.e) (T.j (D.lam (D.E x)))
    exact (D.e_comm_lam_E x).map T.j
  e_succ_comm i hi h x := by
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    show Commute (T.e i) (T.j (D.lam x))
    have hiK : i < K := Nat.lt_of_succ_lt_succ h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have := T.e_zero_comm hiK (D.lam x)
      rwa [show D.next.E (D.lam x) = D.lam x from D.nextE_lam x] at this
    · exact T.e_succ_comm i hpos hiK (D.lam x)
  TL i h := by
    have hiK : i < K := Nat.lt_of_succ_lt_succ h
    cases i with
    | zero =>
      show T.e 0 * T.j D.e * T.e 0 = (D.τ : ℂ) • T.e 0
      rw [T.e_zero hiK D.e, show D.next.E D.e = (D.τ : ℂ) • (1 : D.Next) from D.nextE_e, map_smul,
        map_one, smul_mul_assoc, one_mul]
    | succ i => exact T.TL i hiK
  comm i k hik hk := by
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hkK : k < K := Nat.lt_of_succ_lt_succ hk
    cases i with
    | zero =>
      show Commute (T.j D.e) (T.e k)
      exact (T.e_succ_comm k (by omega) hkK D.e).symm
    | succ i =>
      show Commute (T.e i) (T.e k)
      exact T.comm i k (by omega) hkK
  markov n hn w hw := by
    cases n with
    | zero =>
      show T.trB (w * T.j D.e) = (D.τ : ℂ) * T.trB w
      have hw' : w ∈ (T.j.comp D.lam).range := by
        have : Algebra.adjoin ℂ (Set.range (T.j.comp D.lam)
            ∪ (fun i => Nat.casesOn (motive := fun _ => T.B) i (T.j D.e) T.e) '' Set.Iio 0)
            = (T.j.comp D.lam).range := by
          rw [show Set.Iio 0 = (∅ : Set ℕ) from Set.eq_empty_of_forall_notMem fun x hx =>
            Nat.not_lt_zero x hx, Set.image_empty, Set.union_empty, ← AlgHom.coe_range,
            Algebra.adjoin_eq]
        rw [← this]; exact hw
      obtain ⟨x, rfl⟩ := hw'
      show T.trB (T.j (D.lam x) * T.j D.e) = (D.τ : ℂ) * T.trB (T.j (D.lam x))
      rw [← map_mul, T.tr_j, T.tr_j]
      show D.nextTr (D.lam x * D.e) = (D.τ : ℂ) * D.nextTr (D.lam x)
      rw [D.nextTr_lam_mul_e, D.nextTr_lam]
    | succ n =>
      have hnK : n < K := Nat.lt_of_succ_lt_succ hn
      show T.trB (w * T.e n) = (D.τ : ℂ) * T.trB w
      refine T.markov n hnK w (Algebra.adjoin_le ?_ hw)
      rintro y (⟨x, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨D.lam x, rfl⟩)
      · cases i with
        | zero => exact Algebra.subset_adjoin (Or.inl ⟨D.e, rfl⟩)
        | succ i =>
          exact Algebra.subset_adjoin (Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, rfl⟩)

/-- Every datum has a tower of every height. -/
theorem exists_tower (K : ℕ) : ∀ {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (D : Datum A ι), Nonempty (Tower D K) := by
  induction K with
  | zero => exact fun D => ⟨Tower.zero D⟩
  | succ K ih => exact fun D => (ih D.next).map (Tower.succ D)

/-- **Jones' restriction for a finite-index datum**: the index `τ⁻¹` of a conditional
expectation with a finite quasi-basis and scalar index, on a `*`-algebra with a positive
trace, is at least `4` or equal to `4 cos² (π/n)` for some integer `n ≥ 3`. -/
theorem Datum.restriction (D : Datum A ι) :
    D.τ ≤ 1 / 4 ∨ ∃ n : ℕ, 3 ≤ n ∧ D.τ⁻¹ = 4 * Real.cos (Real.pi / n) ^ 2 := by
  by_contra hcon
  rw [not_or, not_le, not_exists] at hcon
  obtain ⟨hτ, hne⟩ := hcon
  obtain ⟨m, hm2, hmpos, hmneg⟩ :=
    JonesRestriction.exists_jonesP_neg D.τ hτ (fun n hn h => hne n ⟨hn, h⟩)
  obtain ⟨T⟩ := exists_tower m D
  have hpos : ∀ p : T.B, IsSelfAdjoint p → IsIdempotentElem p → 0 ≤ (T.trB p).re := by
    intro p hp1 hp2
    have := T.tr_pos p
    rwa [hp1.star_eq, hp2.eq] at this
  have := JonesRestriction.jones_restriction_of_lt D.τ T.e T.trB m T.tr_comm T.tr_one hpos
    T.e_idem T.e_sa T.TL T.comm
    (fun n hn w hw => T.markov n hn w
      (Algebra.adjoin_mono Set.subset_union_right hw)) m hm2 (Nat.le_succ m) hmpos
  linarith

end AlgebraicTower
