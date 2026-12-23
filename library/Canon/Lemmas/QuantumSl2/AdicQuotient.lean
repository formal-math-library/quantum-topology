import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Quotients of power series rings by `X`-adically closed ideals

For a ring `R`, not necessarily commutative, and a set `rel` of power series over `R`, the
two-sided ideal `⨅ m, span rel ⊔ span {X ^ m}` of `R⟦X⟧` is the `X`-adic closure of the ideal
spanned by `rel`.  This file has the facts that are needed to map the quotient by such an ideal
to a second power series ring, and to decide when two classes agree.
-/

open PowerSeries

/-- The quotient map as an algebra map has the values of the quotient map as a ring map. -/
theorem RingQuot.mkAlgHom_apply_eq (S : Type*) [CommSemiring S] {A : Type*} [Semiring A]
    [Algebra S A] (s : A → A → Prop) (a : A) :
    RingQuot.mkAlgHom S s a = RingQuot.mkRingHom s a := by
  rw [← RingQuot.mkAlgHom_coe S]
  rfl

namespace TwoSidedIdeal

variable {R : Type*} [Ring R]

/-- The two-sided ideal of the power series whose image under a ring homomorphism has no
coefficient below a given order. -/
noncomputable def orderGE {S : Type*} [Ring S] (φ : R⟦X⟧ →+* S⟦X⟧) (m : ℕ) : TwoSidedIdeal R⟦X⟧ :=
  .mk' {b | ∀ j < m, coeff j (φ b) = 0}
    (fun j _ => by simp only [map_zero])
    (fun {x y} hx hy j hj => by rw [map_add, map_add, hx j hj, hy j hj, add_zero])
    (fun {x} hx j hj => by rw [map_neg, map_neg, hx j hj, neg_zero])
    (fun {x y} hy j hj => by
      rw [map_mul, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.1 hp
      rw [hy p.2 (by omega), mul_zero])
    (fun {x y} hx j hj => by
      rw [map_mul, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_antidiagonal.1 hp
      rw [hx p.1 (by omega), zero_mul])

/-- A power series `b` belongs to `orderGE φ m` if and only if the coefficients of `φ b` of index
below `m` vanish. -/
theorem mem_orderGE {S : Type*} [Ring S] (φ : R⟦X⟧ →+* S⟦X⟧) (m : ℕ) (b : R⟦X⟧) :
    b ∈ orderGE φ m ↔ ∀ j < m, coeff j (φ b) = 0 := by
  unfold orderGE
  rw [TwoSidedIdeal.mem_mk']
  rfl

/-- A ring homomorphism of power series rings that fixes `X` and kills a set of power series
kills the `X`-adic closure of the two-sided ideal that the set spans. -/
theorem map_eq_zero_of_mem_iInf {S : Type*} [Ring S] (φ : R⟦X⟧ →+* S⟦X⟧) (hX : φ X = X)
    {rel : Set R⟦X⟧} (h : ∀ r ∈ rel, φ r = 0) {a : R⟦X⟧}
    (ha : a ∈ ⨅ m : ℕ, span rel ⊔ span {(X : R⟦X⟧) ^ m}) : φ a = 0 := by
  ext k
  have h1 : span rel ≤ orderGE φ (k + 1) := span_le.2 fun r hr => by
    rw [SetLike.mem_coe, mem_orderGE]
    intro j _
    rw [h r hr, map_zero]
  have h2 : span {(X : R⟦X⟧) ^ (k + 1)} ≤ orderGE φ (k + 1) := span_le.2 fun r hr => by
    rw [Set.mem_singleton_iff] at hr
    rw [SetLike.mem_coe, mem_orderGE, hr]
    intro j hj
    rw [map_pow, hX, coeff_X_pow, if_neg (Nat.ne_of_lt hj)]
  have h3 := (mem_orderGE φ (k + 1) a).1
    (le_iff.1 (sup_le h1 h2) ((mem_iInf _).1 ha (k + 1)))
  rw [h3 k (Nat.lt_succ_self k), map_zero]

/-- Two elements have the same class in the quotient ring by a two-sided ideal exactly when
their difference lies in the ideal. -/
theorem mkRingHom_eq_iff (I : TwoSidedIdeal R) (a b : R) :
    RingQuot.mkRingHom (fun a b : R => a - b ∈ I) a = RingQuot.mkRingHom _ b ↔ a - b ∈ I := by
  refine ⟨fun h => ?_, fun h => RingQuot.mkRingHom_rel h⟩
  have key : ∀ ⦃x y : R⦄, x - y ∈ I → I.ringCon.mk' x = I.ringCon.mk' y := fun x y hxy =>
    (RingCon.eq _).2 ((I.rel_iff x y).2 hxy)
  have h' := congrArg (RingQuot.lift ⟨I.ringCon.mk', key⟩) h
  rw [RingQuot.lift_mkRingHom_apply, RingQuot.lift_mkRingHom_apply] at h'
  exact (I.rel_iff a b).1 ((RingCon.eq _).1 h')

/-- A ring homomorphism of power series rings that fixes `X` and kills a set of power series
descends to the quotient by the `X`-adic closure of the two-sided ideal that the set spans. -/
theorem exists_ringHom_of_forall_eq_zero {S : Type*} [Ring S] (φ : R⟦X⟧ →+* S⟦X⟧)
    (hX : φ X = X) {rel : Set R⟦X⟧} (h : ∀ r ∈ rel, φ r = 0) :
    ∃ ρ : RingQuot (fun a b : R⟦X⟧ => a - b ∈ ⨅ m : ℕ, span rel ⊔ span {(X : R⟦X⟧) ^ m}) →+*
        S⟦X⟧, ∀ a, ρ (RingQuot.mkRingHom _ a) = φ a :=
  ⟨RingQuot.lift ⟨φ, fun x y hxy => by
      have h0 := map_eq_zero_of_mem_iInf φ hX h hxy
      rwa [map_sub, sub_eq_zero] at h0⟩,
    fun a => RingQuot.lift_mkRingHom_apply _ _ a⟩

/-- A power series of the spanning set lies in the `X`-adic closure of the ideal. -/
theorem sub_zero_mem_iInf_of_mem {rel : Set R⟦X⟧} {r : R⟦X⟧} (hr : r ∈ rel) :
    r - 0 ∈ ⨅ m : ℕ, span rel ⊔ span {(X : R⟦X⟧) ^ m} := by
  rw [sub_zero]
  exact (mem_iInf _).2 fun m => le_iff.1 le_sup_left (subset_span hr)

/-- A map that computes a ring homomorphism on the classes of the quotient by the `X`-adic
closure of the ideal spanned by `rel` vanishes on `rel`. -/
theorem eq_zero_of_forall_mkAlgHom {S₀ : Type*} [CommSemiring S₀] [Algebra S₀ R⟦X⟧]
    {T : Type*} [Semiring T] {rel : Set R⟦X⟧}
    (ρ : RingQuot (fun a b : R⟦X⟧ => a - b ∈ ⨅ m : ℕ, span rel ⊔ span {(X : R⟦X⟧) ^ m}) →+* T)
    (φ : R⟦X⟧ → T) (hρ : ∀ a, ρ (RingQuot.mkAlgHom S₀ _ a) = φ a) {r : R⟦X⟧} (hr : r ∈ rel) :
    φ r = 0 := by
  rw [← hρ, RingQuot.mkAlgHom_rel S₀ (sub_zero_mem_iInf_of_mem hr), map_zero, map_zero]

end TwoSidedIdeal
