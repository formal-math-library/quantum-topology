import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Torsion by one element in sums of cyclic modules

For an element `a` of a commutative ring `R` the submodule `Submodule.torsionBy R S a` collects
the `x` with `a • x = 0`.  This file records when it vanishes (on torsion-free modules, on
products, on direct sums, on `R ⧸ (b)` with `b` coprime to `a`), when it does not (on
`R ⧸ (a * b)`), and how it detects submodules isomorphic to the cyclic module `R ⧸ (a)`.  These
are the facts about torsion that the tests of `Skein.IsTame` use.
-/

namespace Skein

open Submodule

variable {R : Type*} [CommRing R] {S S' : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup S'] [Module R S']

/-- Vanishing of the `a`-torsion is carried along a linear equivalence. -/
theorem torsionBy_eq_bot_of_linearEquiv (e : S ≃ₗ[R] S') {a : R}
    (h : torsionBy R S a = ⊥) : torsionBy R S' a = ⊥ := by
  rw [eq_bot_iff] at h ⊢
  intro x hx
  rw [mem_torsionBy_iff] at hx
  have h1 : e.symm x ∈ torsionBy R S a := by
    rw [mem_torsionBy_iff, ← map_smul, hx, map_zero]
  have h2 := h h1
  rw [mem_bot] at h2 ⊢
  exact e.symm.map_eq_zero_iff.1 h2

/-- A torsion-free module over a domain has no `a`-torsion for `a ≠ 0`. -/
theorem torsionBy_eq_bot_of_isTorsionFree [IsDomain R] [Module.IsTorsionFree R S] {a : R}
    (ha : a ≠ 0) : torsionBy R S a = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_torsionBy_iff] at hx
  rw [mem_bot]
  exact (smul_eq_zero_iff_right ha).1 hx

/-- A product has no `a`-torsion if neither factor has. -/
theorem torsionBy_prod_eq_bot {a : R} (h : torsionBy R S a = ⊥) (h' : torsionBy R S' a = ⊥) :
    torsionBy R (S × S') a = ⊥ := by
  rw [eq_bot_iff] at h h' ⊢
  intro x hx
  rw [mem_torsionBy_iff, Prod.ext_iff] at hx
  have h1 : x.1 ∈ torsionBy R S a := (mem_torsionBy_iff _ _).2 hx.1
  have h2 : x.2 ∈ torsionBy R S' a := (mem_torsionBy_iff _ _).2 hx.2
  have h3 := h h1
  have h4 := h' h2
  rw [mem_bot] at h3 h4 ⊢
  exact Prod.ext h3 h4

/-- A direct sum has no `a`-torsion if no summand has. -/
theorem torsionBy_directSum_eq_bot {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] {a : R} (h : ∀ i, torsionBy R (M i) a = ⊥) :
    torsionBy R (DirectSum ι fun i => M i) a = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_torsionBy_iff] at hx
  rw [mem_bot]
  refine DirectSum.ext fun i => ?_
  have h1 : x i ∈ torsionBy R (M i) a := by
    rw [mem_torsionBy_iff, DirectSum.apply_eq_component R, ← map_smul, hx, map_zero]
  rw [h i, mem_bot] at h1
  rw [h1]
  rfl

/-- The cyclic module `R ⧸ (b)` has no `a`-torsion when `a` and `b` are coprime. -/
theorem torsionBy_quotient_span_singleton_eq_bot {a b : R} (h : IsCoprime a b) :
    torsionBy R (R ⧸ Ideal.span {b}) a = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_torsionBy_iff] at hx
  rw [mem_bot]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨u, v, huv⟩ := h
  have h1 : a * r ∈ Ideal.span {b} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    rw [Algebra.smul_def] at hx
    exact hx
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h2 : r = u * (a * r) + v * r * b := by
    calc r = (u * a + v * b) * r := by rw [huv, one_mul]
      _ = u * (a * r) + v * r * b := by ring
  rw [h2]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self b))

/-- A submodule isomorphic to `R ⧸ (a)`, with `a` not a unit, contributes a nonzero element
killed by `a`. -/
theorem torsionBy_ne_bot_of_linearEquiv_quotient {a : R} (ha : ¬IsUnit a) (p : Submodule R S)
    (e : p ≃ₗ[R] R ⧸ Ideal.span {a}) : torsionBy R S a ≠ ⊥ := by
  intro h
  have h1 : ((e.symm 1 : p) : S) ∈ torsionBy R S a := by
    rw [mem_torsionBy_iff, ← Submodule.coe_smul, ← map_smul]
    have h2 : a • (1 : R ⧸ Ideal.span {a}) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self a)
    rw [h2, map_zero, Submodule.coe_zero]
  rw [h, mem_bot, Submodule.coe_eq_zero, e.symm.map_eq_zero_iff] at h1
  have h3 : Ideal.span {a} ≠ ⊤ := fun h4 => ha (Ideal.span_singleton_eq_top.1 h4)
  have := Ideal.Quotient.nontrivial_iff.2 h3
  exact one_ne_zero h1

/-- If `(a)` is a maximal ideal, a nonzero element killed by `a` spans a submodule isomorphic
to `R ⧸ (a)`. -/
theorem exists_linearEquiv_quotient_of_torsionBy_ne_bot {a : R}
    (ha : (Ideal.span {a}).IsMaximal) (h : torsionBy R S a ≠ ⊥) :
    ∃ p : Submodule R S, Nonempty (p ≃ₗ[R] R ⧸ Ideal.span {a}) := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
  rw [mem_torsionBy_iff] at hx
  have hker : Ideal.span {a} = LinearMap.ker (LinearMap.toSpanSingleton R S x) := by
    refine ha.eq_of_le ?_ ?_
    · intro htop
      have h1 : (1 : R) ∈ LinearMap.ker (LinearMap.toSpanSingleton R S x) := by
        rw [htop]
        exact Submodule.mem_top
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1
      exact hx0 h1
    · rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hx
  exact ⟨LinearMap.range (LinearMap.toSpanSingleton R S x),
    ⟨((Submodule.quotEquivOfEq _ _ hker).trans
      (LinearMap.toSpanSingleton R S x).quotKerEquivRange).symm⟩⟩

/-- Vanishing of the `a`-torsion passes to a module that embeds linearly. -/
theorem torsionBy_eq_bot_of_injective (f : S →ₗ[R] S') (hf : Function.Injective f) {a : R}
    (h : torsionBy R S' a = ⊥) : torsionBy R S a = ⊥ := by
  rw [eq_bot_iff] at h ⊢
  intro x hx
  rw [mem_torsionBy_iff] at hx
  have h1 : f x ∈ torsionBy R S' a := by
    rw [mem_torsionBy_iff, ← map_smul, hx, map_zero]
  have h2 := h h1
  rw [mem_bot] at h2 ⊢
  exact hf (h2.trans (map_zero f).symm)

/-- If the `a`-torsion of the product of a module with a direct sum vanishes, then so does the
`a`-torsion of every summand. -/
theorem torsionBy_eq_bot_of_prod_directSum {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {a : R}
    (h : torsionBy R (S × DirectSum ι fun i => M i) a = ⊥) (i : ι) :
    torsionBy R (M i) a = ⊥ := by
  classical
  exact torsionBy_eq_bot_of_injective
    ((LinearMap.inr R S (DirectSum ι fun i => M i)).comp (DirectSum.lof R ι M i))
    (LinearMap.inr_injective.comp (DirectSum.of_injective i)) h

/-- Over a domain, if `a` is not a unit and `b ≠ 0`, then the class of `b` in the cyclic module
`R ⧸ (a * b)` is a nonzero element killed by `a`. -/
theorem torsionBy_quotient_span_singleton_mul_ne_bot [IsDomain R] {a b : R} (ha : ¬IsUnit a)
    (hb : b ≠ 0) : torsionBy R (R ⧸ Ideal.span {a * b}) a ≠ ⊥ := by
  intro h
  have h1 : Ideal.Quotient.mk (Ideal.span {a * b}) b ∈
      torsionBy R (R ⧸ Ideal.span {a * b}) a := by
    rw [mem_torsionBy_iff]
    have h2 : a • Ideal.Quotient.mk (Ideal.span {a * b}) b =
        Ideal.Quotient.mk (Ideal.span {a * b}) (a * b) := rfl
    rw [h2, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
  rw [h, mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have h3 : b * 1 = b * (a * c) := by
    rw [mul_one]
    calc b = a * b * c := hc
      _ = b * (a * c) := by ring
  exact ha (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hb h3).symm)

/-- Over a domain, the cyclic module `R ⧸ (0)` has no torsion by a nonzero element. -/
theorem torsionBy_quotient_span_singleton_zero_eq_bot [IsDomain R] {a : R} (ha : a ≠ 0) :
    torsionBy R (R ⧸ Ideal.span {(0 : R)}) a = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_torsionBy_iff] at hx
  rw [mem_bot]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : a • Ideal.Quotient.mk (Ideal.span {(0 : R)}) r =
      Ideal.Quotient.mk (Ideal.span {(0 : R)}) (a * r) := rfl
  rw [h1, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, zero_dvd_iff] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, zero_dvd_iff]
  exact (mul_eq_zero.1 hx).resolve_left ha

end Skein
