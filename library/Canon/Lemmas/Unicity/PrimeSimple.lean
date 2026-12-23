/-
Finite-dimensional prime and central simple algebras: sandwich maps `x ↦ ∑ uₗ x vₗ` on a
central simple algebra, and prime Artinian rings are simple.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Central.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Central simple and prime Artinian algebras

## Sandwich maps on central simple algebras

Let `A` be a finite-dimensional central simple algebra over a field `Q`. Every `Q`-linear
endomorphism of `A` is a finite sum of sandwich maps `x ↦ u * x * v`; equivalently Mathlib's
`AlgHom.mulLeftRight Q A : A ⊗[Q] Aᵐᵒᵖ →ₐ[Q] Module.End Q A` is surjective. This is the field
case of the statement that a central simple algebra is Azumaya, and follows from the Jacobson
density theorem applied to `A` as a module over its enveloping algebra.

Conversely a non-trivial ring in which sandwich maps carry every non-zero element to every
element is simple.

* `Unicity.mulLeftRight_surjective`
* `Unicity.exists_finset_sum_mul_mul_eq`
* `Unicity.isSimpleRing_of_forall_exists_sum_mul_mul_eq`

## Prime Artinian rings are simple

A ring `B` is *prime* when `a * r * b = 0` for all `r` forces `a = 0` or `b = 0`. We show
that a non-trivial prime ring which is (left) Artinian is a simple ring, and deduce the case
of a finite-dimensional algebra over a field. Primeness is taken as a bare hypothesis so
that the lemmas do not depend on any packaged notion of prime ring.

* `Unicity.ideal_eq_bot_of_pow_eq_bot`: a prime ring has no non-zero nilpotent two-sided ideal.
* `Unicity.isSemisimpleRing_of_prime_of_isArtinianRing`
* `Unicity.isSimpleRing_of_prime_of_isArtinianRing`
* `Unicity.isSimpleRing_of_prime_of_finiteDimensional`
-/

namespace Unicity

open TensorProduct MulOpposite

section Sandwich

variable (Q A : Type*) [Field Q] [Ring A] [Algebra Q A]

attribute [local instance] TensorProduct.Algebra.module

/-- The enveloping algebra `A ⊗[Q] Aᵐᵒᵖ` acts on `A` by `AlgHom.mulLeftRight`. -/
theorem mulLeftRight_apply_eq_smul (t : A ⊗[Q] Aᵐᵒᵖ) (x : A) :
    AlgHom.mulLeftRight Q A t x = t • x := rfl

/-- A pure tensor `a ⊗ b` of the enveloping algebra acts on `A` by `x ↦ a * x * b`. -/
theorem tmul_smul_eq_mul_mul (a : A) (b : Aᵐᵒᵖ) (x : A) :
    (a ⊗ₜ[Q] b) • x = a * x * b.unop := by
  rw [← mulLeftRight_apply_eq_smul, AlgHom.mulLeftRight_apply]

/-- A simple ring is a simple module over its enveloping algebra: the submodules are the
two-sided ideals. -/
theorem isSimpleModule_enveloping [IsSimpleRing A] : IsSimpleModule (A ⊗[Q] Aᵐᵒᵖ) A := by
  have hnt : Nontrivial A := inferInstance
  refine { toNontrivial := ?_, eq_bot_or_eq_top := ?_ }
  · exact (Submodule.nontrivial_iff (A ⊗[Q] Aᵐᵒᵖ)).2 hnt
  · intro N
    let I : TwoSidedIdeal A := TwoSidedIdeal.mk' (N : Set A) N.zero_mem N.add_mem N.neg_mem
      (fun {x y} hy => by
        have := N.smul_mem (x ⊗ₜ[Q] (1 : Aᵐᵒᵖ)) hy
        simpa [tmul_smul_eq_mul_mul] using this)
      (fun {x y} hx => by
        have := N.smul_mem ((1 : A) ⊗ₜ[Q] (op y)) hx
        simpa [tmul_smul_eq_mul_mul] using this)
    have hI : ∀ x, x ∈ I ↔ x ∈ N := fun x => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
    rcases eq_bot_or_eq_top I with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : x ∈ I := (hI x).2 hx
      rw [h] at this
      simpa using this
    · right
      rw [eq_top_iff]
      intro x _
      exact (hI x).1 (h ▸ trivial)

/-- An endomorphism of a central algebra `A` as a module over its enveloping algebra is
multiplication by a scalar. -/
theorem end_enveloping_eq_smul [Algebra.IsCentral Q A] (φ : Module.End (A ⊗[Q] Aᵐᵒᵖ) A) :
    ∃ q : Q, ∀ x : A, φ x = q • x := by
  have h1 : ∀ x : A, φ x = x * φ 1 := fun x => by
    have := φ.map_smul (x ⊗ₜ[Q] (1 : Aᵐᵒᵖ)) 1
    simpa [tmul_smul_eq_mul_mul] using this
  have h2 : ∀ x : A, φ x = φ 1 * x := fun x => by
    have := φ.map_smul ((1 : A) ⊗ₜ[Q] (op x)) 1
    simpa [tmul_smul_eq_mul_mul] using this
  have hc : φ 1 ∈ Subalgebra.center Q A :=
    Subalgebra.mem_center_iff.2 fun b => (h1 b).symm.trans (h2 b)
  obtain ⟨q, hq⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hc)
  refine ⟨q, fun x => ?_⟩
  rw [h2, ← hq, Algebra.smul_def]

/-- **A central simple algebra is Azumaya (surjectivity).** For a finite-dimensional central
simple algebra `A` over a field `Q`, the map `A ⊗[Q] Aᵐᵒᵖ → End_Q(A)` sending `a ⊗ b` to
`x ↦ a * x * b` is surjective. -/
theorem mulLeftRight_surjective [IsSimpleRing A] [Algebra.IsCentral Q A]
    [FiniteDimensional Q A] : Function.Surjective (AlgHom.mulLeftRight Q A) := by
  have hs : IsSimpleModule (A ⊗[Q] Aᵐᵒᵖ) A := isSimpleModule_enveloping Q A
  let ψ : Q → Module.End (A ⊗[Q] Aᵐᵒᵖ) A := fun q =>
    { toFun := fun x => q • x
      map_add' := smul_add q
      map_smul' := fun t x => ((AlgHom.mulLeftRight Q A t).map_smul q x).symm }
  have hfin : Module.Finite (Module.End (A ⊗[Q] Aᵐᵒᵖ) A) A := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule Q A).FG)
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    rintro x -
    have hx : x ∈ Submodule.span Q (s : Set A) := hs ▸ trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul q y _ hy => exact Submodule.smul_mem _ (ψ q) hy
  intro f
  let g : Module.End (Module.End (A ⊗[Q] Aᵐᵒᵖ) A) A :=
    { toFun := fun x => f x
      map_add' := f.map_add
      map_smul' := fun φ x => by
        obtain ⟨q, hq⟩ := end_enveloping_eq_smul Q A φ
        simp [hq] }
  obtain ⟨t, ht⟩ :=
    Module.Finite.toModuleEnd_moduleEnd_surjective (R := A ⊗[Q] Aᵐᵒᵖ) (M := A) g
  exact ⟨t, LinearMap.ext fun x => congrArg (fun h => h x) ht⟩

/-- **Every linear endomorphism of a central simple algebra is a sum of sandwich maps.** For
a finite-dimensional central simple algebra `A` over a field `Q` and a `Q`-linear map
`f : A → A` there is a finite set `S` of pairs with `f x = ∑ (u, v) ∈ S, u * x * v`. -/
theorem exists_finset_sum_mul_mul_eq [IsSimpleRing A] [Algebra.IsCentral Q A]
    [FiniteDimensional Q A] (f : A →ₗ[Q] A) :
    ∃ S : Finset (A × A), ∀ x : A, f x = ∑ p ∈ S, p.1 * x * p.2 := by
  obtain ⟨t, rfl⟩ := mulLeftRight_surjective Q A f
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨S.map ⟨fun p => (p.1, p.2.unop), fun p q h => by
    simpa [Prod.ext_iff] using h⟩, fun x => ?_⟩
  simp only [map_sum, LinearMap.sum_apply, AlgHom.mulLeftRight_apply, Finset.sum_map]
  rfl

end Sandwich

/-- **Sandwich transitivity implies simplicity.** A non-trivial ring `B` in which every
non-zero element `x` can be carried to any element `y` by a finite sum of sandwich maps,
`y = ∑ (u, v) ∈ S, u * x * v`, is a simple ring. -/
theorem isSimpleRing_of_forall_exists_sum_mul_mul_eq {B : Type*} [Ring B] [Nontrivial B]
    (h : ∀ x y : B, x ≠ 0 → ∃ S : Finset (B × B), ∑ p ∈ S, p.1 * x * p.2 = y) :
    IsSimpleRing B := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hI (eq_bot_iff.2 fun x hx => by simpa using hcon x hx)
    rw [eq_top_iff]
    intro y _
    obtain ⟨S, rfl⟩ := h x y hx0
    exact sum_mem fun p _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hxI)

section PrimeSimple

variable {B : Type*} [Ring B]

/-- In a prime ring, a product of two left ideals, the first of which is two-sided, vanishes
only if one of them does. -/
theorem ideal_eq_bot_or_eq_bot_of_mul_eq_bot
    (hprime : ∀ a b : B, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (I J : Ideal B) [I.IsTwoSided] (h : I * J = ⊥) : I = ⊥ ∨ J = ⊥ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hI (eq_bot_iff.2 fun x hx => by simpa using hcon x hx)
    rw [eq_bot_iff]
    intro b hb
    have hab : ∀ r, a * r * b = 0 := fun r => by
      have : a * r * b ∈ I * J := Ideal.mul_mem_mul (I.mul_mem_right r haI) hb
      simpa [h] using this
    rcases hprime a b hab with h0 | h0
    · exact absurd h0 ha0
    · simp [h0]

/-- A prime ring has no non-zero nilpotent two-sided ideal. -/
theorem ideal_eq_bot_of_pow_eq_bot [Nontrivial B]
    (hprime : ∀ a b : B, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0)
    (I : Ideal B) [I.IsTwoSided] (n : ℕ) (h : I ^ n = ⊥) : I = ⊥ := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top] at h
    exact absurd h top_ne_bot
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ] at h
    rcases ideal_eq_bot_or_eq_bot_of_mul_eq_bot hprime I (I ^ n) h with h0 | h0
    · exact h0
    · exact ih h0

/-- A non-trivial prime Artinian ring is semisimple: its Jacobson radical is a nilpotent
two-sided ideal, hence zero. -/
theorem isSemisimpleRing_of_prime_of_isArtinianRing [Nontrivial B] [IsArtinianRing B]
    (hprime : ∀ a b : B, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) : IsSemisimpleRing B := by
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  obtain ⟨n, hn⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson B))
  exact ideal_eq_bot_of_pow_eq_bot hprime _ n hn

/-- **A prime Artinian ring is simple.** -/
theorem isSimpleRing_of_prime_of_isArtinianRing [Nontrivial B] [IsArtinianRing B]
    (hprime : ∀ a b : B, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) : IsSimpleRing B := by
  have hss : IsSemisimpleRing B := isSemisimpleRing_of_prime_of_isArtinianRing hprime
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hI (eq_bot_iff.2 fun x hx => by simpa using hcon x hx)
    -- a left ideal complement `L` of `I`, and the decomposition `1 = e + f`
    obtain ⟨L, hL⟩ := exists_isCompl (TwoSidedIdeal.asIdeal I)
    have h1 : (1 : B) ∈ TwoSidedIdeal.asIdeal I ⊔ L := hL.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 h1
    have heI : e ∈ I := TwoSidedIdeal.mem_asIdeal.1 he
    -- `I * f = 0`
    have hIf : ∀ x ∈ I, x * f = 0 := fun x hx => by
      have hxf : x * f = x - x * e := by rw [eq_sub_iff_add_eq', ← mul_add, hef, mul_one]
      have h1 : x * f ∈ TwoSidedIdeal.asIdeal I := by
        rw [hxf]
        exact sub_mem (TwoSidedIdeal.mem_asIdeal.2 hx)
          (TwoSidedIdeal.mem_asIdeal.2 (I.mul_mem_left x e heI))
      have h2 : x * f ∈ L := L.mul_mem_left x hf
      have : x * f ∈ TwoSidedIdeal.asIdeal I ⊓ L := ⟨h1, h2⟩
      rw [hL.inf_eq_bot] at this
      simpa using this
    have hf0 : f = 0 := by
      rcases hprime a f (fun r => hIf (a * r) (I.mul_mem_right a r haI)) with h0 | h0
      · exact absurd h0 ha0
      · exact h0
    have h1I : (1 : B) ∈ I := by
      rw [← hef, hf0, add_zero]
      exact heI
    rw [eq_top_iff]
    intro y _
    simpa using I.mul_mem_left y 1 h1I

/-- **A finite-dimensional prime algebra over a field is simple.** -/
theorem isSimpleRing_of_prime_of_finiteDimensional (Q : Type*) [Field Q] [Algebra Q B]
    [FiniteDimensional Q B] [Nontrivial B]
    (hprime : ∀ a b : B, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) : IsSimpleRing B :=
  have : IsArtinianRing B := IsArtinianRing.of_finite Q B
  isSimpleRing_of_prime_of_isArtinianRing hprime

end PrimeSimple

end Unicity
