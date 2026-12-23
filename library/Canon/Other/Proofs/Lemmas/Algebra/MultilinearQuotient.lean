import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Multilinear maps on quotient modules

A multilinear map that vanishes as soon as one argument lies in a given submodule descends to the
quotients; a multilinear map sends spans into a submodule once it does so on the spanning sets.
-/

namespace MultilinearMap

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {N : Type*} [AddCommGroup N] [Module R N]
  (f : MultilinearMap R M N)

theorem eq_of_forall_sub_mem {p : ∀ i, Submodule R (M i)} (hf : ∀ x i, x i ∈ p i → f x = 0)
    {x y : ∀ i, M i} (h : ∀ i, x i - y i ∈ p i) : f x = f y := by
  suffices ∀ s : Finset ι, f (s.piecewise x y) = f y by simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have hy : Function.update (t.piecewise x y) a (y a) = t.piecewise x y := by
      simp [Finset.piecewise_eq_of_notMem _ _ _ ha]
    rw [Finset.piecewise_insert, ← ih]
    conv_rhs => rw [← hy]
    rw [← sub_eq_zero, ← f.map_update_sub]
    exact hf _ a (by simpa using h a)

omit [DecidableEq ι] in
theorem apply_update_out {p : ∀ i, Submodule R (M i)} (hf : ∀ x i, x i ∈ p i → f x = 0)
    [DecidableEq ι] (m : ∀ i, M i ⧸ p i) (i : ι) {c : M i ⧸ p i} {c' : M i}
    (hc : Submodule.Quotient.mk c' = c) :
    (f fun j => (Function.update m i c j).out) =
      f (Function.update (fun j => (m j).out) i c') := by
  refine f.eq_of_forall_sub_mem hf fun j => ?_
  rw [← Submodule.Quotient.eq]
  rcases eq_or_ne j i with rfl | hj <;> simp [Submodule.Quotient.mk_out, *]

/-- A multilinear map that vanishes when one argument lies in its submodule, on the quotients. -/
noncomputable def liftQ (p : ∀ i, Submodule R (M i)) (hf : ∀ x i, x i ∈ p i → f x = 0) :
    MultilinearMap R (fun i => M i ⧸ p i) N where
  toFun x := f fun i => (x i).out
  map_update_add' m i a b := by
    rw [f.apply_update_out hf m i (c' := a.out + b.out) (by simp [Submodule.Quotient.mk_out]),
      f.map_update_add, f.apply_update_out hf m i (Submodule.Quotient.mk_out a),
      f.apply_update_out hf m i (Submodule.Quotient.mk_out b)]
  map_update_smul' m i c a := by
    rw [f.apply_update_out hf m i (c' := c • a.out) (by simp [Submodule.Quotient.mk_out]),
      f.map_update_smul, f.apply_update_out hf m i (Submodule.Quotient.mk_out a)]

theorem liftQ_mk {p : ∀ i, Submodule R (M i)} (hf : ∀ x i, x i ∈ p i → f x = 0) (x : ∀ i, M i) :
    (f.liftQ p hf fun i => Submodule.Quotient.mk (x i)) = f x :=
  f.eq_of_forall_sub_mem hf fun i => by
    rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_out]

theorem mem_of_forall_mem_span {s : ∀ i, Set (M i)} {P : Submodule R N}
    (h : ∀ x, (∀ i, x i ∈ s i) → f x ∈ P) {x : ∀ i, M i}
    (hx : ∀ i, x i ∈ Submodule.span R (s i)) : f x ∈ P := by
  suffices ∀ t : Finset ι, ∀ x : ∀ i, M i, (∀ i ∈ t, x i ∈ Submodule.span R (s i)) →
      (∀ i ∉ t, x i ∈ s i) → f x ∈ P from
    this Finset.univ x (fun i _ => hx i) fun i hi => absurd (Finset.mem_univ i) hi
  intro t
  induction t using Finset.induction with
  | empty => exact fun x _ hs => h x fun i => hs i (Finset.notMem_empty i)
  | insert a t ha ih =>
    intro x hspan hs
    suffices Submodule.span R (s a) ≤ P.comap (f.toLinearMap x a) by
      simpa using this (hspan a (Finset.mem_insert_self _ _))
    refine Submodule.span_le.2 fun v hv => ih _ (fun i hi => ?_) fun i hi => ?_
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      exact hspan i (Finset.mem_insert_of_mem hi)
    · rcases eq_or_ne i a with rfl | hi'
      · simpa using hv
      · rw [Function.update_of_ne hi']
        exact hs i (by simp [hi, hi'])

omit f in
/-- A multilinear map on formal combinations vanishes when one argument is in the span of given
combinations if it does when, besides, every other argument is a single element. -/
theorem eq_zero_of_mem_span_single {X : ι → Type*}
    (f : MultilinearMap R (fun i => X i →₀ R) N) {i : ι} {s : Set (X i →₀ R)}
    (h : ∀ y, y i ∈ s → (∀ j ≠ i, ∃ A, y j = Finsupp.single A 1) → f y = 0)
    {x : ∀ j, X j →₀ R} (hx : x i ∈ Submodule.span R s) : f x = 0 := by
  classical
  refine (Submodule.mem_bot R).1 (f.mem_of_forall_mem_span
    (s := Function.update (fun j => {c | ∃ A : X j, c = Finsupp.single A 1}) i s) (P := ⊥)
    (fun y hy => (Submodule.mem_bot R).2 (h y (by simpa using hy i) fun j hj => by
      simpa [Function.update_of_ne hj] using hy j)) fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hj, ← Finsupp.sum_single (x j)]
    refine Submodule.sum_mem _ fun A _ => ?_
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl⟩)

end MultilinearMap
