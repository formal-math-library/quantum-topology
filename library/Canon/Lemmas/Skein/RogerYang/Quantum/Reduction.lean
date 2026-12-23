/-
A map defined by reducing the highest degree first.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Reduction degree by degree

Elements of a set come with a degree and each one of positive degree with a chosen combination
of elements of smaller degree.  Replacing the elements of one degree by their combinations, from
the top down, extends a linear map given in degree zero.  It kills relations as soon as every
relation goes, by one replacement, to the span of relations of smaller degree: this is the
induction on pairs of ends in the algebra of arcs and links.

## Main definitions

* `Skein.RogerYang.Quantum.reduceAt`: the replacement in one degree.

## Main results

* `Skein.RogerYang.Quantum.exists_reduction`: the map.
-/

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Q R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

open scoped _root_.Classical in
/-- The elements of degree `N` replaced by the chosen combinations. -/
def reduceAt (deg : Q → ℕ) (r : Q → Q →₀ R) (N : ℕ) : (Q →₀ R) →ₗ[R] Q →₀ R :=
  Finsupp.linearCombination R fun q => if deg q = N then r q else Finsupp.single q 1

theorem reduceAt_single (deg : Q → ℕ) (r : Q → Q →₀ R) {N : ℕ} {q : Q} (h : deg q = N) :
    reduceAt deg r N (Finsupp.single q 1) = r q := by
  simp [reduceAt, h]

theorem reduceAt_single_of_ne (deg : Q → ℕ) (r : Q → Q →₀ R) {N : ℕ} {q : Q} (h : deg q ≠ N) :
    reduceAt deg r N (Finsupp.single q 1) = Finsupp.single q 1 := by
  simp [reduceAt, h]

/-- **Reduction.**  The map on all elements: it is `g` in degree zero, agrees on an element and
its combination, and kills all relations. -/
theorem exists_reduction (deg : Q → ℕ) (r : Q → Q →₀ R)
    (hr : ∀ q, deg q ≠ 0 → ∀ p ∈ (r q).support, deg p < deg q)
    (Rel : ℕ → Set (Q →₀ R)) (hRel : ∀ N, ∀ x ∈ Rel N, ∀ p ∈ x.support, deg p < N)
    (g : (Q →₀ R) →ₗ[R] M) (hg : ∀ x ∈ Rel 1, g x = 0)
    (hstep : ∀ N, ∀ x ∈ Rel (N + 2), reduceAt deg r (N + 1) x ∈ Submodule.span R (Rel (N + 1))) :
    ∃ f : (Q →₀ R) →ₗ[R] M, (∀ N, ∀ x ∈ Rel N, f x = 0) ∧
      (∀ q, deg q = 0 → f (Finsupp.single q 1) = g (Finsupp.single q 1)) ∧
      ∀ q, deg q ≠ 0 → f (Finsupp.single q 1) = f (r q) := by
  let F : ℕ → (Q →₀ R) →ₗ[R] M := fun N =>
    Nat.rec g (fun k Fk => Fk ∘ₗ reduceAt deg r (k + 1)) N
  have hF : ∀ k, F (k + 1) = F k ∘ₗ reduceAt deg r (k + 1) := fun _ => rfl
  let f : (Q →₀ R) →ₗ[R] M :=
    Finsupp.linearCombination R fun q => F (deg q) (Finsupp.single q 1)
  -- below a degree all the maps agree
  have hstable : ∀ N q, deg q ≤ N → F N (Finsupp.single q 1) = f (Finsupp.single q 1) := by
    intro N q h
    rw [show f (Finsupp.single q 1) = F (deg q) (Finsupp.single q 1) by simp [f]]
    induction N, h using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hF, LinearMap.comp_apply, reduceAt_single_of_ne deg r (by omega), ih]
  have hagree : ∀ N (x : Q →₀ R), (∀ p ∈ x.support, deg p ≤ N) → F N x = f x := fun N x h => by
    rw [← x.sum_single, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finsupp.smul_single_one, map_smul, map_smul, hstable N p (h p hp)]
  have hkill : ∀ N, ∀ x ∈ Rel (N + 1), F N x = 0 := by
    intro N
    induction N with
    | zero => exact hg
    | succ k ih =>
      intro x hx
      exact (Submodule.span_le.2 fun y hy => LinearMap.mem_ker.2 (ih y hy)) (hstep k x hx)
  refine ⟨f, fun N x hx => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · cases N with
    | zero =>
      rw [show x = 0 from Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hp =>
        (hRel 0 x hx p hp).not_ge (Nat.zero_le _)), map_zero]
    | succ k =>
      rw [← hagree k x fun p hp => Nat.lt_succ_iff.1 (hRel _ x hx p hp)]
      exact hkill k x hx
  · rw [← hstable 0 q hq.le]
    rfl
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq
    rw [← hstable _ q hk.le, hF, LinearMap.comp_apply, reduceAt_single deg r hk, hagree]
    exact fun p hp => Nat.lt_succ_iff.1 (hk ▸ hr q hq p hp)

end Skein.RogerYang.Quantum
