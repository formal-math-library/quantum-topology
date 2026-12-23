import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Ordered monomials in a bracket-closed family

When the span of a family of elements of an algebra is closed under commutators and the family
generates the algebra, the monomials in any fixed order of the family span the algebra: this is
the easy half of the Poincaré–Birkhoff–Witt theorem.

## Main statements

* `Canon.span_orderedMonomials_eq_top`
-/

namespace Canon

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] (x : ι → A)

/-- The span of the products of at most `n` members of a family. -/
private def wordsUpTo (R : Type*) [CommRing R] [Algebra R A] (n : ℕ) : Submodule R A :=
  Submodule.span R {y | ∃ w : List ι, w.length ≤ n ∧ (w.map x).prod = y}

private lemma prod_mem_wordsUpTo {n : ℕ} {w : List ι} (h : w.length ≤ n) :
    (w.map x).prod ∈ wordsUpTo x R n :=
  Submodule.subset_span ⟨w, h, rfl⟩

private lemma mul_mem_wordsUpTo {n : ℕ} (i : ι) {y : A} (hy : y ∈ wordsUpTo x R n) :
    x i * y ∈ wordsUpTo x R (n + 1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    simpa using prod_mem_wordsUpTo (R := R) x (w := i :: w) (Nat.succ_le_succ hw)
  | zero => simp
  | add y z _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul r y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

private lemma wordsUpTo_mono {n m : ℕ} (h : n ≤ m) : wordsUpTo x R n ≤ wordsUpTo x R m :=
  Submodule.span_mono fun _ ⟨w, hw, e⟩ => ⟨w, hw.trans h, e⟩

/-- Permuting the factors of a product changes it by shorter products. -/
private lemma prod_sub_prod_mem_wordsUpTo
    (hx : ∀ i j, x i * x j - x j * x i ∈ Submodule.span R (Set.range x)) {v w : List ι}
    (h : v.Perm w) : (v.map x).prod - (w.map x).prod ∈ wordsUpTo x R (v.length - 1) := by
  induction h with
  | nil => simp
  | @cons i v w hvw ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_sub]
    cases v with
    | nil => rw [hvw.nil_eq]; simp
    | cons a v => simpa using mul_mem_wordsUpTo x i ih
  | swap i j w =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← sub_mul, List.length_cons,
      add_tsub_cancel_right]
    have key : ∀ z ∈ Submodule.span R (Set.range x),
        z * (w.map x).prod ∈ wordsUpTo x R (w.length + 1) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨l, rfl⟩ := hz
        exact mul_mem_wordsUpTo x l (prod_mem_wordsUpTo x le_rfl)
      | zero => simp
      | add y z _ _ h h' => rw [add_mul]; exact add_mem h h'
      | smul r y _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
    exact key _ (hx j i)
  | @trans u v w huv hvw ih ih' =>
    rw [huv.length_eq] at ih ⊢
    simpa using add_mem ih ih'

/-- A family generating an algebra with commutators in its span gives spanning ordered
monomials, whatever the order. -/
theorem span_orderedMonomials_eq_top
    (hx : ∀ i j, x i * x j - x j * x i ∈ Submodule.span R (Set.range x))
    (hgen : Algebra.adjoin R (Set.range x) = ⊤) (o : List ι) (ho : o.Nodup)
    (hall : ∀ i, i ∈ o) :
    Submodule.span R (Set.range fun m : ι → ℕ => (o.map fun i => x i ^ m i).prod) = ⊤ := by
  classical
  set V := Submodule.span R (Set.range fun m : ι → ℕ => (o.map fun i => x i ^ m i).prod)
  have hsort : ∀ w : List ι, ((o.flatMap fun i => List.replicate (w.count i) i).map x).prod ∈ V
      ∧ w.Perm (o.flatMap fun i => List.replicate (w.count i) i) := by
    refine fun w => ⟨Submodule.subset_span ⟨fun i => w.count i, ?_⟩, ?_⟩
    · simp only [List.map_flatMap, List.map_replicate]
      clear hall ho
      induction o with
      | nil => simp
      | cons a o ih => simp [List.flatMap_cons, List.prod_append, List.prod_replicate, ih]
    · refine List.perm_iff_count.2 fun a => ?_
      rw [List.count_flatMap,
        ← List.sum_toFinset _ ho, Finset.sum_eq_single_of_mem a (List.mem_toFinset.2 (hall a))]
      · simp
      · intro b _ hb
        simp [List.count_replicate, hb]
  have hle : ∀ n (w : List ι), w.length ≤ n → (w.map x).prod ∈ V := by
    intro n
    induction n with
    | zero =>
      intro w hw
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
      exact Submodule.subset_span ⟨0, by simp⟩
    | succ n ih =>
      intro w hw
      obtain ⟨h₁, h₂⟩ := hsort w
      have h₃ : wordsUpTo x R n ≤ V := Submodule.span_le.2 fun y ⟨v, hv, e⟩ => e ▸ ih v hv
      have := h₃ (wordsUpTo_mono x (show w.length - 1 ≤ n by omega)
        (prod_sub_prod_mem_wordsUpTo x hx h₂))
      simpa using add_mem this h₁
  refine eq_top_iff.2 fun y _ => ?_
  have hy : y ∈ Subalgebra.toSubmodule (Algebra.adjoin R (Set.range x)) := by
    rw [hgen]; trivial
  rw [Algebra.adjoin_eq_span] at hy
  refine Submodule.span_le.2 ?_ hy
  intro z hz
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hz
  suffices ∀ l : List A, (∀ y ∈ l, y ∈ Set.range x) → ∃ w : List ι, w.map x = l by
    obtain ⟨w, rfl⟩ := this l hl
    exact hle _ w le_rfl
  intro l
  induction l with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons a l ih =>
    intro h
    obtain ⟨i, hi⟩ := h a List.mem_cons_self
    obtain ⟨w, rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨i :: w, by simp [hi]⟩

end Canon
