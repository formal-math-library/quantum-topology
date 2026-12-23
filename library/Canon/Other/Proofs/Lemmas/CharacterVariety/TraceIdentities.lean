/-
Trace identities for two-by-two matrices.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination

/-!
# Words in two-by-two matrices of determinant one

Let `M : Fin n → Matrix (Fin 2) (Fin 2) R` have determinant one entrywise and let `T` be a subring
of `R` that contains the traces of all increasing products of the `M i`. Then the `T`-span of the
increasing products is closed under multiplication by each `M j`. Consequently, for a
representation into `SL(2, R)` of a group with generators `a i`, the image of every group element
lies in that span, and every trace lies in `T`.
-/

namespace Canon.CharacterVariety

open Matrix

variable {R : Type*} [CommRing R]

/-- The polarised Cayley–Hamilton identity for two-by-two matrices. -/
lemma mul_eq_trace_smul_sub_mul (x y : Matrix (Fin 2) (Fin 2) R) :
    x * y = Matrix.trace y • x + Matrix.trace x • y +
      (Matrix.trace (x * y) - Matrix.trace x * Matrix.trace y) • 1 - y * x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two] <;> ring

/-- The Cayley–Hamilton identity for a two-by-two matrix of determinant one. -/
lemma mul_self_eq_trace_smul_sub_one {x : Matrix (Fin 2) (Fin 2) R} (hx : x.det = 1) :
    x * x = Matrix.trace x • x - 1 := by
  rw [Matrix.det_fin_two] at hx
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -hx

/-- Appending a new largest element to a sorted finite set. -/
lemma sort_insert_of_forall_lt {α : Type*} [LinearOrder α] {s : Finset α} {m : α}
    (hm : ∀ i ∈ s, i < m) :
    (insert m s).sort (· ≤ ·) = s.sort (· ≤ ·) ++ [m] := by
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
    intro i hi j hj
    rw [List.mem_singleton] at hj
    exact hj ▸ (hm i ((Finset.mem_sort _).mp hi)).le
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr fun i => by simp [or_comm]
    rw [List.nodup_append]
    exact ⟨Finset.sort_nodup _ _, List.nodup_singleton _, fun i hi j hj => by
      rw [List.mem_singleton] at hj
      exact hj ▸ (hm i ((Finset.mem_sort _).mp hi)).ne⟩

section Span

variable {n : ℕ} {M : Fin n → Matrix (Fin 2) (Fin 2) R} {T : Subring R}

variable (M T) in
/-- The span over `T` of the increasing products in the matrices of index less than `m`. -/
private def belowSpan (m : ℕ) : Submodule T (Matrix (Fin 2) (Fin 2) R) :=
  Submodule.span T ((fun s : Finset (Fin n) => ((s.sort (· ≤ ·)).map M).prod) ''
    {s | ∀ i ∈ s, (i : ℕ) < m})

private lemma smul_mem_belowSpan {m : ℕ} {t : R} (ht : t ∈ T) {x : Matrix (Fin 2) (Fin 2) R}
    (hx : x ∈ belowSpan M T m) : t • x ∈ belowSpan M T m :=
  (belowSpan M T m).smul_mem ⟨t, ht⟩ hx

private lemma belowSpan_mono {k m : ℕ} (h : k ≤ m) : belowSpan M T k ≤ belowSpan M T m :=
  Submodule.span_mono (Set.image_mono fun _ hs i hi => (hs i hi).trans_le h)

private lemma mul_mem_belowSpan_succ {m : Fin n} {x : Matrix (Fin 2) (Fin 2) R}
    (hx : x ∈ belowSpan M T m) : x * M m ∈ belowSpan M T (m + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    refine Submodule.subset_span ⟨insert m s, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Nat.lt_succ_self _
      · exact (hs i hi).trans (Nat.lt_succ_self _)
    · simp [sort_insert_of_forall_lt (m := m) fun i hi => hs i hi]
  | zero => simp
  | add x y _ _ ihx ihy => simpa [Matrix.add_mul] using add_mem ihx ihy
  | smul c x _ ih => simpa [smul_mul_assoc] using (belowSpan M T (m + 1)).smul_mem c ih

/-- The hypotheses on the matrices and the ring of coefficients. -/
private def IsTraceRing (M : Fin n → Matrix (Fin 2) (Fin 2) R) (T : Subring R) : Prop :=
  (∀ i, (M i).det = 1) ∧
    ∀ s : Finset (Fin n), s.Nonempty → Matrix.trace ((s.sort (· ≤ ·)).map M).prod ∈ T

private lemma trace_mem (h : IsTraceRing M T) (i : Fin n) : Matrix.trace (M i) ∈ T := by
  simpa using h.2 {i} (Finset.singleton_nonempty i)

private lemma trace_mul_mem (h : IsTraceRing M T) (i j : Fin n) :
    Matrix.trace (M i * M j) ∈ T := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := h.2 (insert j {i}) (Finset.insert_nonempty _ _)
    rwa [sort_insert_of_forall_lt (by simpa using hij), Finset.sort_singleton, List.map_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton] at this
  · rw [mul_self_eq_trace_smul_sub_one (h.1 i), Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
    exact sub_mem (mul_mem (trace_mem h i) (trace_mem h i)) (natCast_mem T _)
  · have := h.2 (insert i {j}) (Finset.insert_nonempty _ _)
    rw [Matrix.trace_mul_comm]
    rwa [sort_insert_of_forall_lt (by simpa using hij), Finset.sort_singleton, List.map_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton] at this

private lemma mul_mem_belowSpan (h : IsTraceRing M T) :
    ∀ (m : ℕ) (j : Fin n), (j : ℕ) < m → ∀ x ∈ belowSpan M T m, x * M j ∈ belowSpan M T m := by
  intro m
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    intro j hj x hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ ihx ihy => simpa [Matrix.add_mul] using add_mem ihx ihy
    | smul c x _ ihx => simpa [smul_mul_assoc] using (belowSpan M T (m + 1)).smul_mem c ihx
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      by_cases hlow : ∀ i ∈ s, (i : ℕ) < m
      · have hmem : ((s.sort (· ≤ ·)).map M).prod ∈ belowSpan M T m :=
          Submodule.subset_span ⟨s, hlow, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjm
        · exact belowSpan_mono m.le_succ (ih j hjm _ hmem)
        · subst hjm
          exact mul_mem_belowSpan_succ hmem
      · push Not at hlow
        obtain ⟨k, hk, hkm⟩ := hlow
        obtain rfl : (k : ℕ) = m := le_antisymm (Nat.lt_succ_iff.mp (hs k hk)) hkm
        have hlt : ∀ i ∈ s.erase k, i < k := fun i hi => by
          obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
          exact lt_of_le_of_ne (Fin.le_def.mpr (Nat.lt_succ_iff.mp (hs i his))) hne
        have hdec : ((s.sort (· ≤ ·)).map M).prod =
            (((s.erase k).sort (· ≤ ·)).map M).prod * M k := by
          conv_lhs => rw [← Finset.insert_erase hk, sort_insert_of_forall_lt hlt]
          simp
        have hmem : (((s.erase k).sort (· ≤ ·)).map M).prod ∈ belowSpan M T k :=
          Submodule.subset_span ⟨s.erase k, fun i hi => hlt i hi, rfl⟩
        simp only [hdec]
        set p := (((s.erase k).sort (· ≤ ·)).map M).prod
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjm | hjm
        · rw [mul_assoc, mul_eq_trace_smul_sub_mul (M k) (M j), mul_sub, mul_add, mul_add,
            Algebra.mul_smul_comm, Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_one,
            ← mul_assoc]
          refine sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_
          · exact smul_mem_belowSpan (trace_mem h j) (mul_mem_belowSpan_succ hmem)
          · exact smul_mem_belowSpan (trace_mem h k)
              (belowSpan_mono (Nat.le_succ _) (ih j hjm _ hmem))
          · exact smul_mem_belowSpan
              (sub_mem (trace_mul_mem h k j) (mul_mem (trace_mem h k) (trace_mem h j)))
              (belowSpan_mono (Nat.le_succ _) hmem)
          · exact mul_mem_belowSpan_succ (ih j hjm _ hmem)
        · obtain rfl : j = k := Fin.ext hjm
          rw [mul_assoc, mul_self_eq_trace_smul_sub_one (h.1 j), mul_sub,
            Algebra.mul_smul_comm, mul_one]
          exact sub_mem (smul_mem_belowSpan (trace_mem h j) (mul_mem_belowSpan_succ hmem))
            (belowSpan_mono (Nat.le_succ _) hmem)

/-- Right multiplication by one of the matrices preserves the span of the increasing products over
a ring that contains their traces. -/
lemma mul_mem_span_sortedProd (hdet : ∀ i, (M i).det = 1)
    (htr : ∀ s : Finset (Fin n), s.Nonempty → Matrix.trace ((s.sort (· ≤ ·)).map M).prod ∈ T)
    {x : Matrix (Fin 2) (Fin 2) R}
    (hx : x ∈ Submodule.span T (Set.range fun s : Finset (Fin n) =>
      ((s.sort (· ≤ ·)).map M).prod)) (j : Fin n) :
    x * M j ∈ Submodule.span T (Set.range fun s : Finset (Fin n) =>
      ((s.sort (· ≤ ·)).map M).prod) := by
  have huniv : {s : Finset (Fin n) | ∀ i ∈ s, (i : ℕ) < n} = Set.univ :=
    Set.eq_univ_of_forall fun s i _ => i.isLt
  have := mul_mem_belowSpan ⟨hdet, htr⟩ n j j.isLt x (by
    rwa [belowSpan, huniv, Set.image_univ])
  rwa [belowSpan, huniv, Set.image_univ] at this

end Span

section Representation

variable {G : Type*} [Group G] {n : ℕ}

/-- The image of a group element under a representation into `SL(2, R)` lies in the span of the
increasing products of generators, over any ring that contains the traces of these products. -/
lemma coe_mem_span_sortedProd {a : Fin n → G} (ha : Subgroup.closure (Set.range a) = ⊤)
    (ρ : G →* SpecialLinearGroup (Fin 2) R) {T : Subring R}
    (htr : ∀ s : Finset (Fin n), s.Nonempty →
      Matrix.trace (ρ ((s.sort (· ≤ ·)).map a).prod : Matrix (Fin 2) (Fin 2) R) ∈ T) (g : G) :
    (ρ g : Matrix (Fin 2) (Fin 2) R) ∈ Submodule.span T (Set.range fun s : Finset (Fin n) =>
      (ρ ((s.sort (· ≤ ·)).map a).prod : Matrix (Fin 2) (Fin 2) R)) := by
  set M : Fin n → Matrix (Fin 2) (Fin 2) R := fun i => (ρ (a i) : Matrix (Fin 2) (Fin 2) R)
  have hprod : ∀ s : Finset (Fin n),
      (ρ ((s.sort (· ≤ ·)).map a).prod : Matrix (Fin 2) (Fin 2) R) =
        ((s.sort (· ≤ ·)).map M).prod := fun s => by
    generalize s.sort (· ≤ ·) = l
    induction l with
    | nil => simp
    | cons i l ih => simp [← ih, M]
  simp only [hprod] at htr ⊢
  set S := Submodule.span T (Set.range fun s : Finset (Fin n) =>
    ((s.sort (· ≤ ·)).map M).prod) with hS
  have hstep : ∀ j, ∀ x ∈ S, x * M j ∈ S := fun j x hx =>
    mul_mem_span_sortedProd (fun i => (ρ (a i)).2) htr hx j
  suffices h : ∀ x ∈ S, x * (ρ g : Matrix (Fin 2) (Fin 2) R) ∈ S by
    simpa using h 1 (Submodule.subset_span ⟨∅, by simp⟩)
  have hg : g ∈ Subgroup.closure (Set.range a) := ha ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_right with
  | one => simp
  | mul_right x hx y hy ih =>
    obtain ⟨j, rfl⟩ := hy
    intro m hm
    simpa [map_mul, ← mul_assoc] using hstep j _ (ih m hm)
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨j, rfl⟩ := hy
    intro m hm
    have hinv : ((ρ (a j))⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).1 =
        Matrix.trace (M j) • 1 - M j := by
      ext k l
      fin_cases k <;> fin_cases l <;>
        simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, M]
    rw [map_mul, map_inv, SpecialLinearGroup.coe_mul, hinv, ← mul_assoc, mul_sub,
      Algebra.mul_smul_comm, mul_one]
    have htrj : Matrix.trace (M j) ∈ T := by simpa using htr {j} (Finset.singleton_nonempty j)
    exact sub_mem (S.smul_mem ⟨_, htrj⟩ (ih m hm)) (hstep j _ (ih m hm))

/-- Every trace of a representation into `SL(2, R)` lies in each subring that contains the traces
of the increasing products of generators. -/
lemma trace_mem_of_sortedProd {a : Fin n → G} (ha : Subgroup.closure (Set.range a) = ⊤)
    (ρ : G →* SpecialLinearGroup (Fin 2) R) {T : Subring R}
    (htr : ∀ s : Finset (Fin n), s.Nonempty →
      Matrix.trace (ρ ((s.sort (· ≤ ·)).map a).prod : Matrix (Fin 2) (Fin 2) R) ∈ T) (g : G) :
    Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R) ∈ T := by
  have key : ∀ x ∈ Submodule.span T (Set.range fun s : Finset (Fin n) =>
      (ρ ((s.sort (· ≤ ·)).map a).prod : Matrix (Fin 2) (Fin 2) R)), Matrix.trace x ∈ T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · exact htr s hs
    | zero => simp
    | add x y _ _ ihx ihy => simpa [Matrix.trace_add] using add_mem ihx ihy
    | smul c x _ ih =>
      rw [Subring.smul_def, Matrix.trace_smul, smul_eq_mul]
      exact mul_mem c.2 ih
  exact key _ (coe_mem_span_sortedProd ha ρ htr g)

end Representation

end Canon.CharacterVariety
