import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fin.Parity
import Mathlib.Tactic.Abel

/-!
# Cochains on all tuples of vertices

A cochain on a set of vertices is a function of a number of vertices, in any order and with
repetitions.  Such cochains have no cohomology.  A cochain that is given on the tuples in a horn,
or in the boundary of a simplex, extends to all tuples with a given coboundary; on the boundary
there is one condition if the coboundary is a function of as many vertices as there are.
-/

namespace StatementNotions.Cochain

variable {ι A : Type*} [AddCommGroup A]

/-- The coboundary of a cochain. -/
def coboundary {m : ℕ} (c : (Fin m → ι) → A) (v : Fin (m + 1) → ι) : A :=
  ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • c (i.removeNth v)

/-- The coboundary of the cone of a cochain with apex `k`. -/
theorem coboundary_cons {m : ℕ} (c : (Fin (m + 1) → ι) → A) (k : ι) (v : Fin (m + 1) → ι) :
    coboundary (fun w => c (Fin.cons k w)) v = c v - coboundary c (Fin.cons k v) := by
  have h (i : Fin (m + 1)) : i.succ.removeNth (Fin.cons k v : Fin (m + 2) → ι) =
      Fin.cons k (i.removeNth v) := Fin.cons_comp_succ_succAbove k v i
  have h0 : (0 : Fin (m + 2)).removeNth (Fin.cons k v : Fin (m + 2) → ι) = v := by
    funext j
    simp [Fin.removeNth]
  unfold coboundary
  rw [Fin.sum_univ_succ (n := m + 1), h0]
  simp only [h, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_smul, Finset.sum_neg_distrib]
  abel

/-- A coboundary is a cocycle. -/
theorem coboundary_coboundary {m : ℕ} (c : (Fin m → ι) → A) (v : Fin (m + 2) → ι) :
    coboundary (coboundary c) v = 0 := by
  unfold coboundary
  simp only [Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product' Finset.univ Finset.univ
    (fun (i : Fin (m + 2)) (j : Fin (m + 1)) =>
      (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) • c (j.removeNth (i.removeNth v)))]
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩ -
    dsimp only
    rw [Fin.neg_one_pow_succAbove_add_predAbove, ← Fin.removeNth_removeNth_eq_swap, neg_smul]
    exact add_neg_cancel _
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · rintro ⟨i, j⟩ -
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

/-- The coboundary of a sum. -/
theorem coboundary_add {m : ℕ} (c c' : (Fin m → ι) → A) (v : Fin (m + 1) → ι) :
    coboundary (fun w => c w + c' w) v = coboundary c v + coboundary c' v := by
  simp only [coboundary, smul_add, Finset.sum_add_distrib]

/-- The coboundary of a difference. -/
theorem coboundary_sub {m : ℕ} (c c' : (Fin m → ι) → A) (v : Fin (m + 1) → ι) :
    coboundary (fun w => c w - c' w) v = coboundary c v - coboundary c' v := by
  simp only [coboundary, smul_sub, Finset.sum_sub_distrib]

/-- The coboundary of a cochain that vanishes on the faces of a tuple. -/
theorem coboundary_eq_zero {m : ℕ} {c : (Fin m → ι) → A} {v : Fin (m + 1) → ι}
    (h : ∀ i : Fin (m + 1), c (i.removeNth v) = 0) : coboundary c v = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [h, smul_zero]

/-- A tuple of vertices misses a vertex other than `k`: it lies in the horn at `k`. -/
def InHorn {m : ℕ} (k : ι) (v : Fin m → ι) : Prop :=
  ∃ j ≠ k, ∀ i, v i ≠ j

/-- The cone of a tuple in the horn lies in the horn. -/
theorem InHorn.cons {m : ℕ} {k : ι} {v : Fin m → ι} (h : InHorn k v) :
    InHorn k (Fin.cons k v : Fin (m + 1) → ι) := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, Fin.cases hj.symm h⟩

/-- A cochain given on the tuples in the horn at `k`, with a given coboundary there that is a
cocycle, extends to all tuples. -/
theorem exists_extension {m : ℕ} (k : ι) (c : (Fin (m + 1) → ι) → A)
    (y : (Fin (m + 2) → ι) → A) (hy : ∀ v, coboundary y v = 0)
    (h : ∀ v, InHorn k v → coboundary c v = y v) :
    ∃ x : (Fin (m + 1) → ι) → A, (∀ v, InHorn k v → x v = c v) ∧ ∀ v, coboundary x v = y v := by
  refine ⟨fun v => y (Fin.cons k v) +
    coboundary (fun w => c (Fin.cons k w) - y (Fin.cons k (Fin.cons k w))) v, fun v hv => ?_,
    fun v => ?_⟩
  · dsimp only
    rw [coboundary_cons (fun w => c w - y (Fin.cons k w)), coboundary_sub, coboundary_cons, hy,
      h _ hv.cons]
    abel
  · rw [coboundary_add, coboundary_cons, coboundary_coboundary, hy]
    abel

/-- A tuple of vertices misses one of the vertices: it lies in the boundary. -/
def InBoundary {m : ℕ} (v : Fin m → ι) : Prop :=
  ∃ j, ∀ i, v i ≠ j

open scoped Classical in
/-- Let the vertices of a simplex be listed by `e`.  A cocycle on the tuples of these vertices that
vanishes on the boundary is the coboundary of such a cochain, if it vanishes on `e` when it is a
function of as many vertices. -/
theorem exists_relative {n m : ℕ} (e : Fin n → ι) (he : Function.Injective e)
    (z : (Fin (m + 1) → ι) → A)
    (hz : ∀ v, (∀ i, v i ∈ Set.range e) → (∃ j, ∀ i, v i ≠ e j) → z v = 0)
    (hz' : ∀ v, (∀ i, v i ∈ Set.range e) → coboundary z v = 0)
    (h : ∀ h : m + 1 = n, z (fun i => e (i.cast h)) = 0) :
    ∃ w : (Fin m → ι) → A, (∀ v, (∃ j, ∀ i, v i ≠ e j) → (∀ i, v i ∈ Set.range e) → w v = 0) ∧
      ∀ v, (∀ i, v i ∈ Set.range e) → coboundary w v = z v := by
  induction n generalizing m with
  | zero => exact ⟨0, fun _ ⟨j, _⟩ => j.elim0, fun v hv => (hv 0).elim fun j _ => j.elim0⟩
  | succ n ih =>
    obtain _ | m := m
    · refine ⟨0, fun _ _ _ => rfl, fun v hv => (coboundary_eq_zero fun _ => rfl).trans ?_⟩
      obtain _ | n := n
      · obtain ⟨j, hj⟩ := hv 0
        rw [← h rfl]
        refine congrArg z (funext fun i => ?_)
        rw [show i = 0 by omega, ← hj]
        exact congrArg e (by omega)
      · obtain ⟨j, hj⟩ := hv 0
        obtain ⟨j', hj'⟩ := exists_ne j
        refine (hz v hv ⟨j', fun i h' => hj' (he ?_)⟩).symm
        rw [← h', show i = 0 by omega, hj]
    · have hk (v : Fin (m + 1) → ι) (hv : ∀ i, v i ∈ Set.range e) (i : Fin (m + 2)) :
          (Fin.cons (e 0) v : Fin (m + 2) → ι) i ∈ Set.range e := by
        cases i using Fin.cases with
        | zero => exact ⟨0, rfl⟩
        | succ i => exact hv i
      have ht {m : ℕ} {v : Fin m → ι} (hv : ∀ i, v i ∈ Set.range (e ∘ Fin.succ)) (i : Fin m) :
          v i ∈ Set.range e := Set.range_comp_subset_range _ _ (hv i)
      have ht' {m : ℕ} {v : Fin m → ι} (hv : ∀ i, v i ∈ Set.range (e ∘ Fin.succ)) (i : Fin m) :
          v i ≠ e 0 := by
        obtain ⟨j, hj⟩ := hv i
        exact hj ▸ fun h' => Fin.succ_ne_zero j (he h')
      obtain ⟨u, hu, hu'⟩ := ih (e ∘ Fin.succ) (he.comp (Fin.succ_injective n))
        (fun v => z (Fin.cons (e 0) v))
        (fun v hv ⟨j, hj⟩ => hz _ (hk v (ht hv)) ⟨j.succ, fun i => by
          cases i using Fin.cases with
          | zero => exact fun h' => Fin.succ_ne_zero j (he h').symm
          | succ i => exact hj i⟩)
        (fun v hv => by
          rw [coboundary_cons, hz v (ht hv) ⟨0, ht' hv⟩, zero_sub, neg_eq_zero]
          refine hz' _ fun i => ?_
          cases i using Fin.cases with
          | zero => exact ⟨0, rfl⟩
          | succ i => exact ht hv i)
        (fun h' => by
          rw [← h (congrArg (· + 1) h')]
          refine congrArg z (funext fun i => ?_)
          cases i using Fin.cases <;> rfl)
      let u' : (Fin m → ι) → A := fun v => if ∀ i, v i ≠ e 0 then u v else 0
      have hr {v : Fin (m + 1) → ι} (hv : ∀ i, v i ∈ Set.range e) (hv' : ∀ i, v i ≠ e 0)
          (i : Fin (m + 1)) : v i ∈ Set.range (e ∘ Fin.succ) := by
        obtain ⟨j, hj⟩ := hv i
        have h0 : j ≠ 0 := fun h' => hv' i (by rw [← hj, h'])
        exact ⟨j.pred h0, by rw [← hj, Function.comp_apply, Fin.succ_pred]⟩
      refine ⟨fun v => z (Fin.cons (e 0) v) - coboundary u' v, fun v ⟨j, hj⟩ hv => ?_,
        fun v hv => ?_⟩
      · cases j using Fin.cases with
        | zero =>
          dsimp only
          rw [← hu' v (hr hv hj), sub_eq_zero]
          exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos fun l => hj _).symm
        | succ j =>
          dsimp only
          rw [hz _ (hk v hv) ⟨j.succ, fun i => ?_⟩, zero_sub, neg_eq_zero]
          · refine coboundary_eq_zero fun i => ?_
            by_cases hi : ∀ l, i.removeNth v l ≠ e 0
            · refine (if_pos hi).trans (hu _ ⟨j, fun l => hj _⟩ fun l => ?_)
              obtain ⟨j', hj'⟩ := hv (i.succAbove l)
              have h0 : j' ≠ 0 := fun h' => hi l (by rw [← h', hj']; rfl)
              exact ⟨j'.pred h0, by rw [Function.comp_apply, Fin.succ_pred, hj']; rfl⟩
            · exact if_neg hi
          · cases i using Fin.cases with
            | zero => exact fun h' => Fin.succ_ne_zero j (he h').symm
            | succ i => exact hj i
      · rw [coboundary_sub, coboundary_coboundary, sub_zero, coboundary_cons, hz', sub_zero]
        intro i
        cases i using Fin.cases with
        | zero => exact ⟨0, rfl⟩
        | succ i => exact hv i

/-- A cochain given on the boundary of a simplex, with a given coboundary there that is a cocycle,
extends to the simplex.  If the coboundary is a function of all vertices, it must be the given one
on the simplex itself. -/
theorem exists_extension_boundary {n m : ℕ} (c : (Fin m → Fin n) → A)
    (y : (Fin (m + 1) → Fin n) → A) (hy : ∀ v, coboundary y v = 0)
    (h : ∀ v, InBoundary v → coboundary c v = y v)
    (h' : ∀ h : m + 1 = n, coboundary c (Fin.cast h) = y (Fin.cast h)) :
    ∃ x : (Fin m → Fin n) → A, (∀ v, InBoundary v → x v = c v) ∧ ∀ v, coboundary x v = y v := by
  obtain ⟨w, hw, hw'⟩ := exists_relative (id : Fin n → Fin n) Function.injective_id
    (fun v => y v - coboundary c v) (fun v _ hv => by rw [h v hv, sub_self])
    (fun v _ => by rw [coboundary_sub, hy, coboundary_coboundary, sub_zero])
    fun h'' => sub_eq_zero.2 (h' h'').symm
  refine ⟨fun v => c v + w v, fun v hv => ?_, fun v => ?_⟩
  · dsimp only
    rw [hw v hv fun i => ⟨v i, rfl⟩, add_zero]
  · rw [coboundary_add, hw' v fun i => ⟨v i, rfl⟩]
    abel

open scoped Classical in
/-- A simplex has a cocycle that vanishes on the boundary and has a given value on the list of the
vertices. -/
theorem exists_generator (n : ℕ) (a : A) : ∃ z : (Fin n → Fin n) → A,
    (∀ v, InBoundary v → z v = 0) ∧ (∀ v, coboundary z v = 0) ∧ z id = a := by
  induction n with
  | zero => exact ⟨fun _ => a, fun _ ⟨j, _⟩ => j.elim0, fun v => (v 0).elim0, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz, hz', rfl⟩ := ih
    let u (v : Fin n → Fin (n + 1)) : A :=
      if h : ∀ i, v i ≠ 0 then z fun i => (v i).pred (h i) else 0
    refine ⟨coboundary u, fun v ⟨j, hj⟩ => ?_, coboundary_coboundary u, ?_⟩
    · cases j using Fin.cases with
      | zero =>
        rw [← hz' fun i => (v i).pred (hj i)]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (dif_pos fun l => hj _)
      | succ j =>
        refine coboundary_eq_zero fun i => ?_
        by_cases hi : ∀ l, i.removeNth v l ≠ 0
        · exact (dif_pos hi).trans (hz _ ⟨j, fun l h => hj (i.succAbove l) (by
            rw [← h, Fin.succ_pred]
            rfl)⟩)
        · exact dif_neg hi
    · rw [coboundary, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
      · refine (one_smul ℤ _).trans ((dif_pos fun i => Fin.succ_ne_zero i).trans ?_)
        exact congrArg z (funext fun i => Fin.pred_succ i)
      · intro i _
        obtain _ | n := n
        · exact i.elim0
        · rw [show u (i.succ.removeNth id) = 0 from dif_neg fun h => h 0 rfl, smul_zero]

end StatementNotions.Cochain
