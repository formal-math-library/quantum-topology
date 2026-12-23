import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Active
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Splitting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Permutations of rows which keep the order on every line

If two adjacent rows are active on no common line they may be exchanged by grid moves: by a
commutation when their markings are in four columns, and through stabilisations when they share
a column. Hence every permutation of rows that keeps the order of rows active on a common line
is a composite of grid moves.
-/

namespace Canon.GridDiagram

open Finset Equiv

variable {n : ℕ} (G : GridDiagram n)

/-- The grid diagram with its rows permuted. -/
def relabelRows (π : Perm (Fin n)) : GridDiagram n where
  O := π * G.O
  X := π * G.X
  O_ne_X i h := G.O_ne_X i (π.injective h)
  pos := G.pos

@[simp]
theorem relabelRows_O (π : Perm (Fin n)) (i : Fin n) : (G.relabelRows π).O i = π (G.O i) := rfl

@[simp]
theorem relabelRows_X (π : Perm (Fin n)) (i : Fin n) : (G.relabelRows π).X i = π (G.X i) := rfl

theorem relabelRows_relabelRows (π σ : Perm (Fin n)) :
    (G.relabelRows σ).relabelRows π = G.relabelRows (π * σ) := by
  simp only [relabelRows, mul_assoc]

theorem isActive_relabelRows (π : Perm (Fin n)) (t r : Fin n) :
    (G.relabelRows π).IsActive t (π r) ↔ G.IsActive t r := by
  have hO : (G.relabelRows π).O.symm (π r) = G.O.symm r :=
    (symm_apply_eq _).2 (by simp)
  have hX : (G.relabelRows π).X.symm (π r) = G.X.symm r :=
    (symm_apply_eq _).2 (by simp)
  rw [IsActive, IsActive, hO, hX]

/-- Exchanging the two new rows of a stabilisation exchanges their roles. -/
theorem swap_succAbove {p q : Fin (n + 1)} {j : Fin n}
    (h : (p = j.castSucc ∧ q = j.succ) ∨ (p = j.succ ∧ q = j.castSucc)) (v : Fin n) :
    swap p q (p.succAbove v) = q.succAbove v := by
  rcases succAbove_adjacent h v with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂, h₃⟩
  · rw [h₁, h₂, swap_apply_right]
  · rw [swap_apply_of_ne_of_ne h₂ h₃, h₁]

/-- The permutation induced between the columns other than `c` and the rows other than the image
of `c`. -/
theorem exists_perm_erase (f : Perm (Fin (n + 1))) (c : Fin (n + 1)) :
    ∃ g : Perm (Fin n), ∀ s, (f c).succAbove (g s) = f (c.succAbove s) := by
  have h : ∀ s, f (c.succAbove s) ∈ Set.range (f c).succAbove := fun s ↦ by
    rw [Fin.range_succAbove, Set.mem_compl_singleton_iff, f.injective.ne_iff]
    exact Fin.succAbove_ne _ _
  choose g hg using h
  have hinj : Function.Injective g := fun a b e ↦
    Fin.succAbove_right_injective (f.injective ((hg a).symm.trans ((congrArg _ e).trans (hg b))))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), hg⟩

/-- Two adjacent rows that share exactly one column may be exchanged: both diagrams are
stabilisations of the one with the two rows merged. -/
theorem moveReachable_swap_of_touch {i j : Fin n} (hij : j.val = i.val + 1) {c : Fin n}
    (hc : (G.O c = i ∧ G.X c = j) ∨ (G.O c = j ∧ G.X c = i))
    (hd : ∀ x, ¬(G.O x = G.X c ∧ G.X x = G.O c)) :
    G.MoveReachable (G.relabelRows (swap i j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := G.pos; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k : Fin m, k.castSucc = i :=
    ⟨⟨i.val, by have := j.isLt; omega⟩, Fin.ext rfl⟩
  obtain rfl : j = k.succ := Fin.ext (by simpa using hij)
  have h : (G.O c = k.castSucc ∧ G.X c = k.succ) ∨ (G.O c = k.succ ∧ G.X c = k.castSucc) := hc
  obtain ⟨O', hO⟩ := exists_perm_erase G.O c
  obtain ⟨X', hX⟩ := exists_perm_erase G.X c
  have hne : ∀ s, O' s ≠ X' s := fun s e ↦ by
    have h₁ := hO s
    have h₂ := hX s
    rw [← e] at h₂
    rcases succAbove_adjacent h (O' s) with ⟨-, e₁, e₂⟩ | ⟨-, e₁, -⟩
    · exact hd _ ⟨h₁.symm.trans e₁, h₂.symm.trans e₂⟩
    · exact G.O_ne_X _ (h₁.symm.trans (e₁.trans h₂))
  let G₀ : GridDiagram m := ⟨O', X', hne, k.pos⟩
  have hs : swap k.castSucc k.succ = swap (G.O c) (G.X c) := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exact swap_comm _ _
  refine (moveReachable_symm (IsSplitting.moveReachable (G := G₀) (H := G) (j := k) (c := c)
    (p := G.O c) (q := G.X c) ⟨h, rfl, rfl, fun s ↦ ⟨(hO s).symm, (hX s).symm⟩⟩)).trans
    (IsSplitting.moveReachable (G := G₀) (j := k) (c := c) (p := G.X c) (q := G.O c)
      ⟨?_, by simp [hs], by simp [hs], fun s ↦ ⟨?_, ?_⟩⟩)
  · rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
  · rw [relabelRows_O, hs, ← hO, swap_succAbove h]
  · rw [relabelRows_X, hs, ← hX, swap_comm, swap_succAbove
      (h.symm.imp (fun h ↦ ⟨h.2, h.1⟩) (fun h ↦ ⟨h.2, h.1⟩))]

/-- Two adjacent rows that share both their columns may be exchanged. -/
theorem moveReachable_swap_of_double {i j : Fin n} (hij : j.val = i.val + 1) {t c : Fin n}
    (htO : G.O t = i) (htX : G.X t = j) (hcO : G.O c = j) (hcX : G.X c = i) :
    G.MoveReachable (G.relabelRows (swap i j)) := by
  obtain ⟨H, hOz, hXz, hH, hst⟩ :=
    G.exists_split i (Fin.last n) i.succ i.castSucc (Or.inr ⟨rfl, rfl⟩)
  have hp : i.succ.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ (by
    simp [Fin.le_def, hij])
  have hq : i.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ (by
    simp [Fin.le_def, hij])
  let T : Perm (Fin (n + 1)) := swap i.succ j.succ
  let S : Perm (Fin (n + 1)) := swap i.castSucc i.succ
  have hTq : T i.castSucc = i.castSucc := swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]; omega)
  -- the lower pair of rows, then the upper pair
  have step₁ : H.MoveReachable (H.relabelRows T) := by
    refine H.moveReachable_swap_of_touch (by simp [hij]) (c := (Fin.last n).succAbove c)
      (Or.inr ⟨by rw [(hH c).1, hcO, hp], by rw [(hH c).2, hcX]; simp⟩) ?_
    rintro x ⟨h₁, h₂⟩
    rw [(hH c).2, hcX, Fin.succAbove_castSucc_self] at h₁
    obtain rfl : x = Fin.last n := H.O.injective (h₁.trans hOz.symm)
    rw [(hH c).1, hcO, hp, hXz] at h₂
    simp [Fin.ext_iff] at h₂
    omega
  have step₂ : (H.relabelRows T).MoveReachable ((H.relabelRows T).relabelRows S) := by
    have ht₁ : (H.relabelRows T).O ((Fin.last n).succAbove t) = i.castSucc := by
      rw [relabelRows_O, (hH t).1, htO, Fin.succAbove_succ_self, hTq]
    have ht₂ : (H.relabelRows T).X ((Fin.last n).succAbove t) = i.succ := by
      rw [relabelRows_X, (hH t).2, htX, hq, swap_apply_right]
    refine moveReachable_swap_of_touch _ (by simp) (Or.inl ⟨ht₁, ht₂⟩) ?_
    rintro x ⟨h₁, h₂⟩
    rw [ht₂, relabelRows_O] at h₁
    rw [ht₁, relabelRows_X, ← hTq, T.injective.eq_iff, ← hXz, H.X.injective.eq_iff] at h₂
    rw [h₂, hOz, swap_apply_left] at h₁
    simp [Fin.ext_iff] at h₁
    omega
  have key : ∀ v, S (T (i.succ.succAbove v)) = j.succ.succAbove (swap i j v) ∧
      S (T (i.castSucc.succAbove v)) = j.castSucc.succAbove (swap i j v) := fun v ↦ by
    simp only [S, T, swap_apply_def, Fin.succAbove, Fin.lt_def, Fin.ext_iff,
      apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
    constructor <;> split_ifs <;> omega
  refine (hst.moveReachable.trans (step₁.trans step₂)).trans (moveReachable_symm
    (IsSplitting.moveReachable (G := G.relabelRows (swap i j)) (j := j) (c := Fin.last n)
      (p := j.succ) (q := j.castSucc) ⟨Or.inr ⟨rfl, rfl⟩, ?_, ?_, fun s ↦ ?_⟩))
  · rw [relabelRows_O, relabelRows_O, hOz, swap_apply_left]
    exact swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, hij]; omega) (by simp [Fin.ext_iff, hij])
  · rw [relabelRows_X, relabelRows_X, hXz, hTq]
    exact (swap_apply_left _ _).trans (Fin.ext (by simp [hij]))
  · simp only [relabelRows_O, relabelRows_X, (hH s).1, (hH s).2]
    exact ⟨(key _).1, (key _).2⟩

/-- Two arcs with four ends and no common line lie each in one gap of the other. -/
theorem nonInterleaved_of_disjoint {a b c d : Fin n} (hab : a ≠ b)
    (hcd : c ≠ d) (had : a ≠ d) (hbc : b ≠ c) (h₁ : ¬(d - a).val ≤ (b - a).val)
    (h₂ : ¬(b - c).val ≤ (d - c).val) : InOpenArc b a c ∧ InOpenArc b a d := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  simp only [InOpenArc, val_sub_eq, Fin.le_def, ne_eq, Fin.ext_iff] at *
  constructor <;> constructor <;> split_ifs at * <;> omega

/-- Two adjacent rows that are active on no common line may be exchanged. -/
theorem moveReachable_swap {i j : Fin n} (hij : j.val = i.val + 1)
    (hdis : ∀ t, ¬(G.IsActive t i ∧ G.IsActive t j)) :
    G.MoveReachable (G.relabelRows (swap i j)) := by
  have hi := G.O.apply_symm_apply i
  have hi' := G.X.apply_symm_apply i
  have hj := G.O.apply_symm_apply j
  have hj' := G.X.apply_symm_apply j
  by_cases had : G.O.symm i = G.X.symm j <;> by_cases hbc : G.X.symm i = G.O.symm j
  · exact G.moveReachable_swap_of_double hij hi (by rw [had, hj']) hj (by rw [← hbc, hi'])
  · refine G.moveReachable_swap_of_touch hij (c := G.O.symm i)
      (Or.inl ⟨hi, by rw [had, hj']⟩) fun x h ↦ hbc ?_
    rw [← eq_symm_apply, ← eq_symm_apply, had, hj', ← had, hi] at h
    exact h.2.symm.trans h.1
  · refine G.moveReachable_swap_of_touch hij (c := G.X.symm i)
      (Or.inr ⟨by rw [hbc, hj], hi'⟩) fun x h ↦ had ?_
    rw [← eq_symm_apply, ← eq_symm_apply, hi', hbc, hj] at h
    exact h.1.symm.trans h.2
  · refine .single (.commutation (Or.inr ⟨i, j, ?_, ?_, ?_, ?_⟩))
    · have := i.isLt
      simp only [val_sub_eq, Fin.le_def]
      split_ifs <;> omega
    · show NonInterleaved (G.O.symm i) (G.X.symm i) (G.O.symm j) (G.X.symm j)
      refine Or.inr (nonInterleaved_of_disjoint (G.O_symm_ne_X_symm i)
        (G.O_symm_ne_X_symm j) had hbc (fun h ↦ ?_) (fun h ↦ ?_))
      · exact hdis _ ⟨(G.isActive_iff _ _).2 ⟨Ne.symm had, h⟩, Or.inr rfl⟩
      · exact hdis _ ⟨Or.inr rfl, (G.isActive_iff _ _).2 ⟨hbc, h⟩⟩
    · exact Equiv.ext fun x ↦ (symm_apply_eq _).2 (by simp [transpose])
    · exact Equiv.ext fun x ↦ (symm_apply_eq _).2 (by simp [transpose])

/-- A permutation of rows that keeps the order of any two rows active on a common line is a
composite of grid moves. -/
theorem moveReachable_relabelRows (π : Perm (Fin n))
    (h : ∀ t r s, G.IsActive t r → G.IsActive t s → r < s → π r < π s) :
    G.MoveReachable (G.relabelRows π) := by
  suffices H : ∀ (k : ℕ) (G : GridDiagram n) (π : Perm (Fin n)),
      ((n : ℤ) * (n * n) - ∑ r : Fin n, (r : ℤ) * (π r : ℤ)).toNat < k →
      (∀ t r s, G.IsActive t r → G.IsActive t s → r < s → π r < π s) →
      G.MoveReachable (G.relabelRows π) from H _ G π (Nat.lt_succ_self _) h
  intro k
  induction k with
  | zero => intro G π hk; omega
  | succ k ih =>
    intro G π hk h
    by_cases hπ : ∃ i j : Fin n, j.val = i.val + 1 ∧ π j < π i
    · obtain ⟨i, j, hij, hlt⟩ := hπ
      have hne : i ≠ j := fun e ↦ by subst e; omega
      have hdis : ∀ t, ¬(G.IsActive t i ∧ G.IsActive t j) := fun t ⟨ht, ht'⟩ ↦
        lt_asymm hlt (h t i j ht ht' (by rw [Fin.lt_def]; omega))
      have hsum : ∑ r : Fin n, (r : ℤ) * (π r : ℤ) <
          ∑ r : Fin n, (r : ℤ) * ((π * swap i j) r : ℤ) := by
        rw [← Equiv.sum_comp (swap i j) (fun r : Fin n ↦ (r : ℤ) * ((π * swap i j) r : ℤ)),
          ← sub_pos, ← sum_sub_distrib, Fintype.sum_eq_add i j hne fun r hr ↦ by
            simp [swap_apply_of_ne_of_ne hr.1 hr.2]]
        simp [swap_apply_left, swap_apply_right]
        have h₁ : ((j : ℕ) : ℤ) = (i : ℕ) + 1 := by omega
        have h₂ : ((π j : ℕ) : ℤ) < (π i : ℕ) := by exact_mod_cast hlt
        rw [h₁]
        linarith
      have hbound : ∑ r : Fin n, (r : ℤ) * ((π * swap i j) r : ℤ) ≤ (n : ℤ) * (n * n) := by
        refine (sum_le_card_nsmul univ _ ((n : ℤ) * n) fun r _ ↦ ?_).trans (le_of_eq (by simp))
        refine mul_le_mul (by omega) (by omega) (by positivity) (by positivity)
      have hG : G.relabelRows π = (G.relabelRows (swap i j)).relabelRows (π * swap i j) := by
        rw [relabelRows_relabelRows, mul_assoc, swap_mul_self, mul_one]
      rw [hG]
      refine (G.moveReachable_swap hij hdis).trans (ih _ _ (by omega) fun t r s hr hs hrs ↦ ?_)
      have hr' : G.IsActive t (swap i j r) :=
        (G.isActive_relabelRows (swap i j) t _).1 (by rwa [swap_apply_self])
      have hs' : G.IsActive t (swap i j s) :=
        (G.isActive_relabelRows (swap i j) t _).1 (by rwa [swap_apply_self])
      refine h t _ _ hr' hs' ?_
      by_contra hge
      simp only [swap_apply_def, Fin.lt_def, Fin.ext_iff] at hge hrs
      have e : r = i ∧ s = j := by
        simp only [Fin.ext_iff]
        split_ifs at hge <;> omega
      obtain ⟨rfl, rfl⟩ := e
      exact hdis t ⟨by simpa using hs', by simpa using hr'⟩
    · push Not at hπ
      have hmono : StrictMono π := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := G.pos; omega⟩
        exact Fin.strictMono_iff_lt_succ.2 fun i ↦ lt_of_le_of_ne
          (hπ i.castSucc i.succ (by simp)) (π.injective.ne (by simp [Fin.ext_iff]))
      obtain rfl : π = 1 := Equiv.ext fun r ↦ congrFun
        ((hmono.range_inj strictMono_id).1 (by simp [π.surjective.range_eq])) r
      exact .refl

end Canon.GridDiagram
