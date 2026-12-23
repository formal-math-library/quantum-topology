import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Canon.Lemmas.Graph.SmallNorm.Models

/-!
# Closed walks at the ends of the diagrams `A`, `D`, `E`

For adjacency numbers `B` on a finite set and a vertex `v`, a family `N` of numbers on the steps
`0, …, k` is a walk from `v` if it satisfies the recursion `N (n + 2) + N n = N (n + 1) B` of the
simple objects of level `k` acting on `v`. Its value at `v` at step `n` is then the multiplicity of
the `n`-th simple object in the internal endomorphisms of `v`. The simple object `n` has trivial
twist exactly if `4 (k + 2)` divides `n (n + 2)`.

* `SmallNormGraph.IsWalk.two_ne_zero`: a vertex of valency at least two returns at step `2`.
* `SmallNormGraph.path_end_support`, `SmallNormGraph.forkLong_support`,
  `SmallNormGraph.eSixEnd_support`, `SmallNormGraph.eEightLong_support`: the ends with trivial
  twist and where their walks return.
* `SmallNormGraph.forkShort_four_ne_zero` and the lemmas on the other ends of `E₆`, `E₇`, `E₈`:
  a step with twist different from `1` at which the walk returns.
-/

namespace SmallNormGraph

/-- The numbers `N` satisfy the recursion of a walk from `v` on the steps `0, …, k`. -/
structure IsWalk {I : Type*} [Fintype I] (B : I → I → ℕ) (v : I) (k : ℕ) (N : ℕ → I → ℕ) :
    Prop where
  /-- The walk starts at `v`. -/
  zero_self : N 0 v = 1
  /-- The walk starts nowhere else. -/
  zero_ne : ∀ j, j ≠ v → N 0 j = 0
  /-- The first step goes to the neighbours of `v`. -/
  one : ∀ j, N 1 j = B v j
  /-- The recursion of the Chebyshev polynomials of the second kind. -/
  step : ∀ n j, n + 2 ≤ k → N (n + 2) j + N n j = ∑ i, N (n + 1) i * B i j

variable {I : Type*} [Fintype I] {B : I → I → ℕ} {v : I} {k : ℕ} {N : ℕ → I → ℕ}

/-- Two families with the same start and the recursion agree on the steps up to `k`. -/
theorem IsWalk.congr (h : IsWalk B v k N) {T : ℕ → I → ℕ} (h0 : ∀ j, T 0 j = N 0 j)
    (h1 : ∀ j, T 1 j = B v j)
    (hs : ∀ n, n + 2 ≤ k → ∀ j, T (n + 2) j + T n j = ∑ i, T (n + 1) i * B i j) :
    ∀ n ≤ k, ∀ j, N n j = T n j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn j
    match n, hn with
    | 0, _ => exact (h0 j).symm
    | 1, _ => rw [h.one, h1]
    | m + 2, hn =>
      have e := h.step m j hn
      have e' := hs m hn j
      have em := ih m (by omega) (by omega) j
      have es : ∑ i, N (m + 1) i * B i j = ∑ i, T (m + 1) i * B i j :=
        Finset.sum_congr rfl fun i _ => by rw [ih (m + 1) (by omega) (by omega) i]
      omega

/-- A walk is given by any table with the same recursion. -/
theorem IsWalk.eq_table [DecidableEq I] (h : IsWalk B v k N) (T : Fin (k + 1) → I → ℕ)
    (h0 : ∀ j, T 0 j = if j = v then 1 else 0) (h1 : ∀ j, T (Fin.ofNat (k + 1) 1) j = B v j)
    (hs : ∀ n < k - 1, ∀ j, T (Fin.ofNat (k + 1) (n + 2)) j + T (Fin.ofNat (k + 1) n) j =
      ∑ i, T (Fin.ofNat (k + 1) (n + 1)) i * B i j)
    {n : ℕ} (hn : n ≤ k) {j : I} : N n j = T (Fin.ofNat (k + 1) n) j := by
  refine h.congr (T := fun n => T (Fin.ofNat (k + 1) n)) (fun j => ?_) h1
    (fun n hn j => hs n (by omega) j) n hn j
  show T (Fin.ofNat (k + 1) 0) j = N 0 j
  rw [show Fin.ofNat (k + 1) 0 = 0 from rfl, h0]
  split_ifs with hj
  · rw [hj, h.zero_self]
  · rw [h.zero_ne j hj]

/-- A vertex of valency at least two in a symmetric graph returns at step `2`. -/
theorem IsWalk.two_ne_zero (h : IsWalk B v k N) (hk : 2 ≤ k) (hB : ∀ a b, B a b = B b a)
    (hv : 2 ≤ ∑ i, B v i) : N 2 v ≠ 0 := by
  have e : N 2 v + N 0 v = ∑ i, N 1 i * B i v := h.step 0 v hk
  have hle : ∑ i, B v i ≤ ∑ i, N 1 i * B i v :=
    Finset.sum_le_sum fun i _ => by rw [h.one, hB i v]; exact Nat.le_mul_self _
  have := h.zero_self
  omega

/-- At a level at least `1` the simple object `2` has twist different from `1`. -/
theorem not_dvd_two (hk : 1 ≤ k) : ¬4 * (k + 2) ∣ 2 * (2 + 2) := fun h => by
  have := Nat.le_of_dvd (by norm_num) h
  omega

/-- At a level at least `5` the simple object `4` has twist different from `1`. -/
theorem not_dvd_four (hk : 5 ≤ k) : ¬4 * (k + 2) ∣ 4 * (4 + 2) := fun h => by
  have := Nat.le_of_dvd (by norm_num) h
  omega

/-- The last simple object has trivial twist exactly if the level is a multiple of `4`. -/
theorem dvd_last_iff (k : ℕ) : 4 * (k + 2) ∣ k * (k + 2) ↔ 4 ∣ k :=
  Nat.mul_dvd_mul_iff_right (by omega)

/-- The walk from the end of the path with `k + 1` vertices visits `j` exactly at step `j`. -/
theorem path_end_apply {N : ℕ → Fin (k + 1) → ℕ}
    (h : IsWalk (onFin pathAdj (k + 1)) 0 k N) :
    ∀ n ≤ k, ∀ j, N n j = if (j : ℕ) = n then 1 else 0 := by
  refine h.congr (fun j => ?_) (fun j => ?_) (fun n hn j => ?_)
  · by_cases hj : j = 0
    · subst hj; rw [h.zero_self]; rfl
    · rw [h.zero_ne j hj, if_neg fun e => hj (Fin.ext (by simpa using e))]
  · dsimp only [onFin, pathAdj]; rw [Fin.val_zero]
    split_ifs <;> simp_all
  · rw [Finset.sum_eq_single ⟨n + 1, by omega⟩ (fun i _ hi => by
      rw [if_neg fun e => hi (Fin.ext e), zero_mul]) (fun e => absurd (Finset.mem_univ _) e)]
    simp only [onFin, pathAdj]
    split_ifs <;> omega

/-- The end of a path returns only at step `0`, once. -/
theorem path_end_support {N : ℕ → Fin (k + 1) → ℕ}
    (h : IsWalk (onFin pathAdj (k + 1)) 0 k N) :
    ∀ n ≤ k, (N n 0 ≠ 0 ↔ n = 0) ∧ N n 0 ≤ 1 := by
  intro n hn
  rw [path_end_apply h n hn 0, Fin.val_zero]
  split_ifs <;> omega

/-- The walk from the long end of the fork: down the path, both short ends, and back. -/
def forkTrack (m n j : ℕ) : ℕ :=
  if n + 2 < m then (if j + n + 1 = m then 1 else 0)
  else if n + 2 = m then (if j = 0 ∨ j = 1 then 1 else 0)
  else (if j + m = n + 3 then 1 else 0)

/-- The long end of the fork with `m` vertices returns exactly at the first and the last of the
steps up to `k = 2 m - 4`, once each. -/
theorem forkLong_support {m : ℕ} (hm : 4 ≤ m) {v : Fin m} (hv : (v : ℕ) + 1 = m)
    {N : ℕ → Fin m → ℕ} (h : IsWalk (onFin forkAdj m) v (2 * m - 4) N) :
    ∀ n ≤ 2 * m - 4, (N n v ≠ 0 ↔ n = 0 ∨ n = 2 * m - 4) ∧ N n v ≤ 1 := by
  have key : ∀ n ≤ 2 * m - 4, ∀ j : Fin m, N n j = forkTrack m n j := by
    refine h.congr (fun j => ?_) (fun j => ?_) (fun n hn j => ?_)
    · by_cases hj : j = v
      · subst hj; rw [h.zero_self]; dsimp only [forkTrack]; split_ifs <;> omega
      · rw [h.zero_ne j hj]
        have : (j : ℕ) + 1 ≠ m := fun e => hj (Fin.ext (by omega))
        dsimp only [forkTrack]; split_ifs <;> omega
    · have := j.isLt
      dsimp only [forkTrack, onFin, forkAdj]
      split_ifs <;> omega
    · have hj := j.isLt
      have before : ∀ t, t + 2 < m → ∀ i : ℕ,
          forkTrack m t i = if i + t + 1 = m then 1 else 0 := fun t ht i => if_pos ht
      have middle : ∀ t, t + 2 = m → ∀ i : ℕ,
          forkTrack m t i = if i = 0 ∨ i = 1 then 1 else 0 := fun t ht i => by
        rw [forkTrack, if_neg (by omega), if_pos ht]
      have after : ∀ t, m < t + 2 → ∀ i : ℕ,
          forkTrack m t i = if i + m = t + 3 then 1 else 0 := fun t ht i => by
        rw [forkTrack, if_neg (by omega), if_neg (by omega)]
      have single : ∀ (t : ℕ) (a : Fin m),
          (∀ i : Fin m, forkTrack m t i = if i = a then 1 else 0) →
          ∑ i : Fin m, forkTrack m t i * onFin forkAdj m i j = forkAdj a j := fun t a ha => by
        rw [Finset.sum_eq_single a (fun i _ hi => by rw [ha i, if_neg hi, zero_mul])
          (fun e => absurd (Finset.mem_univ _) e), ha a, if_pos rfl, one_mul]
        rfl
      rcases Nat.lt_trichotomy (n + 3) m with h3 | h3 | h3
      · rw [single (n + 1) ⟨m - n - 2, by omega⟩ (fun i => by
          rw [before _ (by omega)]; simp only [Fin.ext_iff]; split_ifs <;> omega)]
        rw [before n (by omega)]
        rcases eq_or_lt_of_le (show n + 4 ≤ m by omega) with h4 | h4
        · rw [middle _ (by omega)]; dsimp only [forkAdj]; split_ifs <;> omega
        · rw [before (n + 2) (by omega)]; dsimp only [forkAdj]; split_ifs <;> omega
      · rw [before n (by omega), after (n + 2) (by omega),
          Fintype.sum_eq_add (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩
          (fun e => absurd (congrArg Fin.val e) (by norm_num)) (fun i hi => by
            have h0 : (i : ℕ) ≠ 0 := fun e => hi.1 (Fin.ext e)
            have h1 : (i : ℕ) ≠ 1 := fun e => hi.2 (Fin.ext e)
            rw [middle _ (by omega), if_neg (by omega), zero_mul])]
        rw [middle _ (by omega), middle _ (by omega)]
        dsimp only [onFin, forkAdj]
        split_ifs <;>
          first
            | omega
            | (simp only [true_and, false_and, or_false, false_or] at *; omega)
      · rw [single (n + 1) ⟨n + 4 - m, by omega⟩ (fun i => by
          rw [after _ (by omega)]; simp only [Fin.ext_iff]; split_ifs <;> omega)]
        rw [after (n + 2) (by omega)]
        rcases eq_or_lt_of_le (show m ≤ n + 2 by omega) with h2 | h2
        · rw [middle n (by omega)]; dsimp only [forkAdj]; split_ifs <;> omega
        · rw [after n (by omega)]; dsimp only [forkAdj]; split_ifs <;> omega
  intro n hn
  rw [key n hn v, forkTrack]
  split_ifs <;> omega

/-- A short end of the fork with at least four vertices returns at step `4`. -/
theorem forkShort_four_ne_zero {m : ℕ} (hm : 4 ≤ m) {v : Fin m} (hv : (v : ℕ) ≤ 1)
    {N : ℕ → Fin m → ℕ} (h : IsWalk (onFin forkAdj m) v (2 * m - 4) N) : N 4 v ≠ 0 := by
  have leaf : ∀ n (j : Fin m), (j : ℕ) ≤ 1 →
      ∑ i, N n i * onFin forkAdj m i j = N n ⟨2, by omega⟩ := fun n j hj => by
    rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin m) (fun i _ hi => by
      have : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e)
      have : onFin forkAdj m i j = 0 := by dsimp only [onFin, forkAdj]; split_ifs <;> omega
      rw [this, mul_zero]) (fun e => absurd (Finset.mem_univ _) e)]
    have : onFin forkAdj m ⟨2, by omega⟩ j = 1 := by
      dsimp only [onFin, forkAdj]; split_ifs <;> omega
    rw [this, mul_one]
  let w : Fin m := ⟨1 - (v : ℕ), by omega⟩
  have hw : (w : ℕ) ≤ 1 := by simp only [w]; omega
  have hwv : w ≠ v := fun e => by simp only [w, Fin.ext_iff] at e; omega
  have hmid : N 1 ⟨2, by omega⟩ = 1 := by
    rw [h.one]; dsimp only [onFin, forkAdj]; split_ifs <;> omega
  have hw2 : N 2 w = 1 := by
    have := h.step 0 w (by omega)
    rw [leaf _ _ hw, hmid, h.zero_ne w hwv] at this
    simpa using this
  have hv2 : N 2 v = 0 := by
    have : N 2 v + N 0 v = ∑ i, N 1 i * onFin forkAdj m i v := h.step 0 v (by omega)
    rw [leaf _ _ hv, hmid, h.zero_self] at this
    omega
  have hx2 : N 2 ⟨3, by omega⟩ = 1 := by
    have := h.step 0 ⟨3, by omega⟩ (by omega)
    rw [h.zero_ne _ (fun e => by simp only [Fin.ext_iff] at e; omega),
      Finset.sum_eq_single (⟨2, by omega⟩ : Fin m) (fun i _ hi => by
        have : (i : ℕ) ≠ 2 := fun e => hi (Fin.ext e)
        have : N 1 i = 0 := by rw [h.one]; dsimp only [onFin, forkAdj]; split_ifs <;> omega
        rw [this, zero_mul]) (fun e => absurd (Finset.mem_univ _) e), hmid] at this
    simpa [onFin, forkAdj] using this
  have hmid3 : 2 ≤ N 3 ⟨2, by omega⟩ + 1 := by
    have : N 3 ⟨2, by omega⟩ + N 1 ⟨2, by omega⟩ =
        ∑ i, N 2 i * onFin forkAdj m i ⟨2, by omega⟩ := h.step 1 ⟨2, by omega⟩ (by omega)
    rw [hmid] at this
    have hsub : ∑ i ∈ ({w, ⟨3, by omega⟩} : Finset (Fin m)), N 2 i * onFin forkAdj m i ⟨2, by omega⟩ ≤
        ∑ i, N 2 i * onFin forkAdj m i ⟨2, by omega⟩ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair (fun e => by simp only [w, Fin.ext_iff] at e; omega), hw2, hx2] at hsub
    have e1 : onFin forkAdj m w ⟨2, by omega⟩ = 1 := by
      dsimp only [w, onFin, forkAdj]; split_ifs <;> omega
    have e2 : onFin forkAdj m ⟨3, by omega⟩ ⟨2, by omega⟩ = 1 := by
      dsimp only [onFin, forkAdj]; split_ifs <;> omega
    rw [e1, e2] at hsub
    omega
  have : N 4 v + N 2 v = ∑ i, N 3 i * onFin forkAdj m i v := h.step 2 v (by omega)
  rw [leaf _ _ hv, hv2] at this
  omega

/-- On a long end of `E₆` the closed walk is supported on `0` and `6`,
once each. -/
theorem eSixEnd_support {N : ℕ → Fin 6 → ℕ} (h : IsWalk (onFin (twigAdj 2 5) 6) 0 10 N) :
    ∀ n ≤ 10, (N n 0 ≠ 0 ↔ n = 0 ∨ n = 6) ∧ N n 0 ≤ 1 := by
  intro n hn
  rw [h.eq_table
    ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0]]
    (by decide) (by decide) (by decide) hn]
  revert n
  decide

/-- Vertex `5` of `E6` returns at step `4`. -/
theorem eSixShort_ne_zero {N : ℕ → Fin 6 → ℕ} (h : IsWalk (onFin (twigAdj 2 5) 6) 5 10 N) :
    N 4 5 ≠ 0 := by
  rw [h.eq_table
    ![![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 2, 0, 0, 0], ![0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1]]
    (by decide) (by decide) (by decide) (by omega)]
  decide

/-- Vertex `0` of `E7` returns at step `6`. -/
theorem eSevenMiddle_ne_zero {N : ℕ → Fin 7 → ℕ} (h : IsWalk (onFin (twigAdj 2 6) 7) 0 16 N) :
    N 6 0 ≠ 0 := by
  rw [h.eq_table
    ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1, 0], ![1, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0, 1], ![0, 0, 2, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 1], ![1, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]]
    (by decide) (by decide) (by decide) (by omega)]
  decide

/-- Vertex `5` of `E7` returns at step `8`. -/
theorem eSevenLong_ne_zero {N : ℕ → Fin 7 → ℕ} (h : IsWalk (onFin (twigAdj 2 6) 7) 5 16 N) :
    N 8 5 ≠ 0 := by
  rw [h.eq_table
    ![![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1, 1], ![0, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0]]
    (by decide) (by decide) (by decide) (by omega)]
  decide

/-- Vertex `6` of `E7` returns at step `4`. -/
theorem eSevenShort_ne_zero {N : ℕ → Fin 7 → ℕ} (h : IsWalk (onFin (twigAdj 2 6) 7) 6 16 N) :
    N 4 6 ≠ 0 := by
  rw [h.eq_table
    ![![0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1, 1], ![0, 0, 2, 0, 1, 0, 0], ![0, 1, 0, 2, 0, 0, 1], ![1, 0, 2, 0, 1, 0, 0], ![0, 2, 0, 1, 0, 1, 1], ![1, 0, 2, 0, 1, 0, 0], ![0, 1, 0, 2, 0, 0, 1], ![0, 0, 2, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 1, 1], ![1, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1]]
    (by decide) (by decide) (by decide) (by omega)]
  decide

/-- Vertex `0` of `E8` returns at step `6`. -/
theorem eEightMiddle_ne_zero {N : ℕ → Fin 8 → ℕ} (h : IsWalk (onFin (twigAdj 2 7) 8) 0 28 N) :
    N 6 0 ≠ 0 := by
  rw [h.eq_table
    ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1], ![0, 0, 2, 0, 1, 0, 0, 0], ![0, 1, 0, 2, 0, 0, 0, 1], ![1, 0, 2, 0, 1, 0, 0, 0], ![0, 2, 0, 1, 0, 1, 0, 1], ![1, 0, 2, 0, 1, 0, 1, 0], ![0, 1, 0, 2, 0, 1, 0, 1], ![0, 0, 2, 0, 2, 0, 0, 0], ![0, 1, 0, 2, 0, 1, 0, 1], ![1, 0, 2, 0, 1, 0, 1, 0], ![0, 2, 0, 1, 0, 1, 0, 1], ![1, 0, 2, 0, 1, 0, 0, 0], ![0, 1, 0, 2, 0, 0, 0, 1], ![0, 0, 2, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0]]
    (by decide) (by decide) (by decide) (by omega)]
  decide

/-- On the long end of `E₈` the closed walk is supported on `0`, `10`, `18` and `28`,
once each. -/
theorem eEightLong_support {N : ℕ → Fin 8 → ℕ} (h : IsWalk (onFin (twigAdj 2 7) 8) 6 28 N) :
    ∀ n ≤ 28, (N n 6 ≠ 0 ↔ n = 0 ∨ n = 10 ∨ n = 18 ∨ n = 28) ∧ N n 6 ≤ 1 := by
  intro n hn
  rw [h.eq_table
    ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 1], ![1, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 1], ![0, 0, 2, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 1], ![1, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0, 0], ![0, 0, 1, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0]]
    (by decide) (by decide) (by decide) hn]
  revert n
  decide

/-- Vertex `7` of `E8` returns at step `4`. -/
theorem eEightShort_ne_zero {N : ℕ → Fin 8 → ℕ} (h : IsWalk (onFin (twigAdj 2 7) 8) 7 28 N) :
    N 4 7 ≠ 0 := by
  rw [h.eq_table
    ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 1, 0, 1], ![0, 0, 2, 0, 1, 0, 1, 0], ![0, 1, 0, 2, 0, 1, 0, 1], ![1, 0, 2, 0, 2, 0, 0, 0], ![0, 2, 0, 2, 0, 1, 0, 1], ![1, 0, 3, 0, 1, 0, 1, 0], ![0, 2, 0, 2, 0, 1, 0, 2], ![1, 0, 3, 0, 2, 0, 0, 0], ![0, 2, 0, 3, 0, 1, 0, 1], ![1, 0, 3, 0, 2, 0, 1, 0], ![0, 2, 0, 2, 0, 2, 0, 2], ![1, 0, 3, 0, 2, 0, 1, 0], ![0, 2, 0, 3, 0, 1, 0, 1], ![1, 0, 3, 0, 2, 0, 0, 0], ![0, 2, 0, 2, 0, 1, 0, 2], ![1, 0, 3, 0, 1, 0, 1, 0], ![0, 2, 0, 2, 0, 1, 0, 1], ![1, 0, 2, 0, 2, 0, 0, 0], ![0, 1, 0, 2, 0, 1, 0, 1], ![0, 0, 2, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 1, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]
    (by decide) (by decide) (by decide) (by omega)]
  decide

end SmallNormGraph
