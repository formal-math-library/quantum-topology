/-
A computable bound on the indecomposable natural solutions of homogeneous linear systems.
-/
import Mathlib.Computability.Partrec
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Interval
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indecomposable solutions of a system of linear equations

Every natural solution of `r` homogeneous linear equations with integer coefficients of absolute
value at most `c` is a sum of solutions whose entries have sum at most
`NormalSurface.solutionBound c r`.  One more equation is handled by reordering: if integers of
absolute value at most `K`, more than `2 * K` of them, add up to zero, then a nonempty proper
part of them does, since they can be added in an order that keeps the partial sums in a half-open
interval of length `2 * K`.

## Main results

* `NormalSurface.exists_sum_eq_zero_of_two_mul_lt_card`: the lemma on partial sums.
* `NormalSurface.sum_le_solutionBound`: the bound on indecomposable solutions.
* `NormalSurface.computable_solutionBound`: the bound is computable.
-/

namespace NormalSurface

/-- If more than `2 * K` integers of absolute value at most `K` add up to zero, then a nonempty
proper part of them adds up to zero. -/
theorem exists_sum_eq_zero_of_two_mul_lt_card {α : Type*} [DecidableEq α] (f : α → ℤ) (K : ℕ)
    (M : Multiset α) (hK : ∀ p ∈ M, |f p| ≤ K) (hsum : (M.map f).sum = 0)
    (h1 : 1 < M.card) (hlt : 2 * K < M.card) :
    ∃ U ≤ M, U ≠ 0 ∧ U ≠ M ∧ (U.map f).sum = 0 := by
  by_contra hno
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · obtain ⟨p, hp⟩ : ∃ p, p ∈ M := Multiset.card_pos_iff_exists_mem.1 (by omega)
    have hfp : f p = 0 := by simpa [hK0] using hK p hp
    refine hno ⟨{p}, Multiset.singleton_le.2 hp, Multiset.singleton_ne_zero p, fun h => ?_,
      by simpa using hfp⟩
    rw [← h, Multiset.card_singleton] at h1
    omega
  have step : ∀ k < M.card, ∃ T ≤ M, T.card = k ∧ (T.map f).sum ∈ Finset.Ioc (-(K : ℤ)) K ∧
      ∃ V : Finset ℤ, V ⊆ Finset.Ioc (-(K : ℤ)) K ∧ V.card = k + 1 ∧
        ∀ v ∈ V, ∃ U ≤ T, (U.map f).sum = (T.map f).sum - v := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (0 : ℤ) ∈ Finset.Ioc (-(K : ℤ)) K := Finset.mem_Ioc.2 ⟨by omega, by omega⟩
      refine ⟨0, zero_le, rfl, by simpa using h0, {0}, by simpa using h0, rfl, fun v hv => ?_⟩
      rw [Finset.mem_singleton] at hv
      exact ⟨0, le_rfl, by simp [hv]⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hT, hTc, hTs, V, hV, hVc, hVw⟩ := ih (by omega)
      rw [Finset.mem_Ioc] at hTs
      have hrest : ((M - T).map f).sum = -(T.map f).sum := by
        have h := congrArg (fun N => (N.map f).sum) (tsub_add_cancel_of_le hT)
        simp only [Multiset.map_add, Multiset.sum_add, hsum] at h
        linarith
      have hne : M - T ≠ 0 := by
        intro h
        have := congrArg Multiset.card h
        rw [Multiset.card_sub hT, Multiset.card_zero] at this
        omega
      obtain ⟨p, hp, hps⟩ : ∃ p ∈ M - T, (T.map f).sum + f p ∈ Finset.Ioc (-(K : ℤ)) K := by
        by_cases hpos : 0 < (T.map f).sum
        · obtain ⟨p, hp, hp'⟩ : ∃ p ∈ M - T, f p < 0 := by
            by_contra h
            push Not at h
            have : 0 ≤ ((M - T).map f).sum := Multiset.sum_nonneg fun z hz => by
              obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hz
              exact h p hp
            linarith
          have := abs_le.1 (hK p (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp))
          exact ⟨p, hp, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
        · obtain ⟨p, hp, hp'⟩ : ∃ p ∈ M - T, 0 ≤ f p := by
            by_contra h
            push Not at h
            obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
            obtain ⟨N, hN⟩ := Multiset.exists_cons_of_mem hp
            have hle : (N.map f).sum ≤ 0 := by
              have hneg : 0 ≤ ((N.map f).map fun z => -z).sum :=
                Multiset.sum_nonneg fun z hz => by
                  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
                  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hw
                  have := h q (hN ▸ Multiset.mem_cons_of_mem hq)
                  omega
              rw [Multiset.sum_map_neg'] at hneg
              linarith
            have hfp := h p hp
            rw [hN, Multiset.map_cons, Multiset.sum_cons] at hrest
            linarith
          have := abs_le.1 (hK p (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp))
          exact ⟨p, hp, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
      have hpT : p ::ₘ T ≤ M := by
        rw [← tsub_add_cancel_of_le hT, ← Multiset.singleton_add]
        exact add_le_add (Multiset.singleton_le.2 hp) le_rfl
      have hnew : ((p ::ₘ T).map f).sum = (T.map f).sum + f p := by
        rw [Multiset.map_cons, Multiset.sum_cons, add_comm]
      have hnot : (T.map f).sum + f p ∉ V := by
        intro hmem
        obtain ⟨U, hU, hUs⟩ := hVw _ hmem
        refine hno ⟨p ::ₘ U, (Multiset.cons_le_cons p hU).trans hpT, Multiset.cons_ne_zero,
          fun h => ?_, ?_⟩
        · have h1 := congrArg Multiset.card h
          have h2 := Multiset.card_le_card hU
          rw [Multiset.card_cons] at h1
          omega
        · rw [Multiset.map_cons, Multiset.sum_cons, hUs]
          ring
      refine ⟨p ::ₘ T, hpT, by rw [Multiset.card_cons, hTc], hnew ▸ hps,
        insert ((T.map f).sum + f p) V, Finset.insert_subset hps hV,
        by rw [Finset.card_insert_of_notMem hnot, hVc], fun v hv => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨0, zero_le, by rw [hnew]; simp⟩
      · obtain ⟨U, hU, hUs⟩ := hVw v hv
        refine ⟨p ::ₘ U, Multiset.cons_le_cons p hU, ?_⟩
        rw [Multiset.map_cons, Multiset.sum_cons, hUs, hnew]
        ring
  obtain ⟨T, -, -, -, V, hV, hVc, -⟩ := step (M.card - 1) (by omega)
  have := Finset.card_le_card hV
  rw [Int.card_Ioc] at this
  omega

/-- The bound on the sum of the entries of an indecomposable natural solution of `r` equations
with coefficients of absolute value at most `c`. -/
def solutionBound (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => max (solutionBound c r) (2 * c * solutionBound c r * solutionBound c r)

/-- The bound is primitive recursive. -/
theorem primrec_solutionBound (c : ℕ) : Primrec (solutionBound c) := by
  refine (Primrec.nat_rec₁ (f := fun _ b => max b (2 * c * b * b)) 1
    ((Primrec.nat_max.comp Primrec.snd (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const (2 * c)) Primrec.snd) Primrec.snd)).to₂)).of_eq
    fun r => ?_
  induction r with
  | zero => rfl
  | succ r ih => simp only [solutionBound, ← ih]

/-- The bound is computable. -/
theorem computable_solutionBound (c : ℕ) : Computable (solutionBound c) :=
  (primrec_solutionBound c).to_comp

variable {ι : Type*} [Fintype ι]

/-- The natural vector `x` solves the equations `E`. -/
def SolvesAll (E : List (ι → ℤ)) (x : ι → ℕ) : Prop :=
  ∀ a ∈ E, ∑ i, a i * (x i : ℤ) = 0

/-- A natural solution that is not the sum of two nonzero solutions. -/
def IsIndecomposableSolution (E : List (ι → ℤ)) (x : ι → ℕ) : Prop :=
  x ≠ 0 ∧ SolvesAll E x ∧ ∀ y, SolvesAll E y → y ≤ x → y = 0 ∨ y = x

theorem SolvesAll.sub {E : List (ι → ℤ)} {x y : ι → ℕ} (hx : SolvesAll E x)
    (hy : SolvesAll E y) (hle : y ≤ x) : SolvesAll E (x - y) := fun a ha => by
  have h : ∀ i, a i * ((x - y) i : ℤ) = a i * (x i : ℤ) - a i * (y i : ℤ) := fun i => by
    rw [Pi.sub_apply, Nat.cast_sub (hle i), mul_sub]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, hx a ha, hy a ha, sub_zero]

/-- Every natural solution is a sum of indecomposable solutions. -/
theorem exists_eq_sum_indecomposable (E : List (ι → ℤ)) (x : ι → ℕ) (hx : SolvesAll E x) :
    ∃ L : Multiset (ι → ℕ), L.sum = x ∧ ∀ y ∈ L, IsIndecomposableSolution E y := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases h0 : x = 0
    · exact ⟨0, by simp [h0], by simp⟩
    by_cases hi : IsIndecomposableSolution E x
    · exact ⟨{x}, by simp, by simpa using hi⟩
    obtain ⟨y, hy, hle, hy0, hyx⟩ : ∃ y, SolvesAll E y ∧ y ≤ x ∧ y ≠ 0 ∧ y ≠ x := by
      by_contra h
      push Not at h
      exact hi ⟨h0, hx, fun y hy hle => or_iff_not_imp_left.2 (h y hy hle)⟩
    obtain ⟨L, hL, hL'⟩ := ih y (lt_of_le_of_ne hle hyx) hy
    have hlt : x - y < x := by
      refine lt_of_le_of_ne (fun i => Nat.sub_le _ _) fun heq => hy0 (funext fun i => ?_)
      have h1 : x i - y i = x i := congrFun heq i
      have h2 : y i ≤ x i := hle i
      show y i = 0
      omega
    obtain ⟨L₂, hL₂, hL₂'⟩ := ih (x - y) hlt (hx.sub hy hle)
    refine ⟨L₂ + L, ?_, fun z hz => ?_⟩
    · rw [Multiset.sum_add, hL₂, hL]
      exact funext fun i => Nat.sub_add_cancel (hle i)
    · rcases Multiset.mem_add.1 hz with hz | hz
      exacts [hL₂' z hz, hL' z hz]

/-- An indecomposable natural solution has entries of sum at most `solutionBound c` at the number
of the equations. -/
theorem sum_le_solutionBound (c : ℕ) :
    ∀ (E : List (ι → ℤ)) (x : ι → ℕ), (∀ a ∈ E, ∀ i, |a i| ≤ c) →
      IsIndecomposableSolution E x → ∑ i, x i ≤ solutionBound c E.length := by
  classical
  intro E
  induction E with
  | nil =>
    intro x _ hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx.1
    have hle : Pi.single i 1 ≤ x := fun j => by
      by_cases h : j = i
      · subst h
        simpa [Nat.one_le_iff_ne_zero] using hi
      · simp [h]
    rcases hx.2.2 _ (by simp [SolvesAll]) hle with h | h
    · simpa using congrFun h i
    · simp [← h, solutionBound, Finset.sum_pi_single']
  | cons a E ih =>
    intro x hE hx
    obtain ⟨L, hL, hL'⟩ := exists_eq_sum_indecomposable E x
      fun b hb => hx.2.1 b (List.mem_cons_of_mem _ hb)
    set B := solutionBound c E.length
    let f : (ι → ℕ) → ℤ := fun y => ∑ i, a i * (y i : ℤ)
    have hfsum : ∀ U : Multiset (ι → ℕ), (U.map f).sum = f U.sum := fun U => by
      induction U using Multiset.induction with
      | empty => simp [f]
      | cons y U ihU =>
        rw [Multiset.map_cons, Multiset.sum_cons, ihU, Multiset.sum_cons]
        simp [f, mul_add, Finset.sum_add_distrib]
    have hB : ∀ y ∈ L, ∑ i, y i ≤ B := fun y hy =>
      ih y (fun b hb => hE b (List.mem_cons_of_mem _ hb)) (hL' y hy)
    have hK : ∀ y ∈ L, |f y| ≤ ((c * B : ℕ) : ℤ) := fun y hy => by
      calc |f y| ≤ ∑ i, |a i * (y i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (c : ℤ) * (y i : ℤ) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_right (hE a (by simp) i) (by positivity)
        _ ≤ ((c * B : ℕ) : ℤ) := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB y hy) (by positivity)
    have hcard : L.card ≤ max 1 (2 * (c * B)) := by
      by_contra h
      push Not at h
      obtain ⟨U, hU, hU0, hUL, hUs⟩ := exists_sum_eq_zero_of_two_mul_lt_card f (c * B) L hK
        (by rw [hfsum, hL]; exact hx.2.1 a (by simp)) (lt_of_le_of_lt (le_max_left _ _) h)
        (lt_of_le_of_lt (le_max_right _ _) h)
      have hUx : U.sum ≤ x := by
        rw [← hL, ← add_tsub_cancel_of_le hU, Multiset.sum_add]
        exact le_self_add
      have hsolves : SolvesAll (a :: E) U.sum := by
        intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact (hfsum U).symm.trans hUs
        · have : ∀ V : Multiset (ι → ℕ), (∀ y ∈ V, SolvesAll E y) →
              ∑ i, b i * (V.sum i : ℤ) = 0 := fun V => by
            induction V using Multiset.induction with
            | empty => simp
            | cons y V ihV =>
              intro hV
              simp [mul_add, Finset.sum_add_distrib, hV y (by simp) b hb,
                ihV fun z hz => hV z (Multiset.mem_cons_of_mem hz)]
          exact this U fun y hy => (hL' y (Multiset.mem_of_le hU hy)).2.1
      have hne0 : ∀ V ≤ L, V ≠ 0 → V.sum ≠ 0 := fun V hV hV0 hs => by
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hV0
        exact (hL' y (Multiset.mem_of_le hV hy)).1
          (le_antisymm (hs ▸ Multiset.single_le_sum (fun z _ => zero_le) y hy) zero_le)
      rcases hx.2.2 _ hsolves hUx with h1 | h1
      · exact hne0 U hU hU0 h1
      · refine hne0 (L - U) tsub_le_self (fun h2 => hUL (le_antisymm hU ?_)) ?_
        · exact tsub_eq_zero_iff_le.1 h2
        · have h3 : (L - U).sum + U.sum = x := by
            rw [← Multiset.sum_add, tsub_add_cancel_of_le hU, hL]
          rw [h1] at h3
          exact add_eq_right.1 h3
    have hsum : ∀ V : Multiset (ι → ℕ), (∀ y ∈ V, ∑ i, y i ≤ B) →
        ∑ i, V.sum i ≤ V.card * B := fun V => by
      induction V using Multiset.induction with
      | empty => simp
      | cons y V ihV =>
        intro hV
        simp only [Multiset.sum_cons, Pi.add_apply, Finset.sum_add_distrib, Multiset.card_cons]
        have := ihV fun z hz => hV z (Multiset.mem_cons_of_mem hz)
        have := hV y (by simp)
        rw [Nat.succ_mul]
        omega
    calc ∑ i, x i = ∑ i, L.sum i := by rw [hL]
      _ ≤ L.card * B := hsum L hB
      _ ≤ max 1 (2 * (c * B)) * B := Nat.mul_le_mul_right _ hcard
      _ ≤ solutionBound c (E.length + 1) := by
        rcases le_total 1 (2 * (c * B)) with h | h
        · rw [max_eq_right h]
          exact le_of_eq_of_le (by ring) (le_max_right B (2 * c * B * B))
        · rw [max_eq_left h, one_mul]
          exact le_max_left B _

/-- Each entry of an indecomposable solution is at most the bound. -/
theorem IsIndecomposableSolution.apply_le {E : List (ι → ℤ)} {x : ι → ℕ} {c : ℕ}
    (hx : IsIndecomposableSolution E x) (hE : ∀ a ∈ E, ∀ i, |a i| ≤ c) (i : ι) :
    x i ≤ solutionBound c E.length :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)).trans
    (sum_le_solutionBound c E x hE hx)

end NormalSurface
