import Canon.Lemmas.TorusLinkHomology.ShuffleRules
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The recursion behind the degree-zero series of the full twist

The family `f_v` of Elias and Hogancamp obeys, after setting `a = 0`, the rules
`g [] = 1`, `g (v ++ [true]) = t ^ |v| * g v` and `g (v ++ [false]) = q * g (false :: v) + g (true :: v)`.
This file proves that every family of power series obeying these rules takes, at the all-zero
sequence of length `n`, the value `∑_σ t ^ (a σ + b σ) * q ^ (c σ)` (sum over `σ : Fin n → ℕ`),
where `a` counts the pairs of equal values, `b` the pairs `i < j` with `σ j = σ i + 1` and `c` is
the sum of the values.  The statistics are taken here on the list of values of `σ`
(`DegreeZero.listA`, `DegreeZero.listB`).

The route is direct.  For a binary sequence `v` let `σ` run over the lists of naturals of the same
length that vanish exactly at the ones of `v`; the sum of `t ^ (a σ + b σ) * q ^ (∑ (σ i - 1))`
(`DegreeZero.zeroFamily`) obeys the three rules: moving the last entry `s + 1` of `σ` to the
front as `s` does not change `a σ + b σ`.  The rules have at most one solution
(`EliasHogancamp.eq_of_rules`).
-/

namespace EliasHogancamp

namespace DegreeZero

open PowerSeries

/-- The statistic `a` on lists: the number of pairs of positions with equal entries. -/
def listA : List ℕ → ℕ
  | [] => 0
  | s :: l => l.count s + listA l

/-- The statistic `b` on lists: the number of pairs of positions `i < j` with `l[j] = l[i] + 1`. -/
def listB : List ℕ → ℕ
  | [] => 0
  | s :: l => l.count (s + 1) + listB l

/-- The number of entries of the list of values of `τ` equal to `s` is the size of the fibre. -/
theorem count_ofFn_eq_card {n : ℕ} (τ : Fin n → ℕ) (s : ℕ) :
    (List.ofFn τ).count s = (Finset.univ.filter fun i => τ i = s).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    simp [add_comm]

/-- Appending `x` adds to `listA` the number of earlier entries equal to `x`. -/
theorem listA_append_singleton (l : List ℕ) (x : ℕ) :
    listA (l ++ [x]) = listA l + l.count x := by
  induction l with
  | nil => simp [listA]
  | cons y l ih =>
    simp only [List.cons_append, listA, ih, List.count_append, List.count_cons, List.count_nil]
    by_cases h : x = y
    · subst h; simp; ring
    · have h' : ¬ y = x := fun h'' => h h''.symm
      simp [h, h']; ring

/-- Appending `x + 1` adds to `listB` the number of earlier entries equal to `x`. -/
theorem listB_append_singleton_succ (l : List ℕ) (x : ℕ) :
    listB (l ++ [x + 1]) = listB l + l.count x := by
  induction l with
  | nil => simp [listB]
  | cons y l ih =>
    simp only [List.cons_append, listB, ih, List.count_append, List.count_cons, List.count_nil]
    by_cases h : x = y
    · subst h; simp; ring
    · have h' : ¬ y = x := fun h'' => h h''.symm
      simp [h, h']; ring

/-- Appending `0` does not change `listB`. -/
theorem listB_append_singleton_zero (l : List ℕ) :
    listB (l ++ [0]) = listB l := by
  induction l with
  | nil => simp [listB]
  | cons y l ih =>
    simp only [List.cons_append, listB, ih, List.count_append, List.count_cons, List.count_nil]
    simp

/-- Raising every entry by one does not change `listA`. -/
theorem listA_map_succ (l : List ℕ) : listA (l.map (· + 1)) = listA l := by
  induction l with
  | nil => simp [listA]
  | cons y l ih =>
    simp only [List.map_cons, listA, ih]
    congr 1
    exact List.count_map_of_injective l (· + 1) (fun a b h => by simpa using h) y

/-- Raising every entry by one does not change `listB`. -/
theorem listB_map_succ (l : List ℕ) : listB (l.map (· + 1)) = listB l := by
  induction l with
  | nil => simp [listB]
  | cons y l ih =>
    simp only [List.map_cons, listB, ih]
    congr 1
    exact List.count_map_of_injective l (· + 1) (fun a b h => by simpa using h) (y + 1)

/-- Moving a last entry `s + 1` to the front as `s` keeps `listA + listB`. -/
theorem listStat_rotate (σ : List ℕ) (s : ℕ) :
    listA (σ ++ [s + 1]) + listB (σ ++ [s + 1]) = listA (s :: σ) + listB (s :: σ) := by
  rw [listA_append_singleton, listB_append_singleton_succ, listA, listB]
  ring

/-- A sum over the tuples of length `n + 1` with entry sum `d` splits by the first entry. -/
theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (n d : ℕ)
    (F : (Fin (n + 1) → ℕ) → M) :
    ∑ τ ∈ Finset.Nat.antidiagonalTuple (n + 1) d, F τ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        ∑ τ ∈ Finset.Nat.antidiagonalTuple n p.2, F (Fin.cons p.1 τ) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun τ _ => ⟨(τ 0, d - τ 0), Fin.tail τ⟩)
    (fun x _ => Fin.cons x.1.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hτ
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.Nat.mem_antidiagonalTuple]
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]
    omega
  · intro x hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.Nat.mem_antidiagonalTuple] at hx
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · intro τ _
    simp
  · intro x hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.Nat.mem_antidiagonalTuple] at hx
    obtain ⟨⟨s, e⟩, τ⟩ := x
    simp only at hx
    simp only [Fin.cons_zero, Fin.tail_cons]
    congr 2
    omega
  · intro τ _
    simp

section Series

variable {A : Type*} [CommSemiring A]

/-- The series `∑ s, X ^ s * h s` for a sequence `h` of power series. -/
noncomputable def qsum (h : ℕ → A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun d => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.2 (h p.1)

/-- The coefficients of `qsum h`. -/
theorem coeff_qsum (h : ℕ → A⟦X⟧) (d : ℕ) :
    coeff d (qsum h) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.2 (h p.1) := by
  simp [qsum]

/-- Below degree `N` the series `qsum h` agrees with the finite sum `∑ s < N, X ^ s * h s`. -/
theorem coeff_qsum_eq_truncated (h : ℕ → A⟦X⟧) {d N : ℕ} (hd : d < N) :
    coeff d (qsum h) = coeff d (∑ s ∈ Finset.range N, (X : A⟦X⟧) ^ s * h s) := by
  rw [coeff_qsum, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (d + 1) ⊆ Finset.range N := by
    intro s hs
    simp only [Finset.mem_range] at hs ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_range] at hs
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
  · intro s _ hs
    simp only [Finset.mem_range] at hs
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

/-- Splitting off the first term: `∑ s, X ^ s * h s = h 0 + X * ∑ s, X ^ s * h (s + 1)`. -/
theorem qsum_succ (h : ℕ → A⟦X⟧) : qsum h = h 0 + X * qsum (fun s => h (s + 1)) := by
  ext d
  cases d with
  | zero => simp [coeff_qsum]
  | succ d =>
    rw [coeff_qsum, Finset.Nat.sum_antidiagonal_succ, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_qsum]

/-- Two nested sums `qsum` may be exchanged. -/
theorem qsum_comm (H : ℕ → ℕ → A⟦X⟧) :
    qsum (fun s => qsum (fun s' => H s s')) = qsum (fun s' => qsum (fun s => H s s')) := by
  ext d
  have key : ∀ K : ℕ → ℕ → A⟦X⟧, coeff d (qsum (fun s => qsum (fun s' => K s s'))) =
      ∑ s ∈ Finset.range (d + 1), ∑ s' ∈ Finset.range (d + 1),
        coeff d ((X : A⟦X⟧) ^ s * ((X : A⟦X⟧) ^ s' * K s s')) := by
    intro K
    rw [coeff_qsum_eq_truncated _ (Nat.lt_succ_self d), map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_range] at hs
    rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega),
      coeff_qsum_eq_truncated _ (show d - s < d + 1 by omega), map_sum]
    refine Finset.sum_congr rfl fun s' hs' => ?_
    rw [PowerSeries.coeff_X_pow_mul' (p := X ^ s' * K s s'), if_pos (by omega)]
  rw [key, key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm]

/-- A constant factor may be taken out of `qsum`. -/
theorem qsum_C_mul (c : A) (h : ℕ → A⟦X⟧) : qsum (fun s => C c * h s) = C c * qsum h := by
  ext d
  simp only [coeff_qsum, PowerSeries.coeff_C_mul, Finset.mul_sum]

/-- The weighted sum, over all lists `σ` of naturals that are compatible with the binary sequence
`v` (an entry zero where `v` has a one, a positive entry where `v` has a zero), of
`φ σ * X ^ (∑ (σ i - 1))`, the sum in the exponent running over the zeros of `v`. -/
noncomputable def compatSum : List Bool → (List ℕ → A) → A⟦X⟧
  | [], φ => C (φ [])
  | true :: v, φ => compatSum v fun σ => φ (0 :: σ)
  | false :: v, φ => qsum fun s => compatSum v fun σ => φ ((s + 1) :: σ)

/-- A list of naturals is compatible with a binary sequence when it has the same length and
vanishes exactly where the sequence has a one. -/
def Compat (v : List Bool) (σ : List ℕ) : Prop :=
  List.Forall₂ (fun b s => b = true ↔ s = 0) v σ

/-- `compatSum v` only sees the values of the weight on the lists compatible with `v`. -/
theorem compatSum_congr (v : List Bool) (φ ψ : List ℕ → A)
    (h : ∀ σ, Compat v σ → φ σ = ψ σ) : compatSum v φ = compatSum v ψ := by
  induction v generalizing φ ψ with
  | nil => simp [compatSum, h [] List.Forall₂.nil]
  | cons b v ih =>
    cases b with
    | true =>
      simp only [compatSum]
      exact ih _ _ fun σ hσ => h _ (List.Forall₂.cons (by simp) hσ)
    | false =>
      simp only [compatSum]
      congr 1
      funext s
      exact ih _ _ fun σ hσ => h _ (List.Forall₂.cons (by simp) hσ)

/-- A constant factor of the weight may be taken out of `compatSum`. -/
theorem compatSum_const_mul (v : List Bool) (c : A) (φ : List ℕ → A) :
    compatSum v (fun σ => c * φ σ) = C c * compatSum v φ := by
  induction v generalizing φ with
  | nil => simp [compatSum]
  | cons b v ih =>
    cases b with
    | true => simp only [compatSum, ih]
    | false => simp only [compatSum, ih, qsum_C_mul]

/-- Appending a one to `v` appends the entry `0` to the compatible lists. -/
theorem compatSum_append_true (v : List Bool) (φ : List ℕ → A) :
    compatSum (v ++ [true]) φ = compatSum v fun σ => φ (σ ++ [0]) := by
  induction v generalizing φ with
  | nil => simp [compatSum]
  | cons b v ih =>
    cases b with
    | true => simp only [List.cons_append, compatSum, ih]
    | false => simp only [List.cons_append, compatSum, ih]

/-- Appending a zero to `v` appends an arbitrary positive entry to the compatible lists. -/
theorem compatSum_append_false (v : List Bool) (φ : List ℕ → A) :
    compatSum (v ++ [false]) φ = qsum fun s => compatSum v fun σ => φ (σ ++ [s + 1]) := by
  induction v generalizing φ with
  | nil => simp [compatSum]
  | cons b v ih =>
    cases b with
    | true => simp only [List.cons_append, compatSum, ih]
    | false =>
      simp only [List.cons_append, compatSum, ih]
      rw [qsum_comm]

/-- A list compatible with `v` has as many zero entries as `v` has ones. -/
theorem Compat.count_zero {v : List Bool} {σ : List ℕ} (h : Compat v σ) :
    σ.count 0 = v.count true := by
  induction h with
  | nil => simp
  | @cons b s v σ hbs _ ih =>
    rw [List.count_cons, List.count_cons, ih]
    congr 1
    by_cases hs : s = 0
    · simp [hs, hbs.mpr hs]
    · have hb : b ≠ true := fun hb => hs (hbs.mp hb)
      simp [hs, hb]

/-- The coefficients of `compatSum` at an all-zero sequence: a sum over all tuples with a given
entry sum, each entry raised by one. -/
theorem coeff_compatSum_replicate_false (n d : ℕ) (φ : List ℕ → A) :
    coeff d (compatSum (List.replicate n false) φ) =
      ∑ τ ∈ Finset.Nat.antidiagonalTuple n d, φ (List.ofFn fun i => τ i + 1) := by
  induction n generalizing d φ with
  | zero =>
    cases d with
    | zero => simp [compatSum]
    | succ d => simp [compatSum]
  | succ n ih =>
    rw [List.replicate_succ, compatSum, coeff_qsum, sum_antidiagonalTuple_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- The family `v ↦ ∑_σ t ^ (a σ + b σ) * X ^ (∑ (σ i - 1))`, the sum over the lists `σ` compatible
with `v`; it solves the recursion of Elias and Hogancamp at `a = 0`. -/
noncomputable def zeroFamily (t : A) (v : List Bool) : A⟦X⟧ :=
  compatSum v fun σ => t ^ (listA σ + listB σ)

/-- `zeroFamily` at the empty sequence. -/
theorem zeroFamily_nil (t : A) : zeroFamily t [] = 1 := by
  simp [zeroFamily, compatSum, listA, listB]

/-- `zeroFamily` obeys the rule for an appended one. -/
theorem zeroFamily_append_true (t : A) (v : List Bool) :
    zeroFamily t (v ++ [true]) = C (t ^ v.count true) * zeroFamily t v := by
  unfold zeroFamily
  rw [compatSum_append_true, ← compatSum_const_mul]
  refine compatSum_congr _ _ _ fun σ hσ => ?_
  rw [listA_append_singleton, listB_append_singleton_zero, hσ.count_zero, ← pow_add]
  congr 1
  ring

/-- `zeroFamily` obeys the rule for an appended zero. -/
theorem zeroFamily_append_false (t : A) (v : List Bool) :
    zeroFamily t (v ++ [false]) = X * zeroFamily t (false :: v) + zeroFamily t (true :: v) := by
  unfold zeroFamily
  rw [compatSum_append_false]
  simp only [listStat_rotate]
  rw [qsum_succ, add_comm]
  rfl

/-- The coefficients of `zeroFamily` at the all-zero sequence of length `n`. -/
theorem coeff_zeroFamily_replicate_false (t : A) (n d : ℕ) :
    coeff d (zeroFamily t (List.replicate n false)) =
      ∑ σ ∈ Finset.Nat.antidiagonalTuple n d,
        t ^ (listA (List.ofFn σ) + listB (List.ofFn σ)) := by
  unfold zeroFamily
  rw [coeff_compatSum_replicate_false]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : (List.ofFn fun i => σ i + 1) = (List.ofFn σ).map (· + 1) := by
    rw [List.map_ofFn]
    rfl
  rw [h, listA_map_succ, listB_map_succ]

end Series

/-- Every family of power series over a commutative ring that obeys the recursion of Elias and
Hogancamp at `a = 0`, with parameter `t`, has at the all-zero sequence of length `n` the
coefficients `∑_σ t ^ (a σ + b σ)`, the sum over the `σ : Fin n → ℕ` with entry sum `d` and the
statistics `a`, `b` taken on the list of values of `σ`. -/
theorem coeff_replicate_false_of_recursion {A : Type*} [CommRing A] (t : A)
    {g : List Bool → A⟦X⟧} (hg0 : g [] = 1)
    (hg1 : ∀ v, g (v ++ [true]) = C (t ^ v.count true) * g v)
    (hg2 : ∀ v, g (v ++ [false]) = X * g (false :: v) + g (true :: v)) (n d : ℕ) :
    coeff d (g (List.replicate n false)) =
      ∑ σ ∈ Finset.Nat.antidiagonalTuple n d,
        t ^ (listA (List.ofFn σ) + listB (List.ofFn σ)) := by
  have h : g = zeroFamily t :=
    eq_of_rules (c := fun v => C (t ^ v.count true)) (mk_one_mul_one_sub_eq_one A) hg0 hg1 hg2
      (zeroFamily_nil t) (zeroFamily_append_true t) (zeroFamily_append_false t)
  rw [h, coeff_zeroFamily_replicate_false]

end DegreeZero

end EliasHogancamp
