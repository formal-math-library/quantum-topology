/-
Exponentials of Chern characters have Mumford's recursion in the degree.
-/
import Canon.Lemmas.Combinatorics.OddTaylor
import Canon.Lemmas.TopologicalRecursion.Local.InsertionNumbers
import Canon.Lemmas.TopologicalRecursion.Local.LabelSums
import Canon.Lemmas.TopologicalRecursion.Local.MumfordNumbers
import Mathlib.Algebra.Algebra.Rat

/-!
# Numbers of an exponential of Chern characters

Let `Ψ g c m` obey Mumford's formula at one element of every nonzero multiset `c` of insertions.
For weights `w` let `Φ g M m` be the part of degree `M` of `Ψ` along `w`, the number of
`exp (∑ w p / (2 p + 1) u^(2 p + 1) ch (2 p + 1))`.  Then `Φ` obeys Mumford's recursion in the
degree with coefficients `a (2 p + 1) = w p b p / (2 p + 1)`; with the Virasoro constraints in
degree zero these are Mumford numbers.

## Main definitions

* `TopologicalRecursion.Local.flowCoeff`: the coefficients `a`.

## Main results

* `TopologicalRecursion.Local.isMumfordNumbers_taylorPart`.
-/

noncomputable section

namespace TopologicalRecursion.Local

open Finset SplitProduct

variable (w b : ℕ → ℂ)

/-- The coefficients of the flow of the weights `w` with Bernoulli factors `b`. -/
def flowCoeff (l : ℕ) : ℂ :=
  if Odd l then w (l / 2) * b (l / 2) / l else 0

variable {w b} {Ψ : ℕ → Multiset ℕ → Multiset ℕ → ℂ}

theorem flowCoeff_even (l : ℕ) (hl : Even l) : flowCoeff w b l = 0 := by
  rw [flowCoeff, if_neg (Nat.not_odd_iff_even.2 hl)]

/-- The insertion of one character, along the weights. -/
theorem taylorPart_insertNumber (g M p : ℕ) {n : ℕ} (K : Fin n → ℕ) :
    taylorPart w M (fun c => insertNumber b Ψ g p c (labels K univ)) =
      b p * chInsert (fun g' M' m' => taylorPart w M' fun c => Ψ g' c m') g M (2 * p + 1) K := by
  simp only [insertNumber, sub_eq_add_neg, taylorPart_const_mul, taylorPart_add]
  rw [show (fun c : Multiset ℕ => -((labels K univ).map fun k =>
      Ψ g c ((k + (2 * p + 1)) ::ₘ (labels K univ).erase k)).sum) = fun c => (-1) *
      ((labels K univ).map fun k => Ψ g c ((k + (2 * p + 1)) ::ₘ (labels K univ).erase k)).sum
      from funext fun c => by ring, taylorPart_const_mul, taylorPart_multiset_sum,
    sum_map_labels K fun k m => taylorPart w M fun c => Ψ g c ((k + (2 * p + 1)) ::ₘ m),
    taylorPart_sum, chInsert, show 1 + (2 * p + 1) = 2 * p + 2 by omega]
  congr 1
  rw [show ∀ x : ℂ, (-1) * x = -x from fun x => by ring, ← sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [taylorPart_const_mul, taylorPart_add, taylorPart_sum, show 2 * p + 1 - 1 - a = 2 * p - a by omega,
    pairInsert]
  congr 2
  · rcases eq_or_ne g 0 with rfl | hg
    · simp [taylorPart_zero_fun]
    · simp [hg, Nat.pos_of_ne_zero hg]
  · refine Finset.sum_congr rfl fun g' _ => ?_
    have e : ∀ c : Multiset ℕ, (c.antidiagonal.map fun u => ((labels K univ).antidiagonal.map
        fun q => Ψ g' u.1 (a ::ₘ q.1) * Ψ (g - g') u.2 ((2 * p - a) ::ₘ q.2)).sum).sum =
        ∑ J : Finset (Fin n), splitMul (fun c' => Ψ g' c' (a ::ₘ labels K J))
          (fun c' => Ψ (g - g') c' ((2 * p - a) ::ₘ labels K Jᶜ)) c := by
      intro c
      rw [Multiset.map_congr rfl fun u _ => sum_map_antidiagonal_labels K univ fun q =>
        Ψ g' u.1 (a ::ₘ q.1) * Ψ (g - g') u.2 ((2 * p - a) ::ₘ q.2), multiset_sum_map_finsetSum,
        Finset.powerset_univ]
      simp only [splitMul, Finset.compl_eq_univ_sdiff]
    simp only [e, taylorPart_sum, taylorPart_splitMul]
    exact Finset.sum_comm

/-- Mumford's recursion in the degree along the weights. -/
theorem natCast_succ_mul_taylorPart
    (h : ∀ g p c m, Ψ g (p ::ₘ c) m = insertNumber b Ψ g p c m)
    (g M : ℕ) {n : ℕ} (K : Fin n → ℕ) :
    ((M : ℂ) + 1) * taylorPart w (M + 1) (fun c => Ψ g c (labels K univ)) =
      ∑ L ∈ range (M + 1), ((L : ℂ) + 1) * flowCoeff w b (L + 1) *
        chInsert (fun g' M' m' => taylorPart w M' fun c => Ψ g' c m') g (M - L) (L + 1) K := by
  rw [← Nat.cast_add_one, natCast_mul_taylorPart]
  simp only [h, taylorPart_insertNumber, Nat.add_sub_cancel]
  refine Finset.sum_bij_ne_zero (fun p _ _ => 2 * p) ?_ ?_ ?_ ?_
  · intro p hp _
    simp only [Finset.mem_range] at hp ⊢
    omega
  · intro p _ _ q _ _ hpq
    omega
  · intro L hL hne
    have ho : Odd (L + 1) := by
      by_contra hev
      simp [flowCoeff, hev] at hne
    obtain ⟨q, hq⟩ := ho
    obtain rfl : L = 2 * q := by omega
    refine ⟨q, ?_, ?_, rfl⟩
    · simp only [Finset.mem_range] at hL ⊢
      omega
    · intro h0
      refine hne ?_
      have hq2 : (2 * q + 1) / 2 = q := by omega
      rw [flowCoeff, if_pos (by simp), hq2, ← h0]
      push_cast
      have hq1 : (2 * (q : ℂ) + 1) ≠ 0 := mod_cast Nat.succ_ne_zero (2 * q)
      field_simp
  · intro p _ _
    have hq2 : (2 * p + 1) / 2 = p := by omega
    rw [flowCoeff, if_pos (by simp), hq2]
    push_cast
    have hp1 : (2 * (p : ℂ) + 1) ≠ 0 := mod_cast Nat.succ_ne_zero (2 * p)
    field_simp

/-- **The numbers of an exponential of Chern characters are Mumford numbers**: Mumford's formula at
one element of each multiset of insertions, the degree and the constraints without insertions. -/
theorem isMumfordNumbers_taylorPart
    (h : ∀ c : Multiset ℕ, c ≠ 0 → ∃ p ∈ c, ∀ g m, Ψ g c m = insertNumber b Ψ g p (c.erase p) m)
    (hhom : ∀ g c m, Ψ g c m ≠ 0 → oddDegree c + m.sum + 3 = 3 * g + Multiset.card m)
    (hun : ∀ c m, Multiset.card m ≤ 2 → Ψ 0 c m = 0)
    (hvir : ∀ (g : ℕ) {n : ℕ} (K : Fin n → ℕ) (j : ℕ),
      virasoroValue (fun g' => Ψ g' 0) g K j = 0) :
    IsMumfordNumbers (flowCoeff w b) fun g M m => taylorPart w M fun c => Ψ g c m where
  homogeneous g M m hne := by
    by_contra hM
    refine hne (taylorPart_eq_zero w M fun c hc => by_contra fun hz => hM ?_)
    rw [← hc, hhom g c m hz]
  unstable M m hm := taylorPart_eq_zero w M fun c _ => hun c m hm
  virasoro g n K j := by
    simp only [taylorPart_zero]
    exact hvir g K j
  mumford g M n K := natCast_succ_mul_taylorPart (insertNumber_cons_eq h) g M K

end TopologicalRecursion.Local
