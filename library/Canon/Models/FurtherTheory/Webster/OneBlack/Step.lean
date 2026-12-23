/-
One more crossing over the bimodule of crossed red strands, with one black strand.
-/
import Canon.Models.FurtherTheory.Webster.OneBlack.Basis
import Canon.Models.FurtherTheory.Webster.OneBlack.Products

/-!
# One more crossing of red strands, with one black strand

Let `s` be the transposition of two neighbouring red strands and `τ` a permutation with
`ℓ(τ s) = ℓ(τ) + 1`. The coordinates on `B_τ` determine those on `B_(τ s)`: they give all relations
between the products with the two generators of `B_s`. So a basis of `B_τ` gives one of `B_(τ s)`
as soon as the products span.

## Main results

* `FurtherTheory.Webster.HasBasis.exists_eq_smul`: the relations between the products.
* `FurtherTheory.Webster.HasBasis.mul_crossingPerm`: the basis of `B_(τ s)`.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.WStendhalDiagram FoamCat.Webster
open FloerLinks.Webster (braidingMul braidingClass mulRange)
open KLR.StendhalTriple (onePos)
open KLR.TensorProductAlgebra (lamSum lamSum_succ lamSum_mono)
open StendhalAlgebra (upAt downAt)
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {i : I}

/-- One more red strand that may have to be crossed. -/
theorem crossedWeight_succ {p : ℕ} (hp : p < l) (q : ℕ) :
    crossedWeight lam w i (p + 1) q =
      crossedWeight lam w i p q + if q ≤ w ⟨p, hp⟩ then lam ⟨p, hp⟩ i else 0 := by
  have h (r : Fin l) : (if (r : ℕ) < p + 1 ∧ q ≤ w r then lam r i else 0) =
      (if (r : ℕ) < p ∧ q ≤ w r then lam r i else 0) +
        if r = ⟨p, hp⟩ then if q ≤ w ⟨p, hp⟩ then lam ⟨p, hp⟩ i else 0 else 0 := by
    by_cases h1 : r = ⟨p, hp⟩
    · subst h1
      simp
    · have h2 : (r : ℕ) ≠ p := fun h2 => h1 (Fin.ext h2)
      rw [if_neg h1, add_zero]
      exact if_congr (by omega) rfl rfl
  rw [crossedWeight, crossedWeight, Finset.sum_congr rfl fun r _ => h r, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

/-- At most all weights on the left must be crossed. -/
theorem crossedWeight_le_lamSum (p q : ℕ) : crossedWeight lam w i p q ≤ lamSum lam i p :=
  Finset.sum_le_sum fun r _ => by split_ifs <;> omega

/-- Elements with the same coefficients are equal. -/
theorem HasBasis.ext (h : HasBasis Q lam w i) {x y : BraidingBimodule Q lam w ({i} : Multiset I)}
    (hxy : ∀ p q n, coefficient Q lam w i p q n x = coefficient Q lam w i p q n y) : x = y :=
  sub_eq_zero.1 (h.eq_zero _ fun p q n => by rw [map_sub, hxy, sub_self])

/-- Coefficients that vanish below the required units occur in a subspace with the diagrams. -/
theorem exists_mem_coefficient_eq {W : Submodule k (BraidingBimodule Q lam w ({i} : Multiset I))}
    {p₀ : ℕ} (hp₀ : p₀ ≤ l) (hW : ∀ q ≤ l, ∀ n, crossedWeight lam w i p₀ q ≤ n →
      ∃ x ∈ W, IsDiagram p₀ q n x) (g : ℕ → ℕ → k)
    (hg : ∀ q n, g q n ≠ 0 → crossedWeight lam w i p₀ q ≤ n) :
    ∃ x ∈ W, ∀ p q n, coefficient Q lam w i p q n x =
      if p = p₀ ∧ q ≤ l ∧ n < lamSum lam i p₀ then g q n else 0 := by
  have h1 (q n : ℕ) : ∃ x ∈ W, q ≤ l → g q n ≠ 0 → IsDiagram p₀ q n x := by
    by_cases hq : q ≤ l ∧ g q n ≠ 0
    · obtain ⟨x, hx, hx'⟩ := hW q hq.1 n (hg q n hq.2)
      exact ⟨x, hx, fun _ _ => hx'⟩
    · exact ⟨0, W.zero_mem, fun h2 h3 => absurd ⟨h2, h3⟩ hq⟩
  choose X hXW hX using h1
  refine ⟨∑ q ∈ Finset.range (l + 1), ∑ n ∈ Finset.range (lamSum lam i p₀), g q n • X q n,
    W.sum_mem fun q _ => W.sum_mem fun n _ => W.smul_mem _ (hXW q n), fun p q n => ?_⟩
  have h2 : ∀ q' ∈ Finset.range (l + 1), ∀ n' ∈ Finset.range (lamSum lam i p₀),
      coefficient Q lam w i p q n (g q' n' • X q' n') =
        if n' = n then if q' = q then if p = p₀ then g q n else 0 else 0 else 0 := by
    intro q' hq' n' hn'
    rw [map_smul]
    by_cases h3 : g q' n' = 0
    · rw [h3, zero_smul]
      split_ifs with e1 e2 <;> first | rfl | rw [← e1, ← e2, h3]
    · rw [(hX q' n' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq')) h3).coefficient_eq hp₀
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hq')), smul_eq_mul, mul_ite, mul_one, mul_zero]
      have h4 := Finset.mem_range.1 hn'
      grind
  rw [map_sum, Finset.sum_congr rfl fun q' hq' => (map_sum _ _ _).trans
    ((Finset.sum_congr rfl (h2 q' hq')).trans (Finset.sum_ite_eq' _ _ _))]
  by_cases h3 : p = p₀ ∧ q ≤ l ∧ n < lamSum lam i p₀
  · rw [if_pos h3]
    simp [h3.1, h3.2.1, h3.2.2]
  · rw [if_neg h3]
    refine Finset.sum_eq_zero fun q' hq' => ?_
    have h4 := Finset.mem_range.1 hq'
    split_ifs with e1 e2 e3 <;> first | rfl |
      exact absurd ⟨e3, e2 ▸ Nat.lt_succ_iff.1 h4, Finset.mem_range.1 e1⟩ h3

/-- A subspace with the diagrams has all coefficients. -/
theorem exists_mem_forall_coefficient_eq
    {W : Submodule k (BraidingBimodule Q lam w ({i} : Multiset I))}
    (hW : ∀ p ≤ l, ∀ q ≤ l, ∀ n, crossedWeight lam w i p q ≤ n → ∃ x ∈ W, IsDiagram p q n x)
    (y : BraidingBimodule Q lam w ({i} : Multiset I)) :
    ∃ x ∈ W, ∀ p q n, coefficient Q lam w i p q n x = coefficient Q lam w i p q n y := by
  have h1 (p₀ : ℕ) : ∃ x ∈ W, p₀ ≤ l → ∀ p q n, coefficient Q lam w i p q n x =
      if p = p₀ then coefficient Q lam w i p₀ q n y else 0 := by
    by_cases hp₀ : p₀ ≤ l
    · obtain ⟨x, hx, hx'⟩ := exists_mem_coefficient_eq hp₀ (hW p₀ hp₀)
        (fun q n => coefficient Q lam w i p₀ q n y) fun q n h2 =>
          not_lt.1 fun h3 => h2 (coefficient_eq_zero_of_lt h3 y)
      refine ⟨x, hx, fun _ p q n => (hx' p q n).trans ?_⟩
      by_cases h2 : q ≤ l ∧ n < lamSum lam i p₀
      · exact if_congr (by simp [h2]) rfl rfl
      · rw [if_neg fun h3 => h2 h3.2]
        refine (ite_eq_right_iff.2 fun _ => ?_).symm
        rw [coefficient, dif_neg fun h3 => h2 h3.2, LinearMap.zero_apply]
    · exact ⟨0, W.zero_mem, fun h => absurd h hp₀⟩
  choose X hXW hX using h1
  refine ⟨∑ p ∈ Finset.range (l + 1), X p, W.sum_mem fun p _ => hXW p, fun p q n => ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun r hr => hX r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) p
    q n]
  refine (Finset.sum_ite_eq _ _ _).trans (ite_eq_left_iff.2 fun hp => ?_)
  rw [coefficient, dif_neg fun h => hp (Finset.mem_range.2 (Nat.lt_succ_iff.2 h.1)),
    LinearMap.zero_apply]

section Labels

variable (m : Fin (l - 1))

/-- The crossing keeps the strands on the left of a place that is not between its strands. -/
theorem crossingPerm_lt_iff {p : ℕ} (hp : p ≠ m + 1) (r : Fin l) :
    ((crossingPerm m r : Fin l) : ℕ) < p ↔ (r : ℕ) < p := by
  have h1 : ((lo m : Fin l) : ℕ) = m := rfl
  have h2 : ((hi m : Fin l) : ℕ) = m + 1 := rfl
  rcases eq_or_ne r (lo m) with rfl | h3
  · rw [Equiv.swap_apply_left]
    omega
  rcases eq_or_ne r (hi m) with rfl | h4
  · rw [Equiv.swap_apply_right]
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]

/-- The labels below the crossing. -/
theorem below_apply (r : Fin l) :
    (lam ∘ ⇑(crossingPerm m)⁻¹) (crossingPerm m r) = lam r := by
  simp

/-- The weights on the left of a place beside the crossing. -/
theorem lamSum_below {p : ℕ} (hp : p ≠ m + 1) :
    lamSum (lam ∘ ⇑(crossingPerm m)⁻¹) i p = lamSum lam i p := by
  rw [lamSum, ← Equiv.sum_comp (crossingPerm m)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [below_apply]
  exact if_congr (crossingPerm_lt_iff m hp r) rfl rfl

/-- The required units for one more crossing beside the black strand. -/
theorem crossedWeight_mul_crossingPerm (τ : Equiv.Perm (Fin l)) {p : ℕ} (hp : p ≠ m + 1) (q : ℕ) :
    crossedWeight lam (τ * crossingPerm m) i p q =
      crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i p q := by
  refine (Finset.sum_congr rfl fun r _ => ?_).trans (Equiv.sum_comp (crossingPerm m) _)
  rw [below_apply]
  exact if_congr (and_congr_left' (crossingPerm_lt_iff m hp r).symm) rfl rfl

/-- The weight of the first strand below the crossing. -/
theorem below_lo : (lam ∘ ⇑(crossingPerm m)⁻¹) (lo m) = lam (hi m) := by
  simp

/-- The weight of the second strand below the crossing. -/
theorem below_hi : (lam ∘ ⇑(crossingPerm m)⁻¹) (hi m) = lam (lo m) := by
  simp

/-- The weights on the left of a place between the strands below the crossing. -/
theorem lamSum_below_between : lamSum (lam ∘ ⇑(crossingPerm m)⁻¹) i (m + 1) =
    lamSum lam i m + lam (hi m) i := by
  rw [← lamSum_below m (Nat.lt_succ_self _).ne, ← below_lo (lam := lam)]
  exact lamSum_succ _ i (lo m).isLt

/-- The weights on the left of a place behind the crossing. -/
theorem lamSum_below_behind : lamSum (lam ∘ ⇑(crossingPerm m)⁻¹) i (m + 2) =
    lamSum lam i m + lam (hi m) i + lam (lo m) i := by
  rw [← lamSum_below_between, ← below_hi (lam := lam)]
  exact lamSum_succ _ i (hi m).isLt

/-- The required units of a place between the strands below the crossing. -/
theorem crossedWeight_below_between (τ : Equiv.Perm (Fin l)) (q : ℕ) :
    crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i (m + 1) q =
      crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i m q +
        if q ≤ τ (lo m) then lam (hi m) i else 0 := by
  rw [← below_lo (lam := lam)]
  exact crossedWeight_succ (lo m).isLt q

/-- The required units of a place behind the crossing. -/
theorem crossedWeight_below_behind (τ : Equiv.Perm (Fin l)) (q : ℕ) :
    crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i (m + 2) q =
      crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i (m + 1) q +
        if q ≤ τ (hi m) then lam (lo m) i else 0 := by
  rw [← below_hi (lam := lam)]
  exact crossedWeight_succ (hi m).isLt q

/-- The required units of a place between the strands over the crossing. -/
theorem crossedWeight_between (τ : Equiv.Perm (Fin l)) (q : ℕ) :
    crossedWeight lam (τ * crossingPerm m) i (m + 1) q =
      crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i m q +
        if q ≤ τ (hi m) then lam (lo m) i else 0 := by
  have h : (τ * crossingPerm m) (lo m) = τ (hi m) := by simp
  rw [← crossedWeight_mul_crossingPerm m τ (Nat.lt_succ_self _).ne, ← h]
  exact crossedWeight_succ (lo m).isLt q

/-- One more crossing adds an inversion only to strands in order. -/
theorem apply_lo_lt_apply_hi {τ : Equiv.Perm (Fin l)}
    (h : inversions (τ * crossingPerm m) = inversions (crossingPerm m) + inversions τ) :
    τ (lo m) < τ (hi m) := by
  cases l with
  | zero => exact m.elim0
  | succ n =>
    have e : ∀ v : Equiv.Perm (Fin (n + 1)), inversions v = Garside.Perm.invCount v := fun v =>
      congrArg Finset.card (Finset.ext fun q => by simp [Garside.Perm.mem_inversions])
    rw [inversions_swap_lo_hi, e, e] at h
    rcases lt_trichotomy (τ (lo m)) (τ (hi m)) with h1 | h1 | h1
    · exact h1
    · exact absurd (congrArg Fin.val (τ.injective h1)) (Nat.succ_ne_self m).symm
    · have h2 : Garside.Perm.invCount (τ * crossingPerm m) + 1 = Garside.Perm.invCount τ :=
        Garside.Perm.invCount_mul_adjSwap_of_gt (i := m) h1
      omega

end Labels

section Product

variable {m : Fin (l - 1)} {τ π : Equiv.Perm (Fin l)} (e : τ * crossingPerm m = π)
  (hlen : inversions π = inversions (crossingPerm m) + inversions τ)
  (n : BraidingBimodule Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ ({i} : Multiset I))

/-- The coefficients of the crossing over an element. -/
theorem coefficient_crossingSum_mul (p q j : ℕ) :
    coefficient Q lam π i p q j (braidingMul Q e rfl hlen (crossingSum Q lam i m) n) =
      if p ≠ m + 1 then coefficient Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i p q j n else 0 := by
  have h1 : ∀ r ∈ Finset.range (l + 1), coefficient Q lam π i p q j
      (braidingMul Q e rfl hlen (bareCrossing Q lam i m r) n) = if r = p then if p ≠ m + 1 then
        coefficient Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i p q j n else 0 else 0 := by
    intro r hr
    by_cases h2 : r = m + 1
    · rw [h2, bareCrossing_eq_zero, map_zero, LinearMap.zero_apply, map_zero]
      split_ifs with h3 h4 <;> first | rfl | exact absurd h3.symm h4
    · rw [coefficient_braidingMul e rfl hlen (isDiagram_bareCrossing m h2)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)),
        Nat.sub_zero]
      by_cases h3 : r = p
      · subst h3
        rw [if_pos rfl, if_pos h2]
        by_cases h4 : j < lamSum lam i r
        · rw [if_pos ⟨rfl, Nat.zero_le _, h4⟩]
        · rw [if_neg fun h5 => h4 h5.2.2, coefficient_eq_zero_of_le]
          rw [lamSum_below m h2]
          exact not_lt.1 h4
      · rw [if_neg h3, if_neg fun h4 => h3 h4.1.symm]
  rw [crossingSum, map_sum, LinearMap.sum_apply, map_sum, Finset.sum_congr rfl h1,
    Finset.sum_ite_eq' _ _ _]
  by_cases h2 : p ≤ l
  · rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_iff.2 h2))]
  · rw [if_neg fun h3 => h2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h3)), coefficient,
      dif_neg fun h3 => h2 h3.1, LinearMap.zero_apply, ite_self]

/-- The coefficients of the two ways between the red strands over an element. -/
theorem coefficient_betweenSum_mul (p q j : ℕ) :
    coefficient Q lam π i p q j (braidingMul Q e rfl hlen (betweenSum Q lam i m) n) =
      if p = m + 1 ∧ j < lamSum lam i (m + 1) then
        (if lam (lo m) i ≤ j then
          coefficient Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i m q (j - lam (lo m) i) n else 0) +
        coefficient Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i (m + 2) q j n
      else 0 := by
  have hm : (m : ℕ) + 2 ≤ l := by omega
  rw [betweenSum, map_add, LinearMap.add_apply, map_add,
    coefficient_braidingMul e rfl hlen (isDiagram_fromLeft m) (by omega) (by omega),
    coefficient_braidingMul e rfl hlen (isDiagram_fromRight m) (by omega) (by omega), Nat.sub_zero]
  by_cases h1 : p = m + 1 ∧ j < lamSum lam i (m + 1)
  · simp [h1.1, h1.2]
  · rw [if_neg h1, if_neg fun h2 => h1 ⟨h2.1, h2.2.2⟩, if_neg fun h2 => h1 ⟨h2.1, h2.2.2⟩, add_zero]

variable {n} (hb : HasBasis Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i)
include hb

/-- **The relations between the products**: a combination of the two generators of the crossing
has no coefficients only if the first factor lives between the strands and the second one comes
from passing the crossing on either side. -/
theorem HasBasis.exists_eq_smul
    {n₁ n₂ : BraidingBimodule Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ ({i} : Multiset I)}
    (h1 : ∀ p q j, coefficient Q lam π i p q j
      (braidingMul Q e rfl hlen (crossingSum Q lam i m) n₁ +
        braidingMul Q e rfl hlen (betweenSum Q lam i m) n₂) = 0) :
    n₁ = belowIdem Q lam i m (m + 1) • n₁ ∧ ∃ n',
      belowIdem Q lam i m m • n₂ = belowUp Q lam i m m • n' ∧
      belowIdem Q lam i m (m + 2) • n₂ = -(belowDown Q lam i m (m + 1) • n') := by
  have hm : (m : ℕ) + 2 ≤ l := by omega
  simp only [map_add, coefficient_crossingSum_mul, coefficient_betweenSum_mul] at h1
  refine ⟨hb.ext fun p q j => ?_, ?_⟩
  · rw [belowIdem, coefficient_idem (by omega)]
    by_cases hp : p = m + 1
    · rw [if_pos hp]
    · have h2 := h1 p q j
      rw [if_pos hp, if_neg fun h3 => hp h3.1, add_zero] at h2
      rw [if_neg hp, h2]
  · have h2 := fun q j => h1 (m + 1) q j
    simp only [ne_eq, not_true_eq_false, if_false, zero_add, true_and] at h2
    have h3 : τ (lo m) < τ (hi m) := apply_lo_lt_apply_hi m (by rw [e, hlen])
    have hS : lamSum lam i (m + 1) = lamSum lam i m + lam (lo m) i := lamSum_succ lam i _
    have hS1 := lamSum_below_between (lam := lam) (i := i) m
    have hS2 := lamSum_below_behind (lam := lam) (i := i) m
    have hW1 := crossedWeight_below_between (lam := lam) (i := i) m τ
    have hW2 := crossedWeight_below_behind (lam := lam) (i := i) m τ
    generalize hf : (fun r q j => coefficient Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i r q j n₂) = f
    have hf' (r q j : ℕ) : coefficient Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ i r q j n₂ = f r q j := by
      rw [← hf]
    have hlt {r q j : ℕ} (hj : j < crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i r q) :
        f r q j = 0 := by
      rw [← hf', coefficient_eq_zero_of_lt hj]
    have hle {r q j : ℕ} (hj : lamSum (lam ∘ ⇑(crossingPerm m)⁻¹) i r ≤ j) : f r q j = 0 := by
      rw [← hf', coefficient_eq_zero_of_le hj]
    have hq {r q j : ℕ} (hj : ¬ q ≤ l) : f r q j = 0 := by
      rw [← hf', coefficient, dif_neg fun h4 => hj h4.2.1, LinearMap.zero_apply]
    simp only [hf'] at h2
    have hg : ∀ q j, (if j < lamSum lam i m then f m q j else -f (m + 2) q (j + lam (lo m) i)) ≠
        0 → crossedWeight (lam ∘ ⇑(crossingPerm m)⁻¹) τ i (m + 1) q ≤ j := by
      intro q j
      contrapose!
      intro hj
      have h4 := hW1 q
      have h5 := hW2 q
      split_ifs with h6
      · by_cases h7 : q ≤ τ (lo m)
        · rw [if_pos (h7.trans h3.le)] at h5
          have h8 := h2 q (j + lam (lo m) i)
          rwa [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel,
            hlt (r := m + 2) (by omega), add_zero] at h8
        · rw [if_neg h7] at h4
          exact hlt (by omega)
      · by_cases h7 : q ≤ τ (hi m)
        · rw [if_pos h7] at h5
          rw [hlt (by omega), neg_zero]
        · rw [if_neg fun h8 => h7 (h8.trans h3.le)] at h4
          have h8 :=
            crossedWeight_le_lamSum (lam := lam ∘ ⇑(crossingPerm m)⁻¹) (w := τ) (i := i) m q
          rw [lamSum_below m (Nat.lt_succ_self _).ne] at h8
          omega
    obtain ⟨n', -, hn'⟩ := exists_mem_coefficient_eq (W := ⊤) (p₀ := m + 1) (by omega)
      (fun q hq n hn => (hb.exists_isDiagram (by omega) hq hn).imp fun _ h => ⟨trivial, h⟩) _ hg
    refine ⟨n', hb.ext fun p q j => ?_, hb.ext fun p q j => ?_⟩
    · rw [belowIdem, coefficient_idem (by omega), belowUp, coefficient_upAt (by omega), hn',
        lamSum_below m (Nat.lt_succ_self _).ne, hS1, hf']
      by_cases hp : p = m
      · subst hp
        rw [if_pos rfl]
        by_cases hj : j < lamSum lam i m
        · rw [if_pos ⟨rfl, hj⟩]
          by_cases hq' : q ≤ l
          · rw [if_pos ⟨rfl, hq', by omega⟩, if_pos hj]
          · rw [hq hq', if_neg fun h4 => hq' h4.2.1]
        · rw [if_neg fun h4 => hj h4.2]
          exact hle (by rwa [lamSum_below m (Nat.lt_succ_self _).ne, ← not_lt])
      · rw [if_neg hp, if_neg fun h4 => hp h4.1]
    · rw [belowIdem, coefficient_idem (by omega), map_neg, belowDown, coefficient_downAt (by omega),
        hn', hS1, hf']
      have h4 : (lam ∘ ⇑(crossingPerm m)⁻¹) ⟨m + 1, by omega⟩ = lam (lo m) := below_hi m
      rw [h4]
      by_cases hp : p = m + 2
      · subst hp
        rw [if_pos rfl]
        have h5 := h2 q j
        by_cases hj : lam (lo m) i ≤ j
        · rw [if_pos ⟨rfl, hj⟩]
          by_cases hq' : q ≤ l ∧ j - lam (lo m) i < lamSum lam i m + lam (hi m) i
          · rw [if_pos ⟨rfl, hq'⟩]
            split_ifs with h6
            · rw [if_pos (by omega), if_pos hj] at h5
              exact eq_neg_of_add_eq_zero_right h5
            · rw [neg_neg, Nat.sub_add_cancel hj]
          · rw [if_neg fun h6 => hq' h6.2, neg_zero]
            by_cases hq'' : q ≤ l
            · exact hle (by omega)
            · exact hq hq''
        · rw [if_neg fun h6 => hj h6.2, neg_zero]
          rwa [if_pos (by omega), if_neg hj, zero_add] at h5
      · rw [if_neg hp, if_neg fun h6 => hp h6.1, neg_zero]

omit hb in
/-- The algebra between two factors acts on either of them. -/
theorem braidingMul_balanced (a : Below Q lam i m)
    (x : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I))
    (y : BraidingBimodule Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ ({i} : Multiset I)) :
    braidingMul Q e rfl hlen (MulOpposite.op a • x) y = braidingMul Q e rfl hlen x (a • y) := by
  subst e
  exact FloerLinks.Webster.composeBraiding_balanced hlen Q a x y

omit hb in
/-- The black strand between the red strands at both ends passes the crossing on either side. -/
theorem op_belowUp_smul_fromLeft : MulOpposite.op (belowUp Q lam i m m) • fromLeft Q lam i m =
    MulOpposite.op (belowDown Q lam i m (m + 1)) • fromRight Q lam i m := by
  exact (smul_comm _ _ _).symm.trans ((downAt_smul_op_upAt_smul_bareCrossing m).trans
    (smul_comm _ _ _))

omit hb in
/-- Passing the crossing on either side gives the same. -/
theorem betweenSum_mul_eq_zero
    {n₂ n' : BraidingBimodule Q (lam ∘ ⇑(crossingPerm m)⁻¹) τ ({i} : Multiset I)}
    (h1 : belowIdem Q lam i m m • n₂ = belowUp Q lam i m m • n')
    (h2 : belowIdem Q lam i m (m + 2) • n₂ = -(belowDown Q lam i m (m + 1) • n')) :
    braidingMul Q e rfl hlen (betweenSum Q lam i m) n₂ = 0 := by
  have hm : (m : ℕ) + 2 ≤ l := by omega
  have h3 := ((isDiagram_fromLeft (Q := Q) (lam := lam) (i := i) m).op_idem_smul (by omega)
    (show (m : ℕ) ≤ l by omega)).trans (if_pos rfl)
  have h4 := ((isDiagram_fromRight (Q := Q) (lam := lam) (i := i) m).op_idem_smul hm hm).trans
    (if_pos rfl)
  rw [betweenSum, map_add, LinearMap.add_apply, ← h3, ← h4, braidingMul_balanced,
    braidingMul_balanced, h1, h2, map_neg, ← braidingMul_balanced, ← braidingMul_balanced,
    op_belowUp_smul_fromLeft, add_neg_cancel]

omit hb in
/-- The products are combinations of those with the two generators. -/
theorem exists_eq_add {x : BraidingBimodule Q lam π ({i} : Multiset I)}
    (hx : x ∈ mulRange Q ({i} : Multiset I) e lam hlen) : ∃ n₁ n₂,
      x = braidingMul Q e rfl hlen (crossingSum Q lam i m) n₁ +
        braidingMul Q e rfl hlen (betweenSum Q lam i m) n₂ := by
  let V := LinearMap.range ((braidingMul Q e rfl hlen (crossingSum Q lam i m)).coprod
    (braidingMul Q e rfl hlen (betweenSum Q lam i m)))
  have h : mulRange Q ({i} : Multiset I) e lam hlen ≤ V := by
    refine Submodule.map₂_le.2 fun X _ n _ => ?_
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 ((span_pair_eq_top (Q := Q) (lam := lam)
      (i := i) m).ge (Submodule.mem_top (x := X)))
    refine ⟨(a.unop • n, b.unop • n), ?_⟩
    rw [LinearMap.coprod_apply, map_add, LinearMap.add_apply, ← braidingMul_balanced,
      ← braidingMul_balanced]
    rfl
  obtain ⟨n, hn⟩ := h hx
  exact ⟨n.1, n.2, hn.symm⟩

/-- The coefficients determine a sum of products. -/
theorem HasBasis.eq_zero_of_mem_mulRange {x : BraidingBimodule Q lam π ({i} : Multiset I)}
    (hx : x ∈ mulRange Q ({i} : Multiset I) e lam hlen)
    (h : ∀ p q n, coefficient Q lam π i p q n x = 0) : x = 0 := by
  obtain ⟨n₁, n₂, rfl⟩ := exists_eq_add e hlen hx
  obtain ⟨h1, n', h2, h3⟩ := hb.exists_eq_smul e hlen h
  rw [betweenSum_mul_eq_zero e hlen h2 h3, h1, ← braidingMul_balanced,
    op_idem_smul_crossingSum m (by omega), bareCrossing_eq_zero, map_zero, LinearMap.zero_apply,
    add_zero]

/-- **The basis for one more crossing**, if the products span. -/
theorem HasBasis.mul_crossingPerm (hV : mulRange Q ({i} : Multiset I) e lam hlen = ⊤) :
    HasBasis Q lam π i := by
  refine ⟨fun {p q n} hp hq hn => ?_, fun x hx =>
    hb.eq_zero_of_mem_mulRange e hlen (hV.ge trivial) hx⟩
  subst e
  by_cases hpm : p = m + 1
  · subst hpm
    rw [crossedWeight_between] at hn
    have h1 := crossedWeight_below_between (lam := lam) (i := i) m τ q
    have h2 := crossedWeight_below_behind (lam := lam) (i := i) m τ q
    by_cases h3 : q ≤ τ (lo m)
    · rw [if_pos (h3.trans (apply_lo_lt_apply_hi m hlen).le)] at hn
      obtain ⟨y, hy⟩ :=
        hb.exists_isDiagram (show (m : ℕ) ≤ l by omega) hq (Nat.le_sub_of_add_le hn)
      have h4 := (isDiagram_fromLeft (Q := Q) m).mul rfl rfl hlen hy
      rw [Nat.add_sub_cancel' (by omega)] at h4
      exact ⟨_, h4⟩
    · rw [if_neg h3, add_zero] at h1
      obtain ⟨y, hy⟩ := hb.exists_isDiagram (show (m : ℕ) + 2 ≤ l by omega) hq
        (h2.trans (congrArg (· + _) h1) ▸ hn)
      exact ⟨_, (zero_add n) ▸ (isDiagram_fromRight m).mul rfl rfl hlen hy⟩
  · rw [crossedWeight_mul_crossingPerm m τ hpm] at hn
    obtain ⟨y, hy⟩ := hb.exists_isDiagram hp hq hn
    exact ⟨_, (zero_add n) ▸ (isDiagram_bareCrossing m hpm).mul rfl rfl hlen hy⟩

end Product

end FurtherTheory.Webster

end
