/-
The residues of the change of the projective connection against the expansions of a motion.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Residues

/-!
# The residues of the change of the normalised projective connection

Replacing the subgroup on which the projective connection is normalised changes the expansions of
its forms of the second kind by combinations of holomorphic forms.  The residue of the change of
the connection times a series `ℓ` is then a combination of the principal coefficients of the
products of those forms with `ℓ`.

## Main results

* `LaurentSeries.coeff_mul_eq_sum_range`: a coefficient of a product as a finite sum.
* `LaurentSeries.residue_change_mul`: the residue of the change of the connection.
* `LaurentSeries.IsExpansionAtZero.deriv_series`: the expansion of a derivative.
-/

open HahnSeries Filter
open scoped Topology

noncomputable section

namespace LaurentSeries

/-- A coefficient of the product of a series without negative powers and a series with powers from
`-M` on is a finite sum. -/
theorem coeff_mul_eq_sum_range {x l : LaurentSeries ℂ} (hx : ∀ k < 0, x.coeff k = 0) {M : ℤ}
    (hl : ∀ k < -M, l.coeff k = 0) {q : ℤ} {N : ℕ} (hN : q + M < N) :
    (x * l).coeff q = ∑ k ∈ Finset.range N, x.coeff k * l.coeff (q - k) := by
  classical
  rw [HahnSeries.coeff_mul]
  have hinj : Set.InjOn Prod.fst
      (Finset.antidiagonal x.isPWO_support l.isPWO_support q : Set (ℤ × ℤ)) :=
    fun p hp p' hp' hpp' => Prod.ext hpp' (by
      have := (Finset.mem_antidiagonal.1 hp).2.2
      have := (Finset.mem_antidiagonal.1 hp').2.2
      omega)
  have e1 : ∑ p ∈ Finset.antidiagonal x.isPWO_support l.isPWO_support q,
      x.coeff p.1 * l.coeff p.2 =
      ∑ m ∈ (Finset.antidiagonal x.isPWO_support l.isPWO_support q).image Prod.fst,
        x.coeff m * l.coeff (q - m) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (Finset.mem_antidiagonal.1 hp).2.2, add_sub_cancel_left]
  rw [e1, ← Finset.sum_image (s := Finset.range N) (g := fun k : ℕ => (k : ℤ))
    (f := fun m => x.coeff m * l.coeff (q - m)) (fun a _ b _ h => Nat.cast_injective h)]
  refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    have h1' : 0 ≤ p.1 := le_of_not_gt fun h => h1 (hx _ h)
    have h2' : -M ≤ p.2 := le_of_not_gt fun h => h2 (hl _ h)
    exact Finset.mem_image.2 ⟨p.1.toNat, Finset.mem_range.2 (by omega), by simp [h1']⟩
  · by_contra h0
    obtain ⟨h1, h2⟩ := ne_zero_and_ne_zero_of_mul h0
    exact hm' (Finset.mem_image.2 ⟨(m, q - m), Finset.mem_antidiagonal.2
      ⟨h1, h2, add_sub_cancel ..⟩, rfl⟩)

/-- **The residue of the change of the connection.**  Let `s` and `s'` be made from the series
`c m` and `c' m` as a projective connection is, and let `c' m = c m - ∑ a m j • f j` with the
series `f j` without negative powers.  Then the residue of `(s' - s) ℓ` is `-6` times the sum
over `m` and `j` of `(m + 1) a m j` times the coefficient of degree `-(m + 1)` of `f j ℓ`. -/
theorem residue_change_mul {n : ℕ} {s s' l : LaurentSeries ℂ} {c c' : ℕ → LaurentSeries ℂ}
    {f : Fin n → LaurentSeries ℂ} {a : ℕ → Fin n → ℂ}
    (hs : ∀ k < 0, s.coeff k = 0) (hs' : ∀ k < 0, s'.coeff k = 0)
    (hsc : ∀ k : ℕ, s.coeff (k : ℤ) =
      6 * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℂ) * (c m).coeff ((k : ℤ) - m))
    (hsc' : ∀ k : ℕ, s'.coeff (k : ℤ) =
      6 * ∑ m ∈ Finset.range (k + 1), (m + 1 : ℂ) * (c' m).coeff ((k : ℤ) - m))
    (hf : ∀ j, ∀ k < 0, (f j).coeff k = 0) (hc : ∀ m, c' m = c m - ∑ j, a m j • f j)
    {M : ℕ} (hl : ∀ k < -(M : ℤ), l.coeff k = 0) :
    ((s' - s) * l).coeff (-1) =
      -6 * ∑ j, ∑ m ∈ Finset.range M, (m + 1 : ℂ) * a m j * (f j * l).coeff (-((m : ℤ) + 1)) := by
  rw [coeff_mul_eq_sum_range (M := M) (N := M) (fun k hk => by simp [hs k hk, hs' k hk]) hl
    (by omega)]
  have key : ∀ j, ∀ m ∈ Finset.range M, (f j * l).coeff (-((m : ℤ) + 1)) =
      ∑ k ∈ Finset.Ico m M, (f j).coeff ((k : ℤ) - m) * l.coeff (-1 - k) := by
    intro j m hm
    have := Finset.mem_range.1 hm
    rw [coeff_mul_eq_sum_range (M := M) (N := M - m) (hf j) hl (by omega),
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [add_sub_cancel_left, show -((m : ℤ) + 1) - i = -1 - (m + i) by ring]
  have hd : ∀ k : ℕ, (s' - s).coeff (k : ℤ) * l.coeff (-1 - k) =
      ∑ m ∈ Finset.range (k + 1), -6 * ∑ j, (m + 1 : ℂ) * a m j *
        ((f j).coeff ((k : ℤ) - m) * l.coeff (-1 - k)) := by
    intro k
    rw [HahnSeries.coeff_sub, hsc, hsc', ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hc, HahnSeries.coeff_sub, HahnSeries.coeff_sum, mul_sub, sub_sub_cancel_left,
      Finset.mul_sum, neg_mul, Finset.sum_mul, mul_neg, neg_mul]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    ring
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun k _ => hd k]
  rw [Finset.sum_comm' (t' := Finset.range M) (s' := fun m => Finset.Ico m M) (by
    intro k m
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega)]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [key j m hm, Finset.mul_sum]

/-- The coefficient of degree `k` of the expansion of a derivative is `k + 1` times the next
coefficient of the expansion. -/
theorem IsExpansionAtZero.deriv_series {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) :
    ∃ d : LaurentSeries ℂ, d.IsExpansionAtZero (deriv F) ∧
      ∀ k : ℤ, d.coeff k = ((k + 1 : ℤ) : ℂ) * c.coeff (k + 1) := by
  refine ⟨single (-1) 1 * LaurentSeries.eulerDerivation ℂ c,
    ((isExpansionAtZero_monomial (-1) 1).mul_series h.eulerDerivation).of_eventuallyEq ?_,
    fun k => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    simp [hs]
  · conv_lhs => rw [show k = (k + 1) + (-1) by ring, HahnSeries.coeff_single_mul_add]
    exact one_mul _

end LaurentSeries

end
