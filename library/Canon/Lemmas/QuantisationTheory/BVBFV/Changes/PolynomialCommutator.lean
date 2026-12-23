/-
The derivative of a polynomial family of operators is its commutator with the generators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PolynomialFlow

/-!
# The commutator equation of a polynomial family

For a family `Ω j` of operators with `(j + 1) Ω (j + 1) = ∑ [τ i, Ω m]` over `i + m = j` the sum
`∑ t ^ j Ω j` is differentiable in `t`, coefficient by coefficient, and its derivative is the
commutator of `∑ t ^ i τ i` with it.

## Main results

* `QuantisationTheory.BVBFV.IsOrderFamily.exists_isOrderSum_pow`: the sums at time `t` exist.
* `QuantisationTheory.BVBFV.hasDerivAt_orderSum_commutator`: **the equation.**
-/

noncomputable section

namespace QuantisationTheory.BVBFV

open Finset

variable {α : Type*} {wt : α → ℤ} {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)}
  {τ Ω : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ} {r r' : ℤ} {F : α → LaurentSeries ℂ}
  {c : ℤ}

/-- The sum of the family at time `t` exists. -/
theorem IsOrderFamily.exists_isOrderSum_pow (hΩ : IsOrderFamily wt R r Ω) (hF : F ∈ R)
    (hc : HasOrderAtLeast wt c F) (t : ℂ) :
    ∃ S, IsOrderSum (fun i => (HahnSeries.C (t ^ i) : LaurentSeries ℂ) • Ω i F) S :=
  exists_isOrderSum (c := c + r) (fun i => (hΩ.shift i F hF c hc).const_smul _) fun d =>
    (hΩ.eventually d).imp fun _ hm i hi => (hm i hi F hF c hc).const_smul _

/-- A coefficient of the sum at time `t` as a polynomial in `t`. -/
theorem IsOrderFamily.coeff_isOrderSum_pow {N : ℕ} {d : ℕ}
    (hN : ∀ i ≥ N, ∀ F ∈ R, ∀ c, HasOrderAtLeast wt c F → HasOrderAtLeast wt (c + r + d) (Ω i F))
    (hF : F ∈ R) (hc : HasOrderAtLeast wt c F) {t : ℂ} {S : α → LaurentSeries ℂ}
    (hS : IsOrderSum (fun i => (HahnSeries.C (t ^ i) : LaurentSeries ℂ) • Ω i F) S) (l : α) (e : ℤ)
    (he : 2 * e + wt l < c + r + d) {N' : ℕ} (hN' : N ≤ N') :
    (S l).coeff e = ∑ i ∈ range N', t ^ i * (Ω i F l).coeff e := by
  rw [(hS l e).2, finsum_eq_finsetSum_of_support_subset (s := range N') _ fun i hi =>
    mem_coe.2 (mem_range.2 (not_le.1 fun h => hi ?_))]
  · exact sum_congr rfl fun i _ => coeff_const_smul _ _ _ _
  · simp only [coeff_const_smul]
    rw [hN i (hN'.trans h) F hF c hc l e he, mul_zero]

/-- **The commutator equation**: the derivative of the sum of the family at time `t` is the
commutator with the sum of the generators. -/
theorem hasDerivAt_orderSum_commutator (hτ : IsOrderFamily wt R r' τ) (hΩ : IsOrderFamily wt R r Ω)
    (hcomm : ∀ j : ℕ, ∀ G ∈ R, (HahnSeries.C (j + 1 : ℂ) : LaurentSeries ℂ) • Ω (j + 1) G =
      ∑ i ∈ range (j + 1), (τ i (Ω (j - i) G) - Ω (j - i) (τ i G)))
    (hF : F ∈ R) (hc : HasOrderAtLeast wt c F) {A : ℝ → α → LaurentSeries ℂ}
    (hA : ∀ s : ℝ, IsOrderSum (fun i => (HahnSeries.C ((s : ℂ) ^ i) : LaurentSeries ℂ) • Ω i F)
      (A s)) {t : ℝ} (hAR : A t ∈ R) {B C₁ C₂ : α → LaurentSeries ℂ}
    (hB : IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) • τ i F) B)
    (hBR : B ∈ R)
    (hC₁ : IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) • τ i (A t)) C₁)
    (hC₂ : IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) • Ω i B) C₂)
    (l : α) (e : ℤ) :
    HasDerivAt (fun s => (A s l).coeff e) ((C₁ l).coeff e - (C₂ l).coeff e) t := by
  set d := (2 * e + wt l - c - r + 1).toNat + (2 * e + wt l - c - r - r' + 1).toNat with hd
  obtain ⟨N, hN⟩ := hΩ.eventually d
  obtain ⟨M, hM⟩ := hτ.eventually d
  have hΩR := fun k => hΩ.mem k F hF
  have hτR := fun i => hτ.mem i F hF
  have hΩF := fun k => hΩ.shift k F hF c hc
  have hτF := fun i => hτ.shift i F hF c hc
  set b : ℕ → ℕ → ℂ := fun i k =>
    (τ i (Ω k F) l).coeff e - (Ω k (τ i F) l).coeff e with hb
  have hb0 : ∀ i k, i + k < M + N → (M ≤ i ∨ N ≤ k) → b i k = 0 := by
    rintro i k - (hi | hk)
    · rw [hb]
      simp only
      rw [hM i hi _ (hΩR k) _ (hΩF k) l e (by omega),
        hΩ.shift k _ (hτR i) _ (hM i hi F hF c hc) l e (by omega), sub_zero]
    · rw [hb]
      simp only
      rw [hτ.shift i _ (hΩR k) _ (hN k hk F hF c hc) l e (by omega),
        hN k hk _ (hτR i) _ (hτF i) l e (by omega), sub_zero]
  have hval : ∀ s : ℝ, (A s l).coeff e =
      ∑ k ∈ range (M + N + 1), (s : ℂ) ^ k * (Ω k F l).coeff e := fun s =>
    IsOrderFamily.coeff_isOrderSum_pow hN hF hc (hA s) l e (by omega) (by omega)
  have hderiv : HasDerivAt
      (fun s : ℝ => ∑ k ∈ range (M + N + 1), (s : ℂ) ^ k * (Ω k F l).coeff e)
      (∑ k ∈ range (M + N + 1), (k : ℂ) * (t : ℂ) ^ (k - 1) * (Ω k F l).coeff e) t :=
    HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow k (t : ℂ)).comp_ofReal).mul_const _
  rw [funext hval]
  convert hderiv using 1
  have hrec : ∀ j : ℕ, ((j : ℂ) + 1) * (Ω (j + 1) F l).coeff e =
      ∑ i ∈ range (j + 1), b i (j - i) := fun j => by
    rw [← coeff_const_smul, hcomm j F hF, Finset.sum_apply, HahnSeries.coeff_sum]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply, HahnSeries.coeff_sub]
  rw [Finset.sum_range_succ' _ (M + N)]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_congr rfl fun (j : ℕ) _ => show ((j : ℂ) + 1) * (t : ℂ) ^ j *
      (Ω (j + 1) F l).coeff e = (t : ℂ) ^ j * ∑ i ∈ range (j + 1), b i (j - i) by
    rw [← hrec]; ring, sum_range_antidiagonal (fun j => (t : ℂ) ^ j) b hb0]
  have h₁ : (C₁ l).coeff e =
      ∑ i ∈ range M, ∑ k ∈ range N, (t : ℂ) ^ (i + k) * (τ i (Ω k F) l).coeff e := by
    rw [IsOrderFamily.coeff_isOrderSum_pow hM hAR ((hA t).hasOrderAtLeast fun k =>
      (hΩF k).const_smul _) hC₁ l e (by omega) le_rfl]
    refine sum_congr rfl fun i _ => ?_
    rw [hτ.coeff_eq_sum i (hA t) hAR (fun k => R.smul_mem _ (hΩR k))
      (fun k hk => (hN k hk F hF c hc).const_smul _) l e (by omega), Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hτ.map_smul i _ _ (hΩR k), coeff_const_smul, pow_add, mul_assoc]
  have h₂ : (C₂ l).coeff e =
      ∑ i ∈ range M, ∑ k ∈ range N, (t : ℂ) ^ (i + k) * (Ω k (τ i F) l).coeff e := by
    rw [IsOrderFamily.coeff_isOrderSum_pow hN hBR (hB.hasOrderAtLeast fun i =>
      (hτF i).const_smul _) hC₂ l e (by omega) le_rfl, Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [hΩ.coeff_eq_sum k hB hBR (fun i => R.smul_mem _ (hτR i))
      (fun i hi => (hM i hi F hF c hc).const_smul _) l e (by omega), Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hΩ.map_smul k _ _ (hτR i), coeff_const_smul, pow_add]
    ring
  rw [h₁, h₂, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun k _ => (mul_sub _ _ _).symm

end QuantisationTheory.BVBFV
