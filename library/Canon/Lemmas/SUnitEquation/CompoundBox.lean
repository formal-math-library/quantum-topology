import Canon.Lemmas.SUnitEquation.Compound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset

/-!
# The compound of a parametric box

The `q`-th compound of the box with the bounds `Q ^ c v i` is the box with the bounds
`Q ^ ∑ i ∈ σ, c v i` at the `q`-subsets `σ`, and the sum of these exponents over all places and
all `q`-subsets is a multiple of the sum of the exponents `c v i`: every index lies in the same
number of `q`-subsets. In particular exponents of sum zero have compound exponents of sum zero.

* `SUnitEquation.compoundBox_rpow`: the compound of a parametric box.
* `SUnitEquation.exists_sum_sub_eq`: the sum over the `q`-subsets of the sums over their
  elements is a fixed multiple of the sum over all indices.
* `SUnitEquation.sum_compound_exponents_eq_zero`: compound exponents of sum zero.
* `SUnitEquation.two_le_card_sub`: for `0 < q < card ι` there are at least two `q`-subsets.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}
  {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- The compound of the parametric box `Q ^ c` is the parametric box whose exponent at a subset
is the sum of the exponents at its elements. -/
theorem compoundBox_rpow (q : ℕ) {Q : ℝ} (hQ : 0 < Q) (c : Place K S → ι → ℝ) :
    compoundBox q (fun v i => Q ^ c v i) = fun v σ => Q ^ ∑ i ∈ σ.1, c v i := by
  funext v σ
  exact (Real.rpow_sum_of_pos hQ (c v) σ.1).symm

/-- The number of `q`-subsets that contain a given element does not depend on the element. -/
theorem card_filter_mem_sub_eq (q : ℕ) (i j : ι) :
    (Finset.univ.filter fun σ : Sub ι q => i ∈ σ.1).card =
      (Finset.univ.filter fun σ : Sub ι q => j ∈ σ.1).card := by
  have hmap : ∀ σ : Sub ι q, (σ.1.map (Equiv.swap i j).toEmbedding).card = q := fun σ => by
    rw [Finset.card_map, σ.2]
  have hinv : ∀ σ : Sub ι q,
      (⟨(σ.1.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding,
        by rw [Finset.card_map, hmap σ]⟩ : Sub ι q) = σ := fun σ => by
    refine Subtype.ext (Finset.ext fun a => ?_)
    simp only [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
  refine Finset.card_nbij' (fun σ => ⟨σ.1.map (Equiv.swap i j).toEmbedding, hmap σ⟩)
    (fun σ => ⟨σ.1.map (Equiv.swap i j).toEmbedding, hmap σ⟩) ?_ ?_
    (fun σ _ => hinv σ) (fun σ _ => hinv σ)
  · intro σ hσ
    have hi : i ∈ σ.1 := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa [Finset.mem_map_equiv] using hi
  · intro σ hσ
    have hj : j ∈ σ.1 := (Finset.mem_filter.1 hσ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simpa [Finset.mem_map_equiv] using hj

/-- The sum over the `q`-subsets of the sums of a function over their elements is a multiple of
the sum of the function, by a factor that depends only on `q` and on the index set: the number
of `q`-subsets that contain a given element. -/
theorem exists_sum_sub_eq (q : ℕ) :
    ∃ N : ℕ, ∀ f : ι → ℝ, ∑ σ : Sub ι q, ∑ i ∈ σ.1, f i = N * ∑ i, f i := by
  have hcomm : ∀ f : ι → ℝ, ∑ σ : Sub ι q, ∑ i ∈ σ.1, f i =
      ∑ i, ((Finset.univ.filter fun σ : Sub ι q => i ∈ σ.1).card : ℝ) * f i := fun f => by
    rw [Finset.sum_comm' (s' := fun i => Finset.univ.filter fun σ : Sub ι q => i ∈ σ.1)
      (t' := Finset.univ) (by simp)]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun f => by rw [hcomm f]; simp⟩
  · refine ⟨(Finset.univ.filter fun σ : Sub ι q => i₀ ∈ σ.1).card, fun f => ?_⟩
    rw [hcomm f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [card_filter_mem_sub_eq q i i₀]

/-- If the exponents of a parametric box have sum zero, then so have the exponents of its
compound. -/
theorem sum_compound_exponents_eq_zero (q : ℕ) (c : Place K S → ι → ℝ)
    (hc : ∑ v, ∑ i, c v i = 0) : ∑ v, ∑ σ : Sub ι q, ∑ i ∈ σ.1, c v i = 0 := by
  obtain ⟨N, hN⟩ := exists_sum_sub_eq (ι := ι) q
  rw [Finset.sum_congr rfl fun v _ => hN (c v), ← Finset.mul_sum, hc, mul_zero]

omit [LinearOrder ι] in
/-- If `ι` has `p + q` elements with `p` and `q` positive, then there are at least two subsets
of `q` elements. -/
theorem two_le_card_sub {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = Fintype.card ι) :
    2 ≤ Fintype.card (Sub ι q) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Fintype.card_finset_len, ← hpq, show p + 1 + (q + 1) = p + q + 1 + 1 by ring,
    Nat.choose_succ_succ']
  have h1 : 0 < (p + q + 1).choose q := Nat.choose_pos (by omega)
  have h2 : 0 < (p + q + 1).choose (q + 1) := Nat.choose_pos (by omega)
  omega

end SUnitEquation
