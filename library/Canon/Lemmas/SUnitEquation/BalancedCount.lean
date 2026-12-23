import Canon.Lemmas.SUnitEquation.Index
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Sym.Card

/-!
# Counting the exponents that are not balanced

The exponents `γ` of the monomials of multidegree `d` in `m` blocks of `n` variables form the
finite set `SUnitEquation.multiExponents d`. For `γ` uniformly distributed in it, the numbers
`γ (h, i) / d h`, `h : Fin m`, are independent, lie in `[0, 1]` and have mean `1 / n`. By
Chebyshev's inequality, the exponents that are not balanced up to `ε` make up at most the
proportion `n / (4 ε² m)` of all exponents. This is the count behind the index theorem: the
conditions imposed on the auxiliary polynomial are few when `m` is large.

* `SUnitEquation.multiExponents d`: the exponents of multidegree `d`.
* `SUnitEquation.card_filter_not_isBalanced_le`: the count.
-/

open Finset

namespace SUnitEquation

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-! ### One block -/

section Block

variable [DecidableEq ι]

/-- The sum of the exponent of a variable over the exponents of degree `k` does not depend on the
variable. -/
private theorem sum_piAntidiag_apply_eq (k : ℕ) (i i' : ι) :
    ∑ f ∈ piAntidiag (univ : Finset ι) k, f i = ∑ f ∈ piAntidiag (univ : Finset ι) k, f i' := by
  have hmem : ∀ f ∈ piAntidiag (univ : Finset ι) k,
      f ∘ Equiv.swap i i' ∈ piAntidiag (univ : Finset ι) k := by
    intro f hf
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hf ⊢
    rw [← hf]
    exact Equiv.sum_comp (Equiv.swap i i') f
  refine Finset.sum_nbij' (fun f => f ∘ Equiv.swap i i') (fun f => f ∘ Equiv.swap i i') hmem hmem
    ?_ ?_ ?_
  · intro f _
    ext x
    simp
  · intro f _
    ext x
    simp
  · intro f _
    simp

/-- The exponents of degree `k` in `n` variables have mean `k / n` in each variable. -/
private theorem card_mul_sum_piAntidiag_apply (k : ℕ) (i : ι) :
    Fintype.card ι * ∑ f ∈ piAntidiag (univ : Finset ι) k, f i =
      k * (piAntidiag (univ : Finset ι) k).card := by
  calc Fintype.card ι * ∑ f ∈ piAntidiag (univ : Finset ι) k, f i
      = ∑ i' : ι, ∑ f ∈ piAntidiag (univ : Finset ι) k, f i' := by
        rw [Finset.sum_congr rfl fun i' _ => sum_piAntidiag_apply_eq k i' i, Finset.sum_const,
          card_univ, smul_eq_mul]
    _ = ∑ f ∈ piAntidiag (univ : Finset ι) k, ∑ i' : ι, f i' := Finset.sum_comm
    _ = ∑ _f ∈ piAntidiag (univ : Finset ι) k, k :=
        Finset.sum_congr rfl fun f hf => (mem_piAntidiag.1 hf).1
    _ = k * (piAntidiag (univ : Finset ι) k).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- First and second centred moments of the normalised exponent of one variable. -/
private theorem sum_sub_eq_zero_and_sum_sq_le {k : ℕ} (hk : 0 < k) (i : ι) :
    ∑ f ∈ piAntidiag (univ : Finset ι) k, ((f i : ℝ) / k - 1 / Fintype.card ι) = 0 ∧
      ∑ f ∈ piAntidiag (univ : Finset ι) k, ((f i : ℝ) / k - 1 / Fintype.card ι) ^ 2 ≤
        ((piAntidiag (univ : Finset ι) k).card : ℝ) / 4 := by
  set A := piAntidiag (univ : Finset ι) k with hA
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hS : (Fintype.card ι : ℝ) * ∑ f ∈ A, (f i : ℝ) = k * A.card := by
    exact_mod_cast card_mul_sum_piAntidiag_apply k i
  have hx : ∑ f ∈ A, (f i : ℝ) / k = (A.card : ℝ) / Fintype.card ι := by
    rw [← Finset.sum_div, div_eq_div_iff hk'.ne' hn.ne']
    linarith
  constructor
  · rw [Finset.sum_sub_distrib, hx, Finset.sum_const, nsmul_eq_mul]
    ring
  · have hle : ∀ f ∈ A, ((f i : ℝ) / k - 1 / Fintype.card ι) ^ 2 ≤
        (1 - 2 * (1 / Fintype.card ι)) * ((f i : ℝ) / k) + (1 / (Fintype.card ι : ℝ)) ^ 2 := by
      intro f hf
      have h1 : (f i : ℝ) ≤ k := by
        have : f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [(mem_piAntidiag.1 hf).1] at this
        exact_mod_cast this
      have hx0 : 0 ≤ (f i : ℝ) / k := by positivity
      have hx1 : (f i : ℝ) / k ≤ 1 := (div_le_one hk').2 h1
      nlinarith
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, Finset.sum_const, nsmul_eq_mul]
    have hμ0 : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
    have hN : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    have hμ : (A.card : ℝ) / Fintype.card ι = A.card * (1 / (Fintype.card ι : ℝ)) := by ring
    rw [hμ]
    nlinarith [sq_nonneg (1 / (Fintype.card ι : ℝ) - 1 / 2),
      mul_nonneg hN (sq_nonneg (1 / (Fintype.card ι : ℝ) - 1 / 2))]

end Block

/-! ### Independent blocks -/

section Product

variable {α : Type*}

/-- The sum over a product of finite sets of a function of one coordinate. -/
private theorem sum_piFinset_single (t : Fin m → Finset α) (φ : α → ℝ) (h : Fin m) :
    ∑ g ∈ Fintype.piFinset t, φ (g h) =
      (∑ x ∈ t h, φ x) * ∏ k ∈ univ.erase h, ((t k).card : ℝ) := by
  classical
  have key := Finset.prod_univ_sum t fun k x => if k = h then φ x else 1
  have hR : ∑ g ∈ Fintype.piFinset t, φ (g h) =
      ∑ g ∈ Fintype.piFinset t, ∏ k, if k = h then φ (g k) else 1 := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.prod_eq_single h fun k hk => if_neg hk]
    simp
  rw [hR, ← key, ← Finset.mul_prod_erase univ _ (mem_univ h)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun k hk => ?_
    simp [Finset.ne_of_mem_erase hk]

/-- Two coordinates of a product of finite sets are uncorrelated. -/
private theorem sum_piFinset_pair_eq_zero (t : Fin m → Finset α) (φ ψ : α → ℝ) {h h' : Fin m}
    (hne : h ≠ h') (hφ : ∑ x ∈ t h, φ x = 0) :
    ∑ g ∈ Fintype.piFinset t, φ (g h) * ψ (g h') = 0 := by
  classical
  have key := Finset.prod_univ_sum t fun k x =>
    if k = h then φ x else if k = h' then ψ x else 1
  have hR : ∑ g ∈ Fintype.piFinset t, φ (g h) * ψ (g h') =
      ∑ g ∈ Fintype.piFinset t, ∏ k, if k = h then φ (g k) else if k = h' then ψ (g k) else 1 := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.prod_eq_mul h h' hne fun k hk => by simp [hk.1, hk.2]]
    simp [hne.symm]
  rw [hR, ← key]
  exact Finset.prod_eq_zero (mem_univ h) (by simpa using hφ)

/-- The second moment of a sum of independent centred variables of variance at most `1 / 4`. -/
private theorem sum_piFinset_sq_le (t : Fin m → Finset α) (a : Fin m → α → ℝ)
    (h0 : ∀ h, ∑ x ∈ t h, a h x = 0) (h2 : ∀ h, ∑ x ∈ t h, a h x ^ 2 ≤ ((t h).card : ℝ) / 4) :
    ∑ g ∈ Fintype.piFinset t, (∑ h, a h (g h)) ^ 2 ≤
      (m : ℝ) / 4 * (Fintype.piFinset t).card := by
  calc ∑ g ∈ Fintype.piFinset t, (∑ h, a h (g h)) ^ 2
      = ∑ g ∈ Fintype.piFinset t, ∑ h, ∑ h', a h (g h) * a h' (g h') := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ h, ∑ h', ∑ g ∈ Fintype.piFinset t, a h (g h) * a h' (g h') := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ h, ∑ g ∈ Fintype.piFinset t, a h (g h) ^ 2 := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_eq_single h]
        · exact Finset.sum_congr rfl fun g _ => (sq _).symm
        · intro h' _ hne
          exact sum_piFinset_pair_eq_zero t (a h) (a h') hne.symm (h0 h)
        · intro hh
          exact absurd (mem_univ h) hh
    _ ≤ ∑ _h : Fin m, (1 : ℝ) / 4 * (Fintype.piFinset t).card := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [sum_piFinset_single t (fun x => a h x ^ 2) h]
        have hcard : ((Fintype.piFinset t).card : ℝ) =
            (t h).card * ∏ k ∈ univ.erase h, ((t k).card : ℝ) := by
          rw [Fintype.card_piFinset, Nat.cast_prod]
          exact (Finset.mul_prod_erase univ (fun k => ((t k).card : ℝ)) (mem_univ h)).symm
        have hp : (0 : ℝ) ≤ ∏ k ∈ univ.erase h, ((t k).card : ℝ) :=
          Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
        rw [hcard]
        nlinarith [mul_le_mul_of_nonneg_right (h2 h) hp]
    _ = (m : ℝ) / 4 * (Fintype.piFinset t).card := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Chebyshev's inequality for a finite set. -/
private theorem card_filter_lt_abs_mul_sq_le {β : Type*} (E : Finset β) (Z : β → ℝ) {c : ℝ}
    (hc : 0 ≤ c) [DecidablePred fun x => c < |Z x|] :
    ((E.filter fun x => c < |Z x|).card : ℝ) * c ^ 2 ≤ ∑ x ∈ E, Z x ^ 2 := by
  calc ((E.filter fun x => c < |Z x|).card : ℝ) * c ^ 2
      = ∑ _x ∈ E.filter fun x => c < |Z x|, c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ E.filter fun x => c < |Z x|, Z x ^ 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have := (Finset.mem_filter.1 hx).2
        rw [← sq_abs (Z x)]
        exact pow_le_pow_left₀ hc this.le 2
    _ ≤ ∑ x ∈ E, Z x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => sq_nonneg _

end Product

/-! ### The exponents of multidegree `d` -/

/-- The exponent with the entries `g h j`. -/
private noncomputable def toExponent (g : Fin m → ι → ℕ) : Fin m × ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p : Fin m × ι => g p.1 p.2

/-- The exponent with the entries `g h j` has the value `g h j` at `(h, j)`. -/
@[simp] private theorem toExponent_apply (g : Fin m → ι → ℕ) (h : Fin m) (j : ι) :
    toExponent g (h, j) = g h j := rfl

/-- Different families of entries give different exponents. -/
private theorem toExponent_injective :
    Function.Injective (toExponent : (Fin m → ι → ℕ) → Fin m × ι →₀ ℕ) := by
  intro g g' hgg
  funext h j
  have := congrArg (fun γ : Fin m × ι →₀ ℕ => γ (h, j)) hgg
  simpa using this

open Classical in
/-- The exponents of the monomials of multidegree `d` in the blocks of variables `X (h, j)`: the
`γ` with `∑ j, γ (h, j) = d h` for every block `h`. -/
noncomputable def multiExponents (d : Fin m → ℕ) : Finset (Fin m × ι →₀ ℕ) :=
  (Fintype.piFinset fun h => piAntidiag (univ : Finset ι) (d h)).map
    ⟨toExponent, toExponent_injective⟩

/-- An exponent `γ` has multidegree `d` exactly when `∑ j, γ (h, j) = d h` for every block `h`. -/
theorem mem_multiExponents {d : Fin m → ℕ} {γ : Fin m × ι →₀ ℕ} :
    γ ∈ multiExponents d ↔ ∀ h, ∑ j, γ (h, j) = d h := by
  classical
  simp only [multiExponents, Finset.mem_map, Fintype.mem_piFinset, mem_piAntidiag, mem_univ,
    implies_true, and_true, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨g, hg, rfl⟩ h
    simpa using hg h
  · intro hγ
    refine ⟨fun h j => γ (h, j), hγ, ?_⟩
    ext ⟨h, j⟩
    simp

/-- A polynomial is multihomogeneous of multidegree `d` when its monomials have their exponents
among those of multidegree `d`. -/
theorem isMultiHomogeneous_iff_support_subset {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin m × ι) R} {d : Fin m → ℕ} :
    IsMultiHomogeneous P d ↔ P.support ⊆ multiExponents d :=
  ⟨fun h γ hγ => mem_multiExponents.2 (h γ hγ), fun h _ hγ => mem_multiExponents.1 (h hγ)⟩

/-- The number of exponents of multidegree `d`: a product of binomial coefficients. -/
theorem card_multiExponents (d : Fin m → ℕ) :
    (multiExponents (ι := ι) d).card = ∏ h, (Fintype.card ι + d h - 1).choose (d h) := by
  classical
  rw [multiExponents, Finset.card_map, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [← map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose]

/-- If a block has at least one variable, there is an exponent of every multidegree `d`. -/
theorem multiExponents_nonempty [Nonempty ι] (d : Fin m → ℕ) :
    (multiExponents (ι := ι) d).Nonempty := by
  classical
  rw [← Finset.card_pos, card_multiExponents]
  refine Finset.prod_pos fun h _ => Nat.choose_pos ?_
  have : 0 < Fintype.card ι := Fintype.card_pos
  omega

/-- The number of exponents of multidegree `d` is at most `2 ^ ∑ h, (n + d h)`, with `n` the number
of variables of a block. -/
theorem card_multiExponents_le (d : Fin m → ℕ) :
    (multiExponents (ι := ι) d).card ≤ 2 ^ ∑ h, (Fintype.card ι + d h) := by
  rw [card_multiExponents, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun h _ => ?_
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### The count -/

/-- The second moment of the deviation of an exponent from balance in the variable `i`. -/
private theorem sum_multiExponents_sq_le (d : Fin m → ℕ) (hd : ∀ h, 0 < d h) (i : ι) :
    ∑ γ ∈ multiExponents (ι := ι) d,
        (∑ h, (γ (h, i) : ℝ) / d h - (m : ℝ) / Fintype.card ι) ^ 2 ≤
      (m : ℝ) / 4 * (multiExponents (ι := ι) d).card := by
  classical
  rw [multiExponents, Finset.sum_map, Finset.card_map]
  have key := sum_piFinset_sq_le (fun h => piAntidiag (univ : Finset ι) (d h))
    (fun h f => (f i : ℝ) / d h - 1 / Fintype.card ι)
    (fun h => (sum_sub_eq_zero_and_sum_sq_le (hd h) i).1)
    (fun h => (sum_sub_eq_zero_and_sum_sq_le (hd h) i).2)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun g _ => ?_) key
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Function.Embedding.coeFn_mk, toExponent_apply]
  ring

open Classical in
/-- **Chebyshev count.** Among the exponents of multidegree `d`, those that are not balanced up
to `ε` are at most the proportion `n / (4 ε² m)`, `n` the number of variables of a block. -/
theorem card_filter_not_isBalanced_le {ε : ℝ} (hε : 0 < ε) (d : Fin m → ℕ) (hd : ∀ h, 0 < d h) :
    (((multiExponents (ι := ι) d).filter fun γ => ¬ IsBalanced ε d γ).card : ℝ) ≤
      Fintype.card ι / (4 * ε ^ 2 * m) * (multiExponents (ι := ι) d).card := by
  set E := multiExponents (ι := ι) d with hE
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : E.filter (fun γ => ¬ IsBalanced ε d γ) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun γ _ => ?_
      simp [IsBalanced]
    simp [this]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set Z : ι → (Fin m × ι →₀ ℕ) → ℝ := fun i γ =>
    ∑ h, (γ (h, i) : ℝ) / d h - (m : ℝ) / Fintype.card ι with hZ
  have hsub : E.filter (fun γ => ¬ IsBalanced ε d γ) ⊆
      (univ : Finset ι).biUnion fun i => E.filter fun γ => ε * m < |Z i γ| := by
    intro γ hγ
    obtain ⟨hγE, hγ'⟩ := Finset.mem_filter.1 hγ
    simp only [IsBalanced, not_forall, not_le] at hγ'
    obtain ⟨i, hi⟩ := hγ'
    exact Finset.mem_biUnion.2 ⟨i, mem_univ i, Finset.mem_filter.2 ⟨hγE, hi⟩⟩
  have hone : ∀ i : ι, ((E.filter fun γ => ε * m < |Z i γ|).card : ℝ) ≤
      1 / (4 * ε ^ 2 * m) * E.card := by
    intro i
    have h1 := card_filter_lt_abs_mul_sq_le E (Z i) (c := ε * m) (by positivity)
    have h2 := sum_multiExponents_sq_le (ι := ι) d hd i
    have h3 : ((E.filter fun γ => ε * m < |Z i γ|).card : ℝ) * (ε * m) ^ 2 ≤
        (m : ℝ) / 4 * E.card := h1.trans h2
    rw [show 1 / (4 * ε ^ 2 * m) * (E.card : ℝ) = ((m : ℝ) / 4 * E.card) / (ε * m) ^ 2 by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    exact h3
  calc ((E.filter fun γ => ¬ IsBalanced ε d γ).card : ℝ)
      ≤ (((univ : Finset ι).biUnion fun i => E.filter fun γ => ε * m < |Z i γ|).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i : ι, ((E.filter fun γ => ε * m < |Z i γ|).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, 1 / (4 * ε ^ 2 * m) * (E.card : ℝ) := Finset.sum_le_sum fun i _ => hone i
    _ = Fintype.card ι / (4 * ε ^ 2 * m) * E.card := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul]
        ring

end SUnitEquation
