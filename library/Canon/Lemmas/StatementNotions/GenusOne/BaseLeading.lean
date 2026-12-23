/-
The base locus of a lattice of rank one contains the leading parts of its points.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BaseForms

/-!
# Leading parts of the points of a base locus

A derivation of the function field that acts on the homogeneous coordinates by integral weights, up
to a common factor, and on the lattice up to a factor gives a grading of the coordinates. The base
locus contains the part of lowest weight of each of its points.

## Main results

* `StatementNotions.GenusOne.eval_leading_eq_zero`: the part of highest weight of a zero of a stable
  set of polynomials is a zero.
* `StatementNotions.GenusOne.ite_mem_baseLocus`: the same for the points of the base locus.
-/

noncomputable section

open IsLocalRing MvPolynomial

namespace StatementNotions.GenusOne

/-- Let a set of polynomials be stable under the vector field of a diagonal matrix with integral
entries. The part of highest weight of a common zero is a zero of its homogeneous members. -/
theorem eval_leading_eq_zero {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CharZero k]
    {h : ι → ℤ} {J : Set (MvPolynomial ι k)}
    (hJ : ∀ f ∈ J, linearField (Matrix.diagonal fun i => (h i : k)) f ∈ J) {v : ι → k}
    (hv : ∀ f ∈ J, eval v f = 0) {m : ℤ} (hm : ∀ i, v i ≠ 0 → h i ≤ m) {f : MvPolynomial ι k}
    (hf : f ∈ J) {d : ℕ} (hd : f.IsHomogeneous d) :
    eval (fun i => if h i = m then v i else 0) f = 0 := by
  let wt (e : ι →₀ ℕ) : ℤ := ∑ i, e i * h i
  let D := linearField (Matrix.diagonal fun i => (h i : k))
  have hD (e : ι →₀ ℕ) (a : k) : D (monomial e a) = monomial e ((wt e : k) * a) := by
    have h₁ (i : ι) : monomial (e - Finsupp.single i 1) (e i : k) •
        ∑ j, Matrix.diagonal (fun i => (h i : k)) i j • (X j : MvPolynomial ι k) =
          monomial e (e i * h i : k) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne' _ hj, zero_smul])
        (by simp), Matrix.diagonal_apply_eq, smul_eq_mul, mul_smul_comm, X, monomial_mul, mul_one,
        smul_monomial, smul_eq_mul, mul_comm]
      rcases Nat.eq_zero_or_pos (e i) with h0 | h0
      · simp [h0]
      · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0)]
    change mkDerivation k _ (monomial e a) = _
    rw [mkDerivation_monomial, Finsupp.sum_fintype _ _ (by simp)]
    simp only [h₁, ← map_sum, smul_monomial, smul_eq_mul, wt]
    push_cast
    rw [mul_comm]
  have hDn (n : ℕ) : D^[n] f = ∑ e ∈ f.support, monomial e ((wt e : k) ^ n * coeff e f) := by
    induction n with
    | zero => simp [← f.as_sum]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [hD, pow_succ', mul_assoc]
  have hJn (n : ℕ) : D^[n] f ∈ J := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hJ _ ih
  have hP (P : Polynomial k) :
      ∑ e ∈ f.support, P.eval (wt e : k) * (coeff e f * ∏ i, v i ^ e i) = 0 := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [Polynomial.eval_add, add_mul, Finset.sum_add_distrib, hP, hQ, add_zero]
    | monomial n a =>
      have h₁ := hv _ (hJn n)
      rw [hDn, map_sum] at h₁
      have h₂ := congrArg (a * ·) h₁
      simp only [Finset.mul_sum, mul_zero, eval_monomial,
        Finsupp.prod_fintype _ _ fun i => pow_zero _] at h₂
      rw [← h₂]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Polynomial.eval_monomial]
      ring
  obtain ⟨P, hP₁, hP₀⟩ : ∃ P : Polynomial k, P.eval ((d * m : ℤ) : k) ≠ 0 ∧
      ∀ e ∈ f.support, wt e ≠ d * m → P.eval (wt e : k) = 0 := by
    classical
    refine ⟨∏ c ∈ (f.support.image wt).erase (d * m), (Polynomial.X - Polynomial.C (c : k)), ?_, ?_⟩
    · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro c hc
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact Int.cast_injective.ne (Finset.ne_of_mem_erase hc).symm
    · intro e he hne
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Finset.mem_image_of_mem _ he⟩) (by simp)
  refine (mul_eq_zero.1 ((?_ : _ = _).trans (hP P))).resolve_left hP₁
  rw [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hde : ∑ i, e i = d := (Finsupp.sum_fintype e (fun _ n => n) fun _ => rfl).symm.trans
    (hd.degree_eq_sum_deg_support he).symm
  by_cases hev : ∃ i, e i ≠ 0 ∧ v i = 0
  · obtain ⟨i, hi, hvi⟩ := hev
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvi, hi]),
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hvi, hi])]
    simp
  push Not at hev
  have hle (i : ι) : (e i : ℤ) * h i ≤ e i * m := by
    rcases eq_or_ne (e i) 0 with h0 | h0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hm i (hev i h0)) (by positivity)
  have hdm : (d : ℤ) * m = ∑ i, e i * m := by
    rw [← hde, Nat.cast_sum, Finset.sum_mul]
  by_cases hwt : wt e = d * m
  · have heq (i : ι) : (e i : ℤ) * h i = e i * m :=
      (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 (hwt.trans hdm) i (Finset.mem_univ i)
    rw [hwt]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (e i) 0 with h0 | h0
    · simp [h0]
    · rw [if_pos (mul_left_cancel₀ (Nat.cast_ne_zero.2 h0) (heq i))]
  · obtain ⟨i, hi⟩ : ∃ i, (e i : ℤ) * h i ≠ e i * m := by
      by_contra! hc
      exact hwt ((Finset.sum_congr rfl fun i _ => hc i).trans hdm.symm)
    have h0 : e i ≠ 0 := fun h0 => hi (by simp [h0])
    rw [hP₀ e he hwt, Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [if_neg fun h => hi (by rw [h]), zero_pow h0])]
    simp

/-- **The base locus contains the leading parts of its points**: if a derivation of the function
field acts on the coordinate `x j` by the weight `w j`, up to a common factor, and on the lattice
`D` up to a factor, the part of lowest weight of a point of the base locus lies in it. -/
theorem ite_mem_baseLocus {R k K ι : Type*} [CommRing R] [Field k] [Field K] [Algebra R K]
    [Algebra k K] [IsLocalRing R] [Algebra k R] [IsScalarTower k R K] [CharZero k] [Finite ι]
    {x : ι → K} {D : Submodule R K} (ξ : Derivation k K K)
    (hR : ∀ r : R, ∃ r' : R, ξ (algebraMap R K r) = algebraMap R K r')
    (hR' : ∀ r ∈ maximalIdeal R, ∃ r' ∈ maximalIdeal R,
      ξ (algebraMap R K r) = algebraMap R K r') {w : ι → ℤ} {θ η : K}
    (hx : ∀ j, ξ (x j) = w j • x j + θ * x j) (hD : ∀ d ∈ D, ξ d + η * d ∈ D) {v : ι → k}
    (hv : v ∈ baseLocus R k x D) {a : ℤ} (ha : ∀ j, w j < a → v j = 0) :
    (fun j => if w j = a then v j else 0) ∈ baseLocus R k x D := by
  classical
  cases nonempty_fintype ι
  intro n f hf hfx
  have h := eval_leading_eq_zero (h := fun j => -w j) (m := -a) (v := v) (f := f) (d := n)
    (J := {f | f.IsHomogeneous n ∧ aeval x f ∈
      traceForms R x D n ⊔ maximalIdeal R • Submodule.span R (Set.range x) ^ n})
    (fun f hf => ⟨isHomogeneous_linearField _ hf.1,
      aeval_linearField_mem (-ξ) (θ := -θ) (η := -η) (fun r => ?_) (fun r hr => ?_) (fun j => ?_)
        (fun d hd => ?_) hf.1 hf.2⟩)
    (fun f hf => hv n f hf.1 hf.2) (fun j hj => ?_) ⟨hf, hfx⟩ hf
  · simpa only [neg_inj] using h
  · obtain ⟨r', hr'⟩ := hR r
    exact ⟨-r', by simp [hr']⟩
  · obtain ⟨r', h, hr'⟩ := hR' r hr
    exact ⟨-r', neg_mem h, by simp [hr']⟩
  · rw [Derivation.neg_apply, hx, Finset.sum_eq_single j
      (fun l _ hl => by rw [Matrix.diagonal_apply_ne' _ hl, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq, Int.cast_smul_eq_zsmul, neg_smul, neg_mul, neg_add]
  · have := neg_mem (hD d hd)
    simpa [add_comm] using this
  · by_contra hlt
    exact hj (ha j (by omega))

end StatementNotions.GenusOne
