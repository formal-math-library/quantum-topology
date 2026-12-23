/-
The expansion of skew Jacobi–Trudi determinants in Schur functions.
-/
import Canon.Lemmas.SymmetricFunction.MonotoneWords
import Canon.Lemmas.SymmetricFunction.SchurIndependent
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Skew Jacobi–Trudi determinants and Littlewood–Richardson coefficients

For a sequence `h` with `h 0 = 1` in a commutative ring and `n` variables `y`, the homogeneous
polynomials `∑ (∏ h (e i)) y ^ e` and `∑ det (h (α i - i + j)) s_α(y)` agree: multiplied by the
alternant of `(n - 1 - i)` both have the same coefficients.  Reading the coefficient at the
exponents of an alternant gives the expansion of a skew Jacobi–Trudi determinant in Schur
functions, with the structure constants of the product as coefficients.

## Main results

* `TopologicalVertex.completePoly_eq_cauchyPoly`: the identity of Cauchy, degree by degree.
* `TopologicalVertex.card_add_card_eq_of_coeff_ne_zero`: the degrees of the structure constants.
* `TopologicalVertex.det_complete_skew_eq_finsum`: the expansion of a skew determinant.
-/

noncomputable section

open Finset MvPolynomial JacobiTrudi

namespace TopologicalVertex

variable {C : Type*} [CommRing C] {n : ℕ}

/-- The exponents `b i + (n - 1 - i)` of a row of an alternant. -/
def betaSeq (b : Fin n → ℕ) : Fin n → ℕ := fun i => b i + (n - 1 - (i : ℕ))

/-- The alternant `det (y j ^ (b i + n - 1 - i))` in the variables `y`. -/
def alternantPoly (C : Type*) [CommRing C] (b : Fin n → ℕ) : MvPolynomial (Fin n) C :=
  Matrix.det (Matrix.of fun i j : Fin n => X j ^ betaSeq b i)

/-- The Schur polynomial of a sequence in the variables `y`, as a determinant of complete
functions. -/
def schurPoly (C : Type*) [CommRing C] (α : Fin n → ℕ) : MvPolynomial (Fin n) C :=
  jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) C)) α

/-- The decreasing sequences of length `n` with a given sum. -/
def antitoneSeqs (n d : ℕ) : Finset (Fin n → ℕ) :=
  (piAntidiag (univ : Finset (Fin n)) d).filter fun α => ∀ i j : Fin n, i ≤ j → α j ≤ α i

/-- Membership in the decreasing sequences with a given sum. -/
theorem mem_antitoneSeqs {d : ℕ} {α : Fin n → ℕ} :
    α ∈ antitoneSeqs n d ↔ Antitone α ∧ ∑ i, α i = d := by
  simp [antitoneSeqs, Antitone, and_comm]

/-- The homogeneous polynomial with the coefficient `∏ h (e i)` at the exponents `e`. -/
def completePoly (h : ℕ → C) (n d : ℕ) : MvPolynomial (Fin n) C :=
  ∑ e ∈ piAntidiag (univ : Finset (Fin n)) d,
    monomial (Finsupp.equivFunOnFinite.symm e) (∏ i, h (e i))

/-- The sum of the products of Jacobi–Trudi determinants and Schur polynomials. -/
def cauchyPoly (h : ℕ → C) (n d : ℕ) : MvPolynomial (Fin n) C :=
  ∑ α ∈ antitoneSeqs n d, MvPolynomial.C (jtDet h α) * schurPoly C α

/-- The exponents of an alternant of a decreasing sequence decrease strictly. -/
theorem strictAnti_betaSeq {a : Fin n → ℕ} (ha : Antitone a) : StrictAnti (betaSeq a) := by
  intro i j hij
  have h1 := ha hij.le
  have h2 : (i : ℕ) < j := hij
  have := j.isLt
  simp only [betaSeq]
  omega

/-- A strictly decreasing sequence is the sequence of exponents of a decreasing one. -/
theorem exists_betaSeq_eq {g : Fin n → ℕ} (hg : StrictAnti g) :
    ∃ a : Fin n → ℕ, Antitone a ∧ betaSeq a = g := by
  have hlow : ∀ k : ℕ, ∀ i j : Fin n, (i : ℕ) + k = j → g j + k ≤ g i := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      obtain rfl : i = j := Fin.ext (by omega)
      omega
    | succ k ih =>
      intro i j hij
      have hj := j.isLt
      have h1 := ih i ⟨(i : ℕ) + k, by omega⟩ rfl
      have h2 := hg (show (⟨(i : ℕ) + k, by omega⟩ : Fin n) < j by simp [Fin.lt_def]; omega)
      omega
  have hge : ∀ i : Fin n, n - 1 - (i : ℕ) ≤ g i := fun i => by
    have hi := i.isLt
    have := hlow (n - 1 - (i : ℕ)) i ⟨n - 1, by omega⟩ (by simp only; omega)
    omega
  refine ⟨fun i => g i - (n - 1 - (i : ℕ)), fun i j hij => ?_, funext fun i => ?_⟩
  · have hij' : (i : ℕ) ≤ j := hij
    have := hlow ((j : ℕ) - i) i j (by omega)
    have := j.isLt
    simp only
    omega
  · have := hge i
    simp only [betaSeq]
    omega

/-- An alternant is the signed sum of the monomials with the permuted exponents. -/
theorem alternantPoly_eq_sum (b : Fin n → ℕ) :
    alternantPoly C b = ∑ σ : Equiv.Perm (Fin n), MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : C) *
      monomial (Finsupp.equivFunOnFinite.symm (betaSeq b ∘ σ)) 1 := by
  rw [alternantPoly, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [map_intCast, monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _]
  rfl

/-- The coefficients of an alternant. -/
theorem coeff_alternantPoly (b f : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm f) (alternantPoly C b) =
      ∑ σ : Equiv.Perm (Fin n),
        if betaSeq b ∘ σ = f then ((Equiv.Perm.sign σ : ℤ) : C) else 0 := by
  rw [alternantPoly_eq_sum, coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [coeff_C_mul, coeff_monomial]
  by_cases h : betaSeq b ∘ σ = f
  · rw [if_pos (by rw [h]), if_pos h, mul_one]
  · rw [if_neg (fun e => h (Finsupp.equivFunOnFinite.symm.injective e)), if_neg h, mul_zero]

/-- Permuting the exponents changes a coefficient of an alternant by the sign. -/
theorem coeff_alternantPoly_comp (b g : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) :
    coeff (Finsupp.equivFunOnFinite.symm (g ∘ τ)) (alternantPoly C b) =
      ((Equiv.Perm.sign τ : ℤ) : C) *
        coeff (Finsupp.equivFunOnFinite.symm g) (alternantPoly C b) := by
  rw [coeff_alternantPoly, coeff_alternantPoly, mul_sum, ← Equiv.sum_comp (Equiv.mulRight τ)]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_mulRight]
  by_cases h : betaSeq b ∘ σ = g
  · rw [if_pos h, if_pos (by rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h]), map_mul]
    push_cast
    ring
  · rw [if_neg h, if_neg, mul_zero]
    intro e
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc] at e
    exact h (τ.surjective.injective_comp_right e)

/-- The coefficient of an alternant of a decreasing sequence at decreasing exponents. -/
theorem coeff_alternantPoly_betaSeq {a b : Fin n → ℕ} (ha : Antitone a) (hb : Antitone b) :
    coeff (Finsupp.equivFunOnFinite.symm (betaSeq a)) (alternantPoly C b) =
      if b = a then 1 else 0 := by
  have key : ∀ σ : Equiv.Perm (Fin n), betaSeq b ∘ σ = betaSeq a → σ = 1 := by
    intro σ hσ
    have hmono : StrictMono σ := fun i j hij => by
      have h1 := strictAnti_betaSeq ha hij
      rw [← hσ] at h1
      exact (strictAnti_betaSeq hb).lt_iff_gt.1 h1
    have := Subsingleton.elim (hmono.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl (Fin n))
    exact Equiv.ext fun i => congrArg (fun e : Fin n ≃o Fin n => e i) this
  rw [coeff_alternantPoly, Fintype.sum_eq_single 1 fun σ hσ => if_neg fun e => hσ (key σ e)]
  by_cases h : b = a
  · rw [if_pos h, if_pos (by rw [h]; rfl)]
    simp
  · rw [if_neg h, if_neg]
    intro e
    refine h (funext fun i => ?_)
    have h1 : betaSeq b i = betaSeq a i := congrFun e i
    simp only [betaSeq] at h1
    omega

/-- An alternant has no monomial with two equal exponents. -/
theorem coeff_alternantPoly_eq_zero {b f : Fin n → ℕ} (hb : Antitone b)
    (hf : ¬ Function.Injective f) :
    coeff (Finsupp.equivFunOnFinite.symm f) (alternantPoly C b) = 0 := by
  rw [coeff_alternantPoly]
  refine Finset.sum_eq_zero fun σ _ => if_neg fun e => hf ?_
  rw [← e]
  exact (strictAnti_betaSeq hb).injective.comp σ.injective

/-- An alternant is homogeneous. -/
theorem isHomogeneous_alternantPoly (b : Fin n → ℕ) :
    (alternantPoly C b).IsHomogeneous (∑ i, betaSeq b i) := by
  rw [alternantPoly_eq_sum]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [C_mul_monomial]
  refine isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum]
  simpa using Equiv.sum_comp σ (betaSeq b)

/-- The alternant of the staircase does not vanish. -/
theorem alternantPoly_zero_ne_zero [Nontrivial C] :
    alternantPoly C (fun _ : Fin n => 0) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff (Finsupp.equivFunOnFinite.symm (betaSeq fun _ : Fin n => 0))) h
  rw [coeff_alternantPoly_betaSeq antitone_const antitone_const, if_pos rfl, coeff_zero] at h1
  exact one_ne_zero h1

/-- The bialternant formula for the Schur polynomials. -/
theorem schurPoly_mul_alternantPoly (α : Fin n → ℕ) :
    schurPoly C α * alternantPoly C (fun _ => 0) = alternantPoly C α := by
  have h := jtDet_completeHom_mul_alternant (X : Fin n → MvPolynomial (Fin n) C) α
  simpa [schurPoly, alternantPoly, betaSeq] using h

/-- The complete functions of the variables are homogeneous. -/
theorem isHomogeneous_completeHom (k : ℕ) :
    (completeHom (X : Fin n → MvPolynomial (Fin n) C) k).IsHomogeneous k := by
  classical
  rw [completeHom_eq_sum_monotone]
  refine IsHomogeneous.sum _ _ _ fun f _ => ?_
  have h := IsHomogeneous.prod univ (fun i : Fin k => (X (f i) : MvPolynomial (Fin n) C))
    (fun _ => 1) fun i _ => isHomogeneous_X _ _
  simpa using h

/-- A Schur polynomial is homogeneous of the size of its sequence. -/
theorem isHomogeneous_schurPoly (α : Fin n → ℕ) :
    (schurPoly C α).IsHomogeneous (∑ i, α i) := by
  classical
  rw [schurPoly, jtDet, Matrix.det_apply']
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C (R := C)) (Equiv.Perm.sign σ : ℤ)]
  refine IsHomogeneous.C_mul ?_ _
  by_cases hneg : ∃ i : Fin n, (α (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ) < 0
  · obtain ⟨i, hi⟩ := hneg
    rw [prod_eq_zero (mem_univ i)]
    · exact isHomogeneous_zero _ _ _
    · rw [Matrix.of_apply, extend_of_neg _ hi]
  · push Not at hneg
    have h1 := IsHomogeneous.prod univ
      (fun i : Fin n => completeHom (X : Fin n → MvPolynomial (Fin n) C)
        ((α (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)).toNat)
      (fun i => ((α (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)).toNat)
      fun i _ => isHomogeneous_completeHom _
    have h2 : ∑ i, ((α (σ i) : ℤ) - (σ i : ℕ) + (i : ℕ)).toNat = ∑ i, α i := by
      zify
      rw [sum_congr rfl fun i _ => Int.toNat_of_nonneg (hneg i), sum_add_distrib, sum_sub_distrib,
        Equiv.sum_comp σ fun i => (α i : ℤ), Equiv.sum_comp σ fun i => ((i : ℕ) : ℤ)]
      ring
    rw [h2] at h1
    simpa [extend, hneg] using h1

/-- The coefficients of the polynomial of products of complete functions. -/
theorem coeff_completePoly (h : ℕ → C) (d : ℕ) (e : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm e) (completePoly h n d) =
      if ∑ i, e i = d then ∏ i, h (e i) else 0 := by
  classical
  rw [completePoly, coeff_sum]
  simp only [coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq',
    mem_piAntidiag, mem_univ, implies_true, and_true]

/-- **The coefficients of an alternant times the products of complete functions** are
determinants of complete functions. -/
theorem coeff_alternantPoly_mul_completePoly (h : ℕ → C) (b f : Fin n → ℕ) (d : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm f) (alternantPoly C b * completePoly h n d) =
      if ∑ i, f i = d + ∑ i, betaSeq b i then
        Matrix.det (Matrix.of fun i j : Fin n => extend h ((f i : ℤ) - betaSeq b j))
      else 0 := by
  classical
  rw [alternantPoly_eq_sum, sum_mul, coeff_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      coeff (Finsupp.equivFunOnFinite.symm f) (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : C) *
        monomial (Finsupp.equivFunOnFinite.symm (betaSeq b ∘ σ)) 1 * completePoly h n d) =
      ((Equiv.Perm.sign σ : ℤ) : C) *
        if ∑ i, f i = d + ∑ i, betaSeq b i then
          ∏ i, extend h ((f i : ℤ) - betaSeq b (σ i)) else 0 := by
    intro σ
    rw [mul_assoc, coeff_C_mul, coeff_monomial_mul']
    congr 1
    by_cases hle : ∀ i, betaSeq b (σ i) ≤ f i
    · rw [if_pos (show Finsupp.equivFunOnFinite.symm (betaSeq b ∘ σ) ≤
        Finsupp.equivFunOnFinite.symm f from hle), one_mul]
      have he : Finsupp.equivFunOnFinite.symm f - Finsupp.equivFunOnFinite.symm (betaSeq b ∘ σ) =
          Finsupp.equivFunOnFinite.symm (fun i => f i - betaSeq b (σ i)) := by
        ext i
        rfl
      rw [he, coeff_completePoly]
      refine if_congr ?_ (prod_congr rfl fun i _ => ?_) rfl
      · rw [← Equiv.sum_comp σ (betaSeq b)]
        zify
        rw [sum_congr rfl fun i _ => Nat.cast_sub (hle i), sum_sub_distrib]
        omega
      · rw [← Nat.cast_sub (hle i), extend_natCast]
    · rw [if_neg (show ¬ Finsupp.equivFunOnFinite.symm (betaSeq b ∘ σ) ≤
        Finsupp.equivFunOnFinite.symm f from fun hc => hle hc)]
      push Not at hle
      obtain ⟨i, hi⟩ := hle
      rw [prod_eq_zero (mem_univ i) (extend_of_neg _ (by omega)), ite_self]
  rw [sum_congr rfl fun σ _ => hterm σ]
  split_ifs
  · rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply, Matrix.of_apply]
  · simp

/-- A Jacobi–Trudi determinant through the exponents of alternants. -/
theorem det_extend_betaSeq (h : ℕ → C) (a b : Fin n → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n => extend h ((betaSeq a i : ℤ) - betaSeq b j)) =
      Matrix.det (Matrix.of fun i j : Fin n =>
        extend h ((a i : ℤ) - b j - (i : ℕ) + (j : ℕ))) := by
  congr 1
  ext i j
  have := i.isLt
  have := j.isLt
  simp only [Matrix.of_apply, betaSeq]
  congr 1
  omega

/-- Both sides of the identity of Cauchy agree after multiplication by the alternant. -/
theorem alternantPoly_mul_completePoly (h : ℕ → C) (d : ℕ) :
    alternantPoly C (fun _ : Fin n => 0) * completePoly h n d =
      alternantPoly C (fun _ : Fin n => 0) * cauchyPoly h n d := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  obtain ⟨f, rfl⟩ : ∃ f : Fin n → ℕ, Finsupp.equivFunOnFinite.symm f = e :=
    ⟨e, Finsupp.equivFunOnFinite.symm_apply_apply e⟩
  rw [coeff_alternantPoly_mul_completePoly, cauchyPoly, mul_sum, coeff_sum]
  have hR : ∀ α : Fin n → ℕ, coeff (Finsupp.equivFunOnFinite.symm f)
      (alternantPoly C (fun _ => 0) * (MvPolynomial.C (jtDet h α) * schurPoly C α)) =
      jtDet h α * coeff (Finsupp.equivFunOnFinite.symm f) (alternantPoly C α) := by
    intro α
    rw [mul_left_comm, coeff_C_mul, mul_comm (alternantPoly C _), schurPoly_mul_alternantPoly]
  simp only [hR]
  by_cases hf : Function.Injective f
  · obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), StrictAnti (f ∘ τ) := by
      have hm : StrictMono (f ∘ Tuple.sort f) :=
        (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
      exact ⟨Tuple.sort f * Fin.revPerm, fun i j hij => hm (Fin.rev_lt_rev.2 hij)⟩
    obtain ⟨a, ha, hag⟩ := exists_betaSeq_eq hτ
    have hfa : f = betaSeq a ∘ (τ⁻¹ : Equiv.Perm (Fin n)) := by
      rw [hag, Function.comp_assoc, Equiv.Perm.inv_def, Equiv.self_comp_symm, Function.comp_id]
    have hsum : ∑ i, f i = ∑ i, betaSeq a i := by
      rw [hfa]
      exact Equiv.sum_comp _ (betaSeq a)
    have hR2 : ∀ α ∈ antitoneSeqs n d,
        jtDet h α * coeff (Finsupp.equivFunOnFinite.symm f) (alternantPoly C α) =
          if α = a then ((Equiv.Perm.sign τ⁻¹ : ℤ) : C) * jtDet h a else 0 := by
      intro α hα
      rw [hfa, coeff_alternantPoly_comp, coeff_alternantPoly_betaSeq ha (mem_antitoneSeqs.1 hα).1]
      split_ifs with h1
      · subst h1
        ring
      · ring
    rw [sum_congr rfl hR2, sum_ite_eq']
    refine if_congr ?_ ?_ rfl
    · rw [mem_antitoneSeqs, hsum]
      simp only [betaSeq, sum_add_distrib, ha, true_and, zero_add]
      omega
    · rw [hfa, show (Matrix.of fun i j : Fin n =>
          extend h (((betaSeq a ∘ (τ⁻¹ : Equiv.Perm (Fin n))) i : ℤ) -
            betaSeq (fun _ : Fin n => 0) j)) =
        (Matrix.of fun i j : Fin n =>
          extend h ((betaSeq a i : ℤ) - betaSeq (fun _ : Fin n => 0) j)).submatrix
            (τ⁻¹ : Equiv.Perm (Fin n)) id from rfl,
        Matrix.det_permute, det_extend_betaSeq, jtDet]
      simp
  · have hz : ∑ α ∈ antitoneSeqs n d,
        jtDet h α * coeff (Finsupp.equivFunOnFinite.symm f) (alternantPoly C α) = 0 :=
      Finset.sum_eq_zero fun α hα => by
        rw [coeff_alternantPoly_eq_zero (mem_antitoneSeqs.1 hα).1 hf, mul_zero]
    rw [hz]
    split_ifs
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hf
      exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [hij])
    · rfl

/-- Ring homomorphisms carry Schur polynomials to Schur polynomials. -/
theorem map_schurPoly {D : Type*} [CommRing D] (φ : C →+* D) (α : Fin n → ℕ) :
    MvPolynomial.map φ (schurPoly C α) = schurPoly D α := by
  rw [schurPoly, map_jtDet, schurPoly]
  congr 1
  funext k
  rw [map_completeHom]
  congr 1
  funext a
  exact map_X _ _

/-- **The identity of Cauchy, degree by degree.** -/
theorem completePoly_eq_cauchyPoly (h : ℕ → C) (h0 : h 0 = 1) (d : ℕ) :
    completePoly h n d = cauchyPoly h n d := by
  let φ : MvPolynomial ℕ ℤ →+* C := eval₂Hom (Int.castRingHom C) fun m => h (m + 1)
  let g : ℕ → MvPolynomial ℕ ℤ := fun k => SymmetricFunction.complete ℤ k
  have hg : (fun k => φ (g k)) = h := funext fun k => by
    cases k with
    | zero => simp [g, SymmetricFunction.complete, h0]
    | succ k =>
      simp only [g, φ, SymmetricFunction.complete]
      rw [if_neg (by omega), if_neg (by omega)]
      simp
  have hu : completePoly g n d = cauchyPoly g n d :=
    mul_left_cancel₀ alternantPoly_zero_ne_zero (alternantPoly_mul_completePoly g d)
  have h1 := congrArg (MvPolynomial.map φ) hu
  have hc : MvPolynomial.map φ (completePoly g n d) = completePoly h n d := by
    simp only [completePoly, map_sum, map_monomial, map_prod, congrFun hg]
  have hj : MvPolynomial.map φ (cauchyPoly g n d) = cauchyPoly h n d := by
    simp only [cauchyPoly, map_sum, map_mul, map_C, map_schurPoly]
    exact sum_congr rfl fun α _ => by rw [map_jtDet φ, hg]
  rwa [hc, hj] at h1

/-- **The expansion of a skew Jacobi–Trudi determinant.**  The coefficient of a determinant is
the coefficient of the product of an alternant and a Schur polynomial. -/
theorem det_extend_skew_eq_sum (h : ℕ → C) (h0 : h 0 = 1) (a b : Fin n → ℕ) :
    Matrix.det (Matrix.of fun i j : Fin n =>
        extend h ((a i : ℤ) - b j - (i : ℕ) + (j : ℕ))) =
      ∑ α ∈ antitoneSeqs n (∑ i, a i - ∑ i, b i),
        coeff (Finsupp.equivFunOnFinite.symm (betaSeq a)) (alternantPoly C b * schurPoly C α) *
          jtDet h α := by
  classical
  have h1 := coeff_alternantPoly_mul_completePoly h b (betaSeq a) (∑ i, a i - ∑ i, b i)
  rw [completePoly_eq_cauchyPoly h h0, cauchyPoly, mul_sum, coeff_sum, det_extend_betaSeq] at h1
  rw [sum_congr rfl fun α _ => by rw [mul_left_comm, coeff_C_mul, mul_comm]] at h1
  rw [h1]
  rcases le_or_gt (∑ i, b i) (∑ i, a i) with hle | hlt
  · rw [if_pos]
    simp only [betaSeq, sum_add_distrib]
    omega
  · rw [if_neg (by simp only [betaSeq, sum_add_distrib]; omega), Matrix.det_apply']
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (a (σ i) : ℤ) - b i - (σ i : ℕ) + (i : ℕ) < 0 := by
      by_contra hall
      push Not at hall
      have h2 := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ univ) => hall i
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
        Equiv.sum_comp σ fun i => (a i : ℤ), Equiv.sum_comp σ fun i => ((i : ℕ) : ℤ),
        ← Nat.cast_sum, ← Nat.cast_sum] at h2
      omega
    rw [prod_eq_zero (mem_univ i) (extend_of_neg _ hi), mul_zero]

/-- Every decreasing sequence is the sequence of the rows of a Young diagram. -/
theorem exists_diagram_rowLen {a : Fin n → ℕ} (ha : Antitone a) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ n ∧ ∀ i : Fin n, μ.rowLen i = a i := by
  classical
  let μ : YoungDiagram :=
    ⟨((range n) ×ˢ (range (∑ i, a i))).filter fun c => ∃ h : c.1 < n, c.2 < a ⟨c.1, h⟩, by
      intro x y hyx hx
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      have hy1 : y.1 ≤ x.1 := hyx.1
      have hy2 : y.2 ≤ x.2 := hyx.2
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have := ha (show (⟨y.1, by omega⟩ : Fin n) ≤ ⟨x.1, h3⟩ from hy1)
      omega⟩
  have hmem : ∀ (i j : ℕ), (i, j) ∈ μ ↔ ∃ h : i < n, j < a ⟨i, h⟩ := by
    intro i j
    rw [← YoungDiagram.mem_cells]
    simp only [μ, mem_filter, mem_product, mem_range]
    refine ⟨fun h => h.2, fun h => ⟨⟨h.1, ?_⟩, h⟩⟩
    exact lt_of_lt_of_le h.2 (single_le_sum (fun i _ => Nat.zero_le (a i)) (mem_univ _))
  refine ⟨μ, ?_, fun i => ?_⟩
  · by_contra hlt
    obtain ⟨h, -⟩ := (hmem n 0).1 (YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hlt))
    exact lt_irrefl n h
  · refine eq_of_forall_lt_iff fun j => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, hmem]
    exact ⟨fun ⟨_, hj⟩ => hj, fun hj => ⟨i.isLt, hj⟩⟩

/-- A diagram with at most `n` rows is determined by them. -/
theorem rowLen_injOn {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (h : ∀ i : Fin n, μ.rowLen i = ν.rowLen i) : μ = ν := by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [show μ.rowLen i = ν.rowLen i from h ⟨i, hi⟩]
  · rw [rowLen_eq_zero_of_colLen_le μ (hμ.trans hi), rowLen_eq_zero_of_colLen_le ν (hν.trans hi)]

variable {R : Type*} [CommRing R]

/-- The complete function at an integer, as the extension of the sequence of the complete
functions. -/
theorem complete_eq_extend (p : ℤ) :
    SymmetricFunction.complete R p = extend (fun k : ℕ => SymmetricFunction.complete R k) p := by
  by_cases hp : 0 ≤ p
  · rw [extend, if_pos hp, Int.toNat_of_nonneg hp]
  · rw [extend, if_neg hp, SymmetricFunction.complete, if_pos (not_le.1 hp)]

/-- A Schur function as a determinant with `n` rows. -/
theorem schur_eq_jtDet (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    SymmetricFunction.schur R μ =
      jtDet (fun k : ℕ => SymmetricFunction.complete R k) fun i : Fin n => μ.rowLen i := by
  refine map_schur (RingHom.id _) ?_ (fun m => ?_) μ hμ
  · simp [SymmetricFunction.complete]
  · rw [RingHom.id_apply, SymmetricFunction.complete, if_neg (by omega), if_neg (by omega)]
    simp

variable (R) in
/-- The substitution of `n` variables in the symmetric functions. -/
def toVariables (n : ℕ) : MvPolynomial ℕ R →+* MvPolynomial (Fin n) R :=
  eval₂Hom MvPolynomial.C fun m => completeHom (X : Fin n → MvPolynomial (Fin n) R) (m + 1)

/-- A Schur function in `n` variables is a Schur polynomial. -/
theorem toVariables_schur (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    toVariables R n (SymmetricFunction.schur R μ) = schurPoly R fun i : Fin n => μ.rowLen i :=
  map_schur _ (completeHom_zero _) (fun m => eval₂Hom_X' _ _ m) μ hμ

/-- The coefficients of a combination of Schur functions, read off in `n` variables. -/
theorem coeff_toVariables_sum_mul_alternantPoly (c : YoungDiagram →₀ R) (a : YoungDiagram)
    (ha : a.colLen 0 ≤ n) :
    coeff (Finsupp.equivFunOnFinite.symm (betaSeq fun i : Fin n => a.rowLen i))
      (toVariables R n (c.sum fun μ r => r • SymmetricFunction.schur R μ) *
        alternantPoly R (fun _ => 0)) = c a := by
  classical
  have hmono : ∀ μ : YoungDiagram, Antitone fun i : Fin n => μ.rowLen i :=
    fun μ i j hij => μ.rowLen_anti _ _ hij
  have hterm : ∀ μ : YoungDiagram,
      coeff (Finsupp.equivFunOnFinite.symm (betaSeq fun i : Fin n => a.rowLen i))
        (toVariables R n (c μ • SymmetricFunction.schur R μ) * alternantPoly R (fun _ => 0)) =
      if μ = a then c μ else 0 := by
    intro μ
    rw [smul_eq_C_mul, map_mul, toVariables, eval₂Hom_C, ← toVariables, mul_assoc, coeff_C_mul]
    by_cases hμ : μ.colLen 0 ≤ n
    · rw [toVariables_schur μ hμ, schurPoly_mul_alternantPoly,
        coeff_alternantPoly_betaSeq (hmono a) (hmono μ)]
      by_cases h : μ = a
      · rw [if_pos (by rw [h]), if_pos h, mul_one]
      · rw [if_neg fun e => h (rowLen_injOn hμ ha fun i => congrFun e i), if_neg h, mul_zero]
    · rw [map_schur_completeHom_eq_zero (toVariables R n) _ (fun m => eval₂Hom_X' _ _ m) μ
        (not_le.1 hμ), zero_mul, coeff_zero, mul_zero, if_neg]
      rintro rfl
      exact hμ ha
  rw [Finsupp.sum, map_sum, sum_mul, coeff_sum, sum_congr rfl fun μ _ => hterm μ, sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

/-- The structure constants of the product, as coefficients of polynomials in `n` variables. -/
theorem coeff_eq_of_schur_mul (a b α : YoungDiagram) (ha : a.colLen 0 ≤ n) (hb : b.colLen 0 ≤ n)
    (c : YoungDiagram →₀ R)
    (hc : SymmetricFunction.schur R b * SymmetricFunction.schur R α =
      c.sum fun μ r => r • SymmetricFunction.schur R μ) :
    c a = coeff (Finsupp.equivFunOnFinite.symm (betaSeq fun i : Fin n => a.rowLen i))
      (alternantPoly R (fun i : Fin n => b.rowLen i) *
        toVariables R n (SymmetricFunction.schur R α)) := by
  rw [← coeff_toVariables_sum_mul_alternantPoly c a ha, ← hc, map_mul, mul_right_comm,
    toVariables_schur b hb, schurPoly_mul_alternantPoly]

/-- The structure constants vanish unless the sizes add up. -/
theorem card_add_card_eq_of_coeff_ne_zero (a b α : YoungDiagram) (c : YoungDiagram →₀ R)
    (hc : SymmetricFunction.schur R b * SymmetricFunction.schur R α =
      c.sum fun μ r => r • SymmetricFunction.schur R μ) (h : c a ≠ 0) :
    b.card + α.card = a.card := by
  classical
  set n := max (a.colLen 0) (b.colLen 0)
  have ha : a.colLen 0 ≤ n := le_max_left _ _
  have hb : b.colLen 0 ≤ n := le_max_right _ _
  rw [coeff_eq_of_schur_mul a b α ha hb c hc] at h
  by_cases hn : α.colLen 0 ≤ n
  · rw [toVariables_schur α hn] at h
    by_contra hne
    refine h (IsHomogeneous.coeff_eq_zero
      ((isHomogeneous_alternantPoly _).mul (isHomogeneous_schurPoly _)) fun e => hne ?_)
    rw [Finsupp.degree_eq_sum] at e
    simp only [Finsupp.coe_equivFunOnFinite_symm, betaSeq, sum_add_distrib] at e
    rw [← YoungDiagram.sum_rowLen ha, ← YoungDiagram.sum_rowLen hb, ← YoungDiagram.sum_rowLen hn,
      ← Fin.sum_univ_eq_sum_range (fun i => a.rowLen i) n,
      ← Fin.sum_univ_eq_sum_range (fun i => b.rowLen i) n,
      ← Fin.sum_univ_eq_sum_range (fun i => α.rowLen i) n]
    omega
  · rw [map_schur_completeHom_eq_zero (toVariables R n) _ (fun m => eval₂Hom_X' _ _ m) α
      (not_le.1 hn), mul_zero, coeff_zero] at h
    exact absurd rfl h

/-- **A skew Jacobi–Trudi determinant is the combination of the Schur functions with the
structure constants of the product as coefficients.** -/
theorem det_complete_skew_eq_finsum (a b : YoungDiagram) (ha : a.colLen 0 ≤ n)
    (hb : b.colLen 0 ≤ n) (c : YoungDiagram → YoungDiagram →₀ R)
    (hc : ∀ α, SymmetricFunction.schur R b * SymmetricFunction.schur R α =
      (c α).sum fun μ r => r • SymmetricFunction.schur R μ) :
    Matrix.det (Matrix.of fun i j : Fin n => SymmetricFunction.complete R
        ((a.rowLen i : ℤ) - b.rowLen j - (i : ℕ) + (j : ℕ))) =
      ∑ᶠ α, c α a • SymmetricFunction.schur R α := by
  classical
  set d := ∑ i : Fin n, a.rowLen i - ∑ i : Fin n, b.rowLen i with hd
  have hex : ∀ α : Fin n → ℕ, ∃ μ : YoungDiagram,
      Antitone α → μ.colLen 0 ≤ n ∧ ∀ i : Fin n, μ.rowLen i = α i := by
    intro α
    by_cases h : Antitone α
    · obtain ⟨μ, hμ⟩ := exists_diagram_rowLen h
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨⊥, fun h' => absurd h' h⟩
  choose dia hdia using hex
  have hvanish : ∀ μ : YoungDiagram, μ ∉ (antitoneSeqs n d).image dia → c μ a = 0 := by
    intro μ hμ
    rw [coeff_eq_of_schur_mul a b μ ha hb _ (hc μ)]
    by_cases hn : μ.colLen 0 ≤ n
    · rw [toVariables_schur μ hn]
      refine IsHomogeneous.coeff_eq_zero
        ((isHomogeneous_alternantPoly _).mul (isHomogeneous_schurPoly _)) fun e => hμ ?_
      have hanti : Antitone fun i : Fin n => μ.rowLen i := fun i j hij => μ.rowLen_anti _ _ hij
      rw [Finsupp.degree_eq_sum] at e
      simp only [Finsupp.coe_equivFunOnFinite_symm, betaSeq, sum_add_distrib] at e
      refine mem_image.2 ⟨_, mem_antitoneSeqs.2 ⟨hanti, by omega⟩, ?_⟩
      exact rowLen_injOn (hdia _ hanti).1 hn (hdia _ hanti).2
    · rw [map_schur_completeHom_eq_zero (toVariables R n) _ (fun m => eval₂Hom_X' _ _ m) μ
        (not_le.1 hn), mul_zero, coeff_zero]
  rw [finsum_eq_finsetSum_of_support_subset _
    (s := (antitoneSeqs n d).image dia) fun μ hμ => by
      by_contra hnot
      exact hμ (by simp only; rw [hvanish μ (by simpa using hnot), zero_smul])]
  rw [show (Matrix.of fun i j : Fin n => SymmetricFunction.complete R
        ((a.rowLen i : ℤ) - b.rowLen j - (i : ℕ) + (j : ℕ))) =
      Matrix.of fun i j : Fin n => extend (fun k : ℕ => SymmetricFunction.complete R k)
        ((a.rowLen i : ℤ) - b.rowLen j - (i : ℕ) + (j : ℕ)) from
      Matrix.ext fun i j => complete_eq_extend _,
    det_extend_skew_eq_sum (fun k : ℕ => SymmetricFunction.complete R k)
    (by simp [SymmetricFunction.complete]), ← hd, sum_image fun α hα β hβ e => ?_]
  · refine sum_congr rfl fun α hα => ?_
    have hα' := mem_antitoneSeqs.1 hα
    obtain ⟨hμ, hμα⟩ := hdia α hα'.1
    rw [coeff_eq_of_schur_mul a b _ ha hb _ (hc _), toVariables_schur _ hμ, funext hμα,
      schur_eq_jtDet (dia α) hμ, funext hμα, smul_eq_C_mul]
    congr 1
    rw [← map_schurPoly (MvPolynomial.C : R →+* MvPolynomial ℕ R),
      show alternantPoly (MvPolynomial ℕ R) (fun i : Fin n => b.rowLen i) =
        MvPolynomial.map MvPolynomial.C (alternantPoly R fun i : Fin n => b.rowLen i) by
          simp only [alternantPoly_eq_sum, map_sum, map_mul, map_monomial, map_one,
            map_intCast],
      ← map_mul, coeff_map]
  · have hα' := mem_antitoneSeqs.1 hα
    have hβ' := mem_antitoneSeqs.1 hβ
    funext i
    rw [← (hdia α hα'.1).2 i, ← (hdia β hβ'.1).2 i, e]

end TopologicalVertex
