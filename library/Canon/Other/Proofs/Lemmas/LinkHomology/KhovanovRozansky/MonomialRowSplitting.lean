import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.CircleSplitting
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MonomialRow
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.VariableExclusion

/-!
# The factorization of a loop with one mark

A row with the pair `((n + 1) xⁿ, 0)`, `x` an internal variable that occurs in no other row, splits
a Koszul factorization into `n` odd copies of that of the other rows, the copy `l` being shifted
in degree by `2 l + 1 - n`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

variable {ι ι' σ : Type} {n : ℕ} {w : MvPolynomial σ ℚ} {e : Option ι' ≃ ι}

lemma exclusionForm_zero :
    exclusionForm e (0 : MvPolynomial ι' (MvPolynomial σ ℚ)) = X (e none) := by
  simp [exclusionForm]

lemma hasTotalDegree_quot_pow {u : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ}
    (hu : HasTotalDegree u d) (l : ℕ) :
    HasTotalDegree (((substitutionSection e 0).quot ^ l) u) (d - 2 * (l : ℤ)) := by
  induction l with
  | zero => simpa using hu
  | succ l ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (hasTotalDegree_quot (hasTotalDegree_zero 2) ih).congr (by push_cast; ring)

/-- A row `((n + 1) xⁿ, 0)` of a variable in no other row splits off, the other rows being placed
by an increasing map. -/
theorem exists_oddSplitting {m m' : ℕ} {a b : Fin m → MvPolynomial ι (MvPolynomial σ ℚ)}
    {a' b' : Fin m' → MvPolynomial ι' (MvPolynomial σ ℚ)} {shift : Fin m → ℤ}
    {shift' : Fin m' → ℤ} {offset : ℤ} {hw : ∑ i, a i * b i = C w}
    {hw' : ∑ i, a' i * b' i = C w} {ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i)}
    {hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)}
    {ha' : ∀ i, HasTotalDegree (a' i) (n + 1 - shift' i)}
    {hb' : ∀ i, HasTotalDegree (b' i) (n + 1 + shift' i)}
    (j : Fin m' → Fin m) (hj : StrictMono j) (r : Fin m) (hr : ∀ x, x ∈ Set.range j ↔ x ≠ r)
    (har : a r = ((n : MvPolynomial ι (MvPolynomial σ ℚ)) + 1) * X (e none) ^ n) (hbr : b r = 0)
    (hs : shift r = 1 - (n : ℤ))
    (hea : ∀ i, a (j i) = rename (fun i => e (some i)) (a' i))
    (heb : ∀ i, b (j i) = rename (fun i => e (some i)) (b' i))
    (hshift : ∀ i, shift' i = shift (j i)) :
    ∃ S : MatrixFactorization.OddSplitting (koszulFactorization a b shift offset hw ha hb)
        (koszulFactorization a' b' shift' offset hw' ha' hb'),
      ∀ l v T, S.proj l v T = koszulSign (T.map ⟨j, hj.injective⟩) r *
        substitution e 0
          (((substitutionSection e 0).quot ^ (l : ℕ)) (v
              (insert r (T.map ⟨j, hj.injective⟩)))) := by
  classical
  obtain rfl : m = m' + 1 := eq_add_one_of_range hj hr
  obtain rfl : j = r.succAbove := eq_succAbove_of_range hj hr
  obtain rfl : shift' = fun i => shift (r.succAbove i) := funext hshift
  set s := substitutionSection e (0 : MvPolynomial ι' (MvPolynomial σ ℚ))
  set ρ : MvPolynomial ι' (MvPolynomial σ ℚ) →ₐ[MvPolynomial σ ℚ]
    MvPolynomial ι (MvPolynomial σ ℚ) := rename fun i => e (some i)
  have hρ : ∀ v, s.lift v = ρ v := substitutionSection_lift e 0
  have har' : a r = algebraMap (MvPolynomial σ ℚ) _ (C ((n : ℚ) + 1)) * exclusionForm e 0 ^ n := by
    rw [har, exclusionForm_zero]
    simp
  have hcd : (C ((n : ℚ) + 1)⁻¹ : MvPolynomial σ ℚ) * C ((n : ℚ) + 1) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  refine ⟨{
    proj := fun l => monomialProjection s r l
    incl := fun l => monomialInclusion ρ r (exclusionForm e 0) l
    homotopy := monomialHomotopy s r n (C ((n : ℚ) + 1)⁻¹)
    proj_homogeneous := fun l =>
      isHomogeneousMap_koszulModule _ (fun S c T h => ?_) fun S c T h => ?_
    proj_differential := fun l v => ?_
    incl_differential := fun l u => koszulDifferential_monomialInclusion ρ hea heb hbr l u
    proj_incl := fun l l' u => (monomialProjection_monomialInclusion s ρ hρ l l' u).trans
      (if_congr Fin.ext_iff.symm rfl rfl)
    sub_sum_incl_proj := fun v => ?_ }, fun l v T => rfl⟩
  · by_cases hS : insert r (withRow r T) = S
    · rw [← hS, Finset.card_insert_of_notMem (notMem_withRow T), card_withRow, Nat.cast_add,
        Nat.cast_one, add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero]
    · exact absurd (by simp [monomialProjection_apply, Pi.single_eq_of_ne hS]) h
  · by_cases hS : insert r (withRow r T) = S
    · subst hS
      rw [monomialProjection_apply, Pi.single_eq_same]
      refine ((hasTotalDegree_koszulSign _ r).mul (hasTotalDegree_substitution
        (hasTotalDegree_zero 2) (hasTotalDegree_quot_pow
            (hasTotalDegree_monomial_one c) l))).congr ?_
      rw [Finset.sum_insert (notMem_withRow T), hs, withRow, Finset.sum_map]
      simp only [Fin.succAboveEmb_apply]
      ring
    · exact absurd (by simp [monomialProjection_apply, Pi.single_eq_of_ne hS]) h
  · exact (neg_neg _).symm.trans (congrArg Neg.neg
      (monomialProjection_koszulDifferential s ρ hρ hea heb har' l.2 v).symm)
  · refine Eq.trans ?_
      (sub_sum_monomialInclusion_monomialProjection s ρ hρ hea heb hcd har' hbr v)
    exact congrArg _ (Fin.sum_univ_eq_sum_range
      (fun l => monomialInclusion ρ r (exclusionForm e 0) l (monomialProjection s r l v)) n)

end Canon.LinkHomology.KhovanovRozansky
