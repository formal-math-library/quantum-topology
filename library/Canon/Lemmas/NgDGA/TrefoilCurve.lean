import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.KnotContact.AugmentationCurve
import Canon.Lemmas.KnotContact.TrefoilAugmentation

/-!
# The augmentation curve of the trefoil

For `σ³` on two strands, whose closure is the right-handed trefoil, the augmentation variety in
two variables consists of the points of the torus on the curves `λ = 1`, `μ = -1` and `λ μ³ = 1`,
and the augmentation polynomial is `(λ - 1) (μ + 1) (λ μ³ - 1)`.

## Main results

* `KnotContact.mem_augmentationVariety_trefoil_iff`
* `KnotContact.isTwoVariableAugmentationPolynomial_trefoil`
-/

noncomputable section

namespace KnotContact

open MvPolynomial NgDGA

/-- The common zero `(1, 1)` of the trefoil curves, where the eliminant degenerates, is
augmentable: the two cords go to `1`. -/
theorem mem_augmentationVariety_trefoil_one_one :
    (![1, 1] : Fin 2 → ℂ) ∈ augmentationVariety 2 trefoilWord := by
  rw [augmentationVariety_eq]
  refine (mem_augmentationSet_iff _ _).2 ⟨isKnotWord_trefoilWord, 1, -1, 1, 1, by simp, ?_⟩
  rw [mk_trefoilWord, isAugmentablePoint_trefoil]
  refine ⟨pairChar 1 1, (augments_trefoilTwist_iff _ _ _ _ 1 1).2 ?_⟩
  norm_num

/-- The augmentation variety of the right-handed trefoil. -/
theorem mem_augmentationVariety_trefoil_iff (p : Fin 2 → ℂ) :
    p ∈ augmentationVariety 2 [(0, true), (0, true), (0, true)] ↔
      p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ (p 0 - 1) * (p 1 + 1) * (p 0 * p 1 ^ 3 - 1) = 0 := by
  change p ∈ augmentationVariety 2 trefoilWord ↔ _
  rw [augmentationVariety_eq]
  constructor
  · intro h
    obtain ⟨-, lam, μ, U, V, he, -⟩ := (mem_augmentationSet_iff _ _).1 h
    have h0 : p 0 = lam := by simpa using congrFun he 0
    have h1 : -p 1 = μ := by simpa using congrFun he 1
    have e := augmentationSet_trefoilWord_subset_superset.1 _ h
    simp [aeval_trefoilPoly] at e
    refine ⟨h0 ▸ lam.ne_zero, neg_ne_zero.1 (h1 ▸ μ.ne_zero), ?_⟩
    linear_combination -e
  · rintro ⟨h0, h1, h⟩
    rcases eq_or_ne (p 0 * p 1) 1 with h' | h'
    · rcases eq_or_ne (p 1) (-1) with hm | hm
      · have hl : p 0 = -1 := by rw [hm] at h'; linear_combination -h'
        have := line_mem_augmentationPairs isKnotWord_trefoilWord (-1 : ℂˣ)
        change ![p 0, -p 1, 1, 1] ∈ augmentationSet 2 trefoilWord
        simpa [hl, hm] using this
      · have hm' : p 1 + 1 ≠ 0 := fun e => hm (eq_neg_of_add_eq_zero_left e)
        have hp1 : p 1 = 1 := by
          rcases mul_eq_zero.1 h with h2 | h2
          · have hl : p 0 = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hm')
            rw [hl, one_mul] at h'
            exact h'
          · have h3 : (p 1 - 1) * (p 1 + 1) = 0 := by
              linear_combination h2 - p 1 ^ 2 * h'
            exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hm')
        have hp0 : p 0 = 1 := by rw [hp1, mul_one] at h'; exact h'
        rw [PlaneLocus.eq_cons p, hp0, hp1]
        exact augmentationVariety_eq 2 trefoilWord ▸ mem_augmentationVariety_trefoil_one_one
    · refine augmentationSet_trefoilWord_subset_superset.2 _ ?_ ?_
      · simp [aeval_trefoilPoly]
        linear_combination -h
      · simp [h0, h1]
        exact fun e => h' (by linear_combination -e)

/-- The equation of the trefoil curves has no repeated factor. -/
theorem squarefree_trefoilCurve :
    Squarefree ((X 0 - 1) * (X 1 + 1) * (X 0 * X 1 ^ 3 - 1) : MvPolynomial (Fin 2) ℂ) := by
  have hirr : Irreducible (X 1 + 1 : MvPolynomial (Fin 2) ℂ) := by
    refine PlaneLocus.irreducible_of_coeff_single_eq_one ?_ 1 ?_
    · refine (totalDegree_add _ _).trans ?_
      rw [totalDegree_X, totalDegree_one]
      exact max_le le_rfl (Nat.zero_le _)
    · rw [coeff_add, coeff_one, if_neg (PlaneLocus.zero_ne_single 1), add_zero, coeff_X, if_pos rfl]
  have hq : Squarefree (X 0 * X 1 ^ 3 - 1 : MvPolynomial (Fin 2) ℂ) := by
    intro d hd
    have h2 := PlaneLocus.dvd_pderiv_of_mul_self_dvd hd 0
    simp [pderiv_X] at h2
    refine isUnit_of_dvd_one ?_
    simpa using dvd_sub (h2.mul_left (X 0)) ((dvd_mul_right d d).trans hd)
  rw [mul_assoc]
  refine PlaneLocus.squarefree_X_sub_one_mul ?_ 0 (by simp)
  refine squarefree_mul_iff.2 ⟨hirr.isRelPrime_iff_not_dvd.2 fun h => ?_, hirr.squarefree, hq⟩
  have := map_dvd (aeval (![0, -1] : Fin 2 → ℂ)) h
  simp at this

/-- The curves of the closure of the trefoil variety. -/
theorem purePart_augmentationVariety_trefoil :
    purePart ℂ 1 (augmentationVariety 2 [(0, true), (0, true), (0, true)]) =
      zeroLocus ℂ (Ideal.span
        {((X 0 - 1) * (X 1 + 1) * (X 0 * X 1 ^ 3 - 1) : MvPolynomial (Fin 2) ℂ)}) := by
  have h : zeroLocus ℂ (vanishingIdeal ℂ
      (augmentationVariety 2 [(0, true), (0, true), (0, true)])) = zeroLocus ℂ (Ideal.span
        {((X 0 - 1) * (X 1 + 1) * (X 0 * X 1 ^ 3 - 1) : MvPolynomial (Fin 2) ℂ)}) := by
    ext y
    constructor
    · intro hy
      rw [zeroLocus_span]
      simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
      exact hy _ (mem_vanishingIdeal_iff.2 fun x hx => by
        simpa using ((mem_augmentationVariety_trefoil_iff x).1 hx).2.2)
    · intro hy f hf
      rw [mem_vanishingIdeal_iff] at hf
      simp [zeroLocus_span] at hy
      rcases hy with (hy | hy) | hy
      · rw [PlaneLocus.eq_cons y, sub_eq_zero.1 hy]
        simpa using PlaneLocus.aeval_eq_zero_of_forall_ne_zero (p := f) (Polynomial.C 1)
          Polynomial.X (fun t ht => by
            rw [Polynomial.eval_C, Polynomial.eval_X]
            exact hf _ ((mem_augmentationVariety_trefoil_iff _).2
              ⟨by simp, by simpa using ht, by simp⟩)) (y 1)
      · rw [PlaneLocus.eq_cons y, eq_neg_of_add_eq_zero_left hy]
        simpa using PlaneLocus.aeval_eq_zero_of_forall_ne_zero (p := f) Polynomial.X
          (Polynomial.C (-1)) (fun t ht => by
            rw [Polynomial.eval_C, Polynomial.eval_X]
            exact hf _ ((mem_augmentationVariety_trefoil_iff _).2
              ⟨by simpa using ht, by simp, by simp⟩)) (y 0)
      · refine hf y ((mem_augmentationVariety_trefoil_iff y).2
          ⟨fun e => ?_, fun e => ?_, by simp [hy]⟩) <;> simp [e] at hy
  rw [← purePart_zeroLocus_vanishingIdeal, h,
    purePart_one_zeroLocus_span_singleton squarefree_trefoilCurve.ne_zero]

/-- The augmentation polynomial of the right-handed trefoil. -/
theorem isTwoVariableAugmentationPolynomial_trefoil :
    IsTwoVariableAugmentationPolynomial 2 [(0, true), (0, true), (0, true)]
      ((X 0 - 1) * (X 1 + 1) * (X 0 * X 1 ^ 3 - 1)) := by
  refine isTwoVariableAugmentationPolynomial_iff.2 ⟨isKnotWord_trefoilWord, .inr
    ⟨?_, fun d => PlaneLocus.isUnit_of_C_dvd_of_isUnit_eval ![0, 0] (by simp), ?_, ?_⟩⟩
  · exact ⟨![1, 1], by rw [purePart_augmentationVariety_trefoil, zeroLocus_span]; simp⟩
  · simpa using squarefree_trefoilCurve
  · rw [purePart_augmentationVariety_trefoil]
    simp

end KnotContact
