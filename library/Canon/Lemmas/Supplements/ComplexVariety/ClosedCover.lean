/-
Functions that are regular on the sets of a finite closed cover.
-/
import Canon.Lemmas.Supplements.ComplexVariety.RingChart

/-!
# Functions that are regular on the sets of a finite closed cover

A function that agrees on each irreducible component with a regular function need not be regular.
The functions of this kind are still the regular functions of a variety.

## Main results

* `Supplements.exists_isRegularChart_closedCover`: the functions that agree with regular functions
  on the sets of a finite cover by Zariski closed sets have affine charts.
-/

open MvPolynomial FurtherNotions Set Topology

namespace Supplements

variable {M : Type} {t : TopologicalSpace M}
  {s : @TopCat.LocalPredicate (@TopCat.of M t) fun _ => ℂ} {R : (M → ℂ) → M → Prop}
  [TopologicalSpace M] {U : Set M} {n : ℕ} {f : M → Fin n → ℂ}

/-- The functions that are polynomials on every component form a function ring. -/
theorem isFunctionRing_component (hf : ContinuousOn f U) : IsFunctionRing f U
    {b | ∀ P ∈ (vanishing f U).minimalPrimes, ∃ N, ∀ y ∈ component f U P, b y = eval (f y) N} where
  continuousOn b hb := by
    have hev (N : MvPolynomial (Fin n) ℂ) : ContinuousOn (fun y => eval (f y) N) U :=
      (MvPolynomial.continuous_eval N).comp_continuousOn hf
    rw [continuousOn_iff_continuous_domRestrict]
    have := (vanishing f U).finite_minimalPrimes_of_isNoetherianRing.to_subtype
    refine (locallyFinite_of_finite fun P : (vanishing f U).minimalPrimes =>
      {y : U | y.1 ∈ component f U P}).continuous (iUnion_eq_univ_iff.2 fun y => ?_) (fun P => ?_)
      fun P => ?_
    · obtain ⟨P, hP, hy⟩ := exists_mem_component (f := f) y.2
      exact ⟨⟨P, hP⟩, hy⟩
    · simp only [component, mem_ofPred_eq, Subtype.coe_prop, true_and, ofPred_forall]
      exact isClosed_biInter fun N _ => isClosed_eq
        (continuousOn_iff_continuous_domRestrict.1 (hev N)) continuous_const
    · obtain ⟨N, hN⟩ := hb P P.2
      exact (continuousOn_iff_continuous_domRestrict.1 (hev N)).continuousOn.congr
        fun y hy => hN y hy
  exists_quotient b hb P hP := by
    obtain ⟨N, hN⟩ := hb P hP
    exact ⟨N, 1, fun h => hP.1.1.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hN⟩
  eval_mem p P _ := ⟨p, fun _ _ => rfl⟩
  add_mem b hb b' hb' P hP := by
    obtain ⟨N, hN⟩ := hb P hP
    obtain ⟨N', hN'⟩ := hb' P hP
    exact ⟨N + N', fun y hy => by simp [hN y hy, hN' y hy]⟩
  mul_mem b hb b' hb' P hP := by
    obtain ⟨N, hN⟩ := hb P hP
    obtain ⟨N', hN'⟩ := hb' P hP
    exact ⟨N * N', fun y hy => by simp [hN y hy, hN' y hy]⟩

open Classical in
/-- The functions that agree with regular functions on the sets of a finite cover by Zariski closed
sets have affine charts. -/
theorem exists_isRegularChart_closedCover (hR : IsGerms t s R) (h : IsRegularChart R U f) :
    ∃ (m : ℕ) (f' : M → Fin m → ℂ), IsRegularChart (fun z x => ∃ C : Set (Set M), C.Finite ∧
      ⋃₀ C = univ ∧ ∀ A ∈ C, IsClosed[t] A ∧ ∃ w, R w x ∧ EqOn w z A) U f' := by
  obtain ⟨hU, hf, ha, hRU⟩ := id h
  refine (isFunctionRing_component (continuousOn_iff_continuous_domRestrict.2
    hf.continuous)).exists_isRegularChart hU hf ha fun x hx z => ⟨?_, ?_⟩
  · rintro ⟨C, hC, hCM, h⟩
    have := hC.fintype
    have h1 (A : C) : ∃ P Q : MvPolynomial (Fin n) ℂ,
        eval (f x) Q ≠ 0 ∧ ∀ y ∈ U, y ∈ A.1 → eval (f y) Q * z y = eval (f y) P := by
      obtain ⟨-, w, hw, hwz⟩ := h A A.2
      obtain ⟨P, Q, hQ, hP⟩ := (hRU x hx w).1 hw
      exact ⟨P, Q, hQ, fun y hy hyA => by rw [← hwz hyA, hP y hy]⟩
    choose P Q hQ hP using h1
    refine ⟨fun y => eval (f y) (∏ A, Q A) * z y, fun p hp => ?_, _,
      fun _ _ => ⟨∏ A, Q A, fun _ _ => rfl⟩, ?_, fun y _ => rfl⟩
    · obtain ⟨A, hA, hpA⟩ := exists_component_subset hp hC (hCM ▸ subset_univ U)
        fun A hA y hy h0 => by
          by_contra hyA
          obtain ⟨P, Q, hQ, hP⟩ :=
            (hRU y hy _).1 ((hR.isOpen_iff _).1 (@IsClosed.isOpen_compl _ t _ (h A hA).1) y hyA)
          refine hQ ?_
          rw [← mul_one (eval (f y) Q), ← Pi.one_apply (M := fun _ : M => ℂ) y,
            ← indicator_of_mem (show y ∈ Aᶜ from hyA) 1, hP y hy]
          exact h0 P fun y hy => by
            rw [← hP y hy.1, indicator_of_notMem (not_not.2 hy.2), mul_zero]
      refine ⟨(∏ B ∈ Finset.univ.erase ⟨A, hA⟩, Q B) * P ⟨A, hA⟩, fun y hy => ?_⟩
      simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨A, hA⟩ : C)), map_mul, mul_assoc,
        hP ⟨A, hA⟩ y hy.1 (hpA hy)]
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun A _ => hQ A
  · rintro ⟨b, hb, q, hq, hqx, hz⟩
    obtain ⟨P₀, hP₀, -⟩ := exists_mem_component (f := f) hx
    refine ⟨(fun P => Uᶜ ∪ component f U P) '' (vanishing f U).minimalPrimes,
      (vanishing f U).finite_minimalPrimes_of_isNoetherianRing.image _, ?_, ?_⟩
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : y ∈ U
      · obtain ⟨P, hP, hyP⟩ := exists_mem_component (f := f) hy
        exact ⟨_, mem_image_of_mem _ hP, Or.inr hyP⟩
      · exact ⟨_, mem_image_of_mem _ hP₀, Or.inl hy⟩
    rintro _ ⟨P, hP, rfl⟩
    refine ⟨(@isOpen_compl_iff M _ t).1 ?_, ?_⟩
    · rw [compl_union, compl_compl, ← Set.sdiff_eq, h.isOpen_iff hR sdiff_subset,
        sdiff_sdiff_right_self, inter_eq_right.2 fun y hy => hy.1]
      exact ⟨P, Set.ext fun v => ⟨by rintro ⟨y, hy, rfl⟩; exact hy.2,
        fun hv => exists_mem_component_eq ha hP.1.2 hv⟩⟩
    obtain ⟨p, p', hp', hp⟩ : ∃ p p' : MvPolynomial (Fin n) ℂ, eval (f x) p' ≠ 0 ∧
        ∀ y ∈ component f U P, eval (f y) p' * z y = eval (f y) p := by
      by_cases hxP : x ∈ component f U P
      · obtain ⟨N, hN⟩ := hb P hP
        obtain ⟨Q, hQ⟩ := hq P hP
        exact ⟨N, Q, hQ x hxP ▸ hqx, fun y hy => by rw [← hN y hy, ← hQ y hy, hz y hy.1]⟩
      · obtain ⟨G, hG, hGx⟩ : ∃ G ∈ P, eval (f x) G ≠ 0 := by
          by_contra! h0
          exact hxP ⟨hx, h0⟩
        exact ⟨0, G, hGx, fun y hy => by rw [hy.2 G hG, zero_mul, map_zero]⟩
    refine ⟨(U \ component f U P).piecewise (fun y => eval (f y) p / eval (f y) p') z,
      (hRU x hx _).2 ⟨p' * p, p' * p', ?_, fun y hy => ?_⟩, fun y hy => piecewise_eq_of_notMem _ _ _
        fun h => hy.elim (fun h0 => h0 h.1) h.2⟩
    · rw [map_mul]
      exact mul_self_ne_zero.2 hp'
    · rw [map_mul, map_mul, mul_assoc]
      by_cases hyP : y ∈ component f U P
      · rw [piecewise_eq_of_notMem _ _ _ fun h => h.2 hyP, hp y hyP]
      · rw [piecewise_eq_of_mem _ _ _ (show y ∈ U \ component f U P from ⟨hy, hyP⟩)]
        by_cases h0 : eval (f y) p' = 0
        · simp [h0]
        · rw [mul_div_cancel₀ _ h0]

end Supplements
