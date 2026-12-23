/-
The pairing of two products of two odd fields on a closed curve.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Nondegenerate
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers

/-!
# Two pairs of fields on a curve

On a closed curve fields of degrees zero and one in the same representation have kernels of degrees
one and zero, so both kernels of a product of two such fields are odd.  Against the product of
their conjugates the product of the states integrating these fields against `γ₀` and `γ₁` pairs in
degree two to minus `ħ ^ 2` times the two integrals: with the two kernels exchanged, or without
the sign of gathering them, the value would be the opposite.

## Main results

* `QuantisationTheory.BVBFV.exists_formPairing_eq_one`: a field and a form with integral one.
* `QuantisationTheory.BVBFV.twoSinglesState_mem_stateSpace`: the product is a state.
* `QuantisationTheory.BVBFV.coeff_pairing_two_fields`: the value of the pairing.
* `QuantisationTheory.BVBFV.exists_two_fields_pairing_eq`: on a curve with two points it is
  minus one for some states and fields.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- A field that is not zero has integral one against some form. -/
theorem exists_formPairing_eq_one {n p q : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
    (oN : Manifold.Orientation (𝓡 n) N) (hpq : p + q = n) {u : Set N} (α : sideForms n N u q)
    (hα : α.1 ≠ 0) : ∃ γ : sideForms n N Set.univ p, formPairing oN γ.1 α.1 = 1 := by
  have hα' : α ≠ 0 := fun h => hα (by rw [h]; rfl)
  obtain ⟨γ, hγ⟩ := exists_formPairing_eq oN hpq (ℝ ∙ α)
    (LinearEquiv.toSpanNonzeroSingleton ℝ (sideForms n N u q) α hα').symm.toLinearMap
  refine ⟨γ, (hγ ⟨α, Submodule.mem_span_singleton_self α⟩).trans ?_⟩
  exact (LinearEquiv.symm_apply_eq _).2 (LinearEquiv.toSpanNonzeroSingleton_one ℝ _ α hα').symm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  (oN : Manifold.Orientation (𝓡 1) N)

/-- The product of the states integrating a one-form and a function against the `𝔹`-fields of
two components. -/
def twoSinglesState (i : Fin 2 → ι) (γ₀ : sideForms 1 N Set.univ 1)
    (γ₁ : sideForms 1 N Set.univ 0) : List (boundarySpace 1 N ι aPart).Point → LaurentSeries ℂ :=
  singlesProduct ![singleFunctional oN (wordWeight 1 false ![i 0]) γ₀.1,
    singleFunctional oN (wordWeight 1 false ![i 1]) γ₁.1]

/-- **It is a state.** -/
theorem twoSinglesState_mem_stateSpace (hA : IsClopen aPart) (i : Fin 2 → ι)
    (γ₀ : sideForms 1 N Set.univ 1) (γ₁ : sideForms 1 N Set.univ 0) :
    twoSinglesState oN i γ₀ γ₁ ∈ stateSpace ι aPart Empty Empty.elim oN :=
  mul_mem_stateSpace le_rfl hA
    (singleFunctional_mem_stateSpace
      (fun inA u v a a' => wordWeight_swap _ _ inA u v a a') γ₀.2.1)
    (mul_mem_stateSpace le_rfl hA
      (singleFunctional_mem_stateSpace
        (fun inA u v a a' => wordWeight_swap _ _ inA u v a a') γ₁.2.1)
      one_mem_stateSpace)

/-- Its value on a function and a one-form is the product of the two integrals. -/
theorem coeff_twoSinglesState (i : Fin 2 → ι) (γ₀ : sideForms 1 N Set.univ 1)
    (γ₁ : sideForms 1 N Set.univ 0)
    (β : ∀ a, KindForms 1 N aPart (oneLetter false (i a) ((![0, 1] : Fin 2 → Fin 2) a))) :
    (twoSinglesState oN i γ₀ γ₁ (List.ofFn fun a =>
        ⟨Sum.inr (oneLetter false (i a) ((![0, 1] : Fin 2 → Fin 2) a)), β a⟩)).coeff 0 =
      (formPairing oN γ₀.1 (β 0).1 : ℂ) * formPairing oN γ₁.1 (β 1).1 := by
  classical
  rw [twoSinglesState, singlesProduct_ofFn _ fun a l hl => by
      fin_cases a <;> exact singleFunctional_of_length_ne _ _ hl,
    HahnSeries.coeff_sum, Finset.sum_eq_single 1]
  · simp [permutationExponent, Fin.prod_univ_two, singleFunctional, wordWeight_singleton,
      oneLetter]
  · intro π _ hπ
    obtain rfl : π = Equiv.swap 0 1 := by
      revert π; decide
    rw [← map_intCast (HahnSeries.C (Γ := ℤ)), Fin.prod_univ_two]
    have h0 : formPairing oN γ₁.1 (β 0).1 = 0 :=
      formPairing_of_degree_ne oN (by simp [oneLetter]) _ _
    simp [singleFunctional]
    exact Or.inl (Or.inr h0)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Two pairs with odd kernels**: the pairing in degree two of the product of the states with
the product of the conjugate fields is minus `ħ ^ 2` times the two integrals. -/
theorem coeff_pairing_two_fields [Fintype ι] (hA : IsClopen aPart) (i : Fin 2 → ι)
    (γ₀ : sideForms 1 N Set.univ 1) (γ₁ : sideForms 1 N Set.univ 0)
    (β : ∀ a, KindForms 1 N aPart (oneLetter false (i a) ((![0, 1] : Fin 2 → Fin 2) a)))
    (hβ : ∀ y, (β 0).1 y = 0 ∨ (β 1).1 y = 0) {z : ℕ → LaurentSeries ℂ}
    (hz : IsDegreePairing aPart oN (twoSinglesState oN i γ₀ γ₁)
      (testState oN (fun _ => false) i β) z) :
    (z 2).coeff 2 = -((formPairing oN γ₀.1 (β 0).1 : ℂ) * formPairing oN γ₁.1 (β 1).1) := by
  have hdisj : ∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0 := fun a a' h y => by
    fin_cases a <;> fin_cases a'
    exacts [absurd rfl h, hβ y, (hβ y).symm, absurd rfl h]
  have h := coeff_pairing_testState le_rfl hA (twoSinglesState_mem_stateSpace oN hA i γ₀ γ₁)
    β hdisj hz 0
  rw [coeff_twoSinglesState] at h
  have hsign : pairingSign 1 (fun _ : Fin 2 => false) ![0, 1] = -1 := by
    simp [pairingSign, pairingParity, interleavingSign, Fin.sum_univ_two, Finset.sum_filter]
    norm_num
  simpa [hsign, gatheringExponent, Fin.sum_univ_two, Finset.sum_filter, mul_pow] using h

/-- **On a curve with two points that value is minus one** for some states and fields. -/
theorem exists_two_fields_pairing_eq [Fintype ι] [Nontrivial N] (i : Fin 2 → ι) :
    ∃ (γ₀ : sideForms 1 N Set.univ 1) (γ₁ : sideForms 1 N Set.univ 0)
      (β : ∀ a, KindForms 1 N (∅ : Set N) (oneLetter false (i a) ((![0, 1] : Fin 2 → Fin 2) a))),
      (∀ y, (β 0).1 y = 0 ∨ (β 1).1 y = 0) ∧
        ∃ z, (z 2).coeff 2 = -1 ∧
          IsDegreePairing (∅ : Set N) oN (twoSinglesState oN i γ₀ γ₁)
            (testState oN (fun _ => false) i β) z := by
  classical
  let one : sideForms 1 N Set.univ 0 :=
    ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0) (1 : ℝ),
      (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 contMDiff_const,
      fun y hy => absurd (Set.mem_univ y) hy⟩
  obtain ⟨γ, hγ⟩ := exists_formPairing_eq_one oN (p := 1) (rfl : 1 + 0 = 1) one fun h => by
    obtain ⟨y⟩ : Nonempty N := inferInstance
    simpa [one] using congrArg (fun form => form ![]) (congrFun h y)
  -- a bump where the form is not zero and one at another point
  obtain ⟨y₁, hy₁⟩ : ∃ y, γ.1 y ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hzero := formPairing_add_smul_left oN (p := 1) Manifold.isSmoothForm_zero
      Manifold.isSmoothForm_zero one.2.1 1
    simp only [one_smul, add_zero, one_mul] at hzero
    rw [show γ.1 = 0 from funext h] at hγ
    linarith
  obtain ⟨y₀, hne⟩ := exists_ne y₁
  obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation hne
  obtain ⟨f, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 1) (hU.mem_nhds hyU)).ex_mem
  obtain ⟨g, hg⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓡 1) (hV.mem_nhds hyV)).ex_mem
  let β : ∀ a, KindForms 1 N (∅ : Set N) (oneLetter false (i a) ((![0, 1] : Fin 2 → Fin 2) a)) :=
    Fin.cases ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) y) (Fin 0)
        (f y),
        (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 f.contMDiff,
        fun y hy => absurd (Set.notMem_empty y) hy⟩
      (Fin.cases ⟨fun y => g y • γ.1 y, γ.2.1.fun_smul g.contMDiff,
          fun y hy => absurd (Set.notMem_empty y) hy⟩ fun a => a.elim0)
  have hdisj : ∀ y, (β 0).1 y = 0 ∨ (β 1).1 y = 0 := fun y => by
    by_cases hfy : f y = 0
    · refine Or.inl (ContinuousAlternatingMap.ext fun v => ?_)
      show f y = 0
      exact hfy
    · refine Or.inr ?_
      show g y • γ.1 y = 0
      have hgy : g y = 0 := of_not_not fun hgy => Set.disjoint_left.1 hUV
        (hf (subset_tsupport _ (mem_support.2 hfy))) (hg (subset_tsupport _ (mem_support.2 hgy)))
      rw [hgy, zero_smul]
  obtain ⟨γ₀, h₀⟩ := exists_formPairing_eq_one oN (p := 1) (rfl : 1 + 0 = 1) (β 0) fun h => by
    have hv : f y₀ = 0 := congrArg (fun form => form ![]) (congrFun h y₀)
    simp at hv
  obtain ⟨γ₁, h₁⟩ := exists_formPairing_eq_one oN (p := 0) (rfl : 0 + 1 = 1) (β 1) fun h => by
    have hv : g y₁ • γ.1 y₁ = 0 := congrFun h y₁
    rw [g.eq_one, one_smul] at hv
    exact hy₁ hv
  obtain ⟨z, hz⟩ := exists_isDegreePairing isClopen_empty
    (twoSinglesState_mem_stateSpace oN (aPart := (∅ : Set N)) isClopen_empty i γ₀ γ₁)
    (testState_mem_stateSpace oN le_rfl isClopen_empty (fun _ => false) i β)
  refine ⟨γ₀, γ₁, β, hdisj, z, ?_, hz⟩
  rw [coeff_pairing_two_fields oN isClopen_empty i γ₀ γ₁ β hdisj hz]
  erw [h₀, h₁]
  simp

end QuantisationTheory.BVBFV

end
