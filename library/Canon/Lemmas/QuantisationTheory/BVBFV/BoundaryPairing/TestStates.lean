/-
Products of states of one field of the conjugate representations, and their principal kernels.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Kernels
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Permutations
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.ProductIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.Signs
import Canon.Lemmas.QuantisationTheory.BVBFV.Interpolation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers

/-!
# Test states

For fields of one letter the product of the states of one field that pair each conjugate field
with one of the given fields is a state.  Its only order is zero, and its principal kernels are
the products of the given fields, permuted and with the signs of the exchanged pairs.

## Main definitions

* `QuantisationTheory.BVBFV.testState`: the product of the states of one field.
* `QuantisationTheory.BVBFV.permutedForm`: the product of permuted fields at the points in order.
* `QuantisationTheory.BVBFV.testCoefficient`: the coefficient of such a product in a kernel.

## Main results

* `QuantisationTheory.BVBFV.testState_mem_stateSpace`
* `QuantisationTheory.BVBFV.isPrincipalKernel_testState`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

/-- Exponents of the same parity in the degrees give the same sign. -/
theorem negOnePow_permutationExponent_congr (π : Equiv.Perm (Fin k)) {u u' : Fin k → ℤ}
    (h : ∀ a, ((u a : ℤ) : ZMod 2) = (u' a : ℤ)) :
    (permutationExponent π u).negOnePow = (permutationExponent π u').negOnePow := by
  refine negOnePow_eq_of_cast ?_
  simp only [permutationExponent, Int.cast_sum, apply_ite (Int.cast : ℤ → ZMod 2), Int.cast_mul,
    h, Int.cast_zero]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] in
/-- A product of forms followed by a product is the product of all. -/
theorem wedgeValue_append_wedgeForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (HomForm V)) {M : ℕ} (hM : degreeSum l = M) :
    ∀ (pre : List (HomForm V)) {m : ℕ} (w : Fin m → V),
      wedgeValue (pre ++ [⟨M, wedgeForm M l⟩]) w = wedgeValue (pre ++ l) w
  | [], m, w => by
    subst hM
    by_cases h : degreeSum l = m
    · subst h
      rw [List.nil_append, List.nil_append, wedgeValue_singleton_apply, wedgeForm_apply]
    · rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using h),
        List.nil_append, wedgeValue_of_degreeSum_ne h]
  | b :: pre, m, w => by
    have h := wedgeValue_cons_congr b (l := pre ++ [⟨M, wedgeForm M l⟩]) (l' := pre ++ l) (c := 1)
      (by simp [degreeSum_append, degreeSum, hM])
      (fun _ v => by rw [one_mul, wedgeValue_append_wedgeForm l hM pre v]) w
    simpa using h

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The weight of a word of one letter is its indicator. -/
theorem wordWeight_singleton [DecidableEq ι] (inA : Bool) (i : ι) (c : WordKind ι) :
    wordWeight n inA ![i] c = if c.1 = inA ∧ c.2.1 = [i] then 1 else 0 := by
  have hsum : ∀ f : Equiv.Perm (Fin 1) → ℂ, ∑ σ, f σ = f 1 := fun f =>
    (Fintype.sum_subsingleton _ 1)
  simp only [wordWeight, hsum]
  by_cases h : c.1 = inA <;> simp [h, eq_comm]

variable (oN : Manifold.Orientation (𝓡 n) N)

/-- **The product of the states of one field** pairing the conjugate fields with the given ones. -/
def testState (b : Fin k → Bool) (i : Fin k → ι) {q : Fin k → Fin (n + 1)}
    (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))) :
    List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ :=
  singlesProduct fun a =>
    singleFunctional oN (wordWeight n (!b a) ![i a]) (β a).1

/-- **It is a state.** -/
theorem testState_mem_stateSpace (hn : 1 ≤ n) (hA : IsClopen aPart) :
    ∀ {k : ℕ} (b : Fin k → Bool) (i : Fin k → ι) {q : Fin k → Fin (n + 1)}
      (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
      testState oN b i β ∈ stateSpace ι aPartᶜ Empty Empty.elim oN
  | 0, b, i, q, β => by
    simpa [testState, singlesProduct] using one_mem_stateSpace (oN := oN)
  | k + 1, b, i, q, β => by
    have h : testState oN b i β = mul
        (singleFunctional oN (wordWeight n (!b 0) ![i 0]) (β 0).1)
        (testState oN (fun a => b a.succ) (fun a => i a.succ) fun a => β a.succ) := by
      rw [testState, singlesProduct, List.ofFn_succ, List.foldr_cons]
      rfl
    rw [h]
    exact mul_mem_stateSpace hn hA.compl
      (singleFunctional_mem_stateSpace
        (fun inA u v a a' => wordWeight_swap _ _ inA u v a a') (β 0).2.1)
      (testState_mem_stateSpace hn hA _ _ _)

/-- The product of the fields permuted by `π`, with the points in their order. -/
def permutedForm {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))) (π : Equiv.Perm (Fin k))
    (y : Fin k → N) : PowerVector n k [⋀^Fin (∑ a, (q a : ℕ))]→L[ℝ] ℝ :=
  wedgeForm (∑ a, (q a : ℕ)) (fieldFactors (fun a => (β (π a)).1) y)

/-- The product of permuted fields has logarithmic corners. -/
theorem isLogForm_permutedForm {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))) (π : Equiv.Perm (Fin k)) :
    IsLogForm (permutedForm β π) := by
  have h := isLogForm_wedgeForm
    (List.ofFn fun a => (⟨(q (π a) : ℕ), pointForm a (β (π a)).1⟩ :
      Σ d, (Fin k → N) → PowerVector n k [⋀^Fin d]→L[ℝ] ℝ))
    (fun f hf => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hf
      exact isLogForm_pointForm a (β (π a)).2.1) (∑ a, (q a : ℕ))
  simp [List.map_ofFn, Function.comp_def, pointForm] at h
  exact h

/-- The fields of the test state are permuted into the given ones. -/
def IsPermutedTuple (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (π : Equiv.Perm (Fin k)) (b' : Fin k → Bool) (i' : Fin k → ι) (q' : Fin k → Fin (n + 1)) :
    Prop :=
  b' = (fun a => b (π a)) ∧ i' = (fun a => i (π a)) ∧ q' = fun a => q (π a)

/-- The exponent of gathering the forms of the points. -/
def gatheringExponent (n : ℕ) (q : Fin k → Fin (n + 1)) : ℕ :=
  (∑ a, (q a : ℕ) * (n - (q a : ℕ))) +
    ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (q a : ℕ) * (n - (q a' : ℕ))

/-- The sign of a permutation of the fields, for the parities in Wick's rule. -/
def permutationSign (n : ℕ) (b : Fin k → Bool) (q : Fin k → Fin (n + 1))
    (π : Equiv.Perm (Fin k)) : ℂ :=
  (((permutationExponent π fun a => pairingParity n (b (π a)) (q (π a))).negOnePow : ℤˣ) : ℤ)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- The parity of a field and of its conjugate is that in Wick's rule. -/
theorem cast_degree_eq_pairingParity (inA : Bool) (q : Fin (n + 1)) :
    ((compositeDegree n inA 1 - ((q : ℕ) : ℤ) : ℤ) : ZMod 2) = (pairingParity n inA q : ℤ) ∧
      ((compositeDegree n (!inA) 1 - ((q.rev : ℕ) : ℤ) : ℤ) : ZMod 2) =
        (pairingParity n inA q : ℤ) := by
  have hle : (q : ℕ) ≤ n := Nat.lt_succ_iff.1 q.isLt
  refine ⟨by rw [cast_compositeDegree, cast_pairingParity], ?_⟩
  rw [cast_compositeDegree, cast_pairingParity, letterParity_not,
    show ((q.rev : ℕ)) = n - (q : ℕ) by simp [Fin.val_rev], Nat.cast_sub hle, CharTwo.sub_eq_add]
  linear_combination CharTwo.add_self_eq_zero (n : ZMod 2)

open scoped Classical in
/-- **The coefficient of a product of permuted fields** in the principal kernel of a test state. -/
def testCoefficient (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
    (π : Equiv.Perm (Fin k)) (b' : Fin k → Bool) (i' : Fin k → ι) (q' : Fin k → Fin (n + 1))
    (e : ℤ) : ℂ :=
  if e = 0 ∧ IsPermutedTuple b i q π b' i' q' then
    permutationSign n b q π * (-1) ^ gatheringExponent n q' else 0

/-- **The test state on fields of the conjugate representations**: at order zero the sum over the
matching permutations of the products of the integrals with the signs, and nothing else. -/
theorem coeff_testState {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))) (b' : Fin k → Bool)
    (i' : Fin k → ι) (q' : Fin k → Fin (n + 1))
    (α : ∀ a, KindForms n N aPartᶜ (oneLetter (!b' a) (i' a) (q' a).rev)) (e : ℤ) :
    (testState oN b i β
        (List.ofFn fun a => ⟨Sum.inr (oneLetter (!b' a) (i' a) (q' a).rev), α a⟩)).coeff e =
      ∑ π : Equiv.Perm (Fin k), open scoped Classical in
        if e = 0 ∧ IsPermutedTuple b i q π b' i' q' then
          permutationSign n b q π * ∏ a, (formPairing oN (β (π a)).1 (α a).1 : ℂ) else 0 := by
  classical
  rw [testState, singlesProduct_ofFn _ fun a l hl => singleFunctional_of_length_ne _ _ hl,
    HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  set u : Fin k → ℤ := fun a => compositeDegree n (!b' a) 1 - (((q' a).rev : ℕ) : ℤ) with hu
  have hterm : ∀ a, singleFunctional oN (aPart := aPartᶜ)
      (wordWeight n (!b (π a)) ![i (π a)]) (β (π a)).1
        [⟨Sum.inr (oneLetter (!b' a) (i' a) (q' a).rev), α a⟩] = HahnSeries.C
        (if b' a = b (π a) ∧ i' a = i (π a) then
          (formPairing oN (β (π a)).1 (α a).1 : ℂ) else 0) := fun a => by
    show HahnSeries.C (_ * _) = _
    refine congrArg _ ?_
    simp only [wordWeight_singleton, oneLetter, Bool.not_inj_iff, List.cons.injEq, and_true]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun a _ => hterm a, ← map_prod, ← map_intCast (HahnSeries.C (Γ := ℤ)),
    ← map_mul]
  show (HahnSeries.single 0 _).coeff e = _
  rw [HahnSeries.coeff_single]
  by_cases he : e = 0
  swap
  · rw [if_neg he, if_neg fun h => he h.1]
  rw [if_pos he]
  by_cases hm : IsPermutedTuple b i q π b' i' q'
  · obtain ⟨rfl, rfl, rfl⟩ := hm
    rw [if_pos ⟨he, rfl, rfl, rfl⟩]
    simp only [and_self, if_true]
    refine congrArg (· * _) (congrArg (fun v : ℤˣ => (((v : ℤ)) : ℂ)) ?_)
    exact negOnePow_permutationExponent_congr π fun a =>
      (cast_degree_eq_pairingParity (b (π a)) (q (π a))).2
  · rw [if_neg fun h => hm h.2]
    refine mul_eq_zero_of_right _ ?_
    by_contra hne
    rw [← ne_eq, Finset.prod_ne_zero_iff] at hne
    refine hm ⟨funext fun a => ?_, funext fun a => ?_, funext fun a => ?_⟩
    all_goals have ha := hne a (Finset.mem_univ _)
    all_goals rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at ha
    · exact ha.1.1
    · exact ha.1.2
    · by_contra hq
      refine ha.2 (Complex.ofReal_eq_zero.2 (formPairing_of_degree_ne oN ?_ _ _))
      show (q (π a) : ℕ) + ((q' a).rev : ℕ) ≠ n
      have h2 := (q' a).isLt
      simp only [Fin.val_rev]
      intro h
      exact hq (Fin.ext (by omega))

/-- **The principal kernels of a test state** are the combinations of products of permuted
fields. -/
theorem isPrincipalKernel_testState (hn : 1 ≤ n) (hA : IsClopen aPart) {b : Fin k → Bool}
    {i : Fin k → ι} {q : Fin k → Fin (n + 1)}
    (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))) :
    ∀ (b' : Fin k → Bool) (i' : Fin k → ι) (q' : Fin k → Fin (n + 1)) (e : ℤ),
      IsPrincipalKernel aPartᶜ oN (testState oN b i β) (fun a => !b' a) i' (fun a => (q' a).rev) e
        (combinedKernel (fun _ => ∑ a, (q a : ℕ))
          (fun j => permutedForm β ((Fintype.equivFin (Equiv.Perm (Fin k))).symm j)) aPartᶜ
          (fun a => !b' a) (fun r => n - ((q' r).rev : ℕ))
          fun j => testCoefficient b i q ((Fintype.equivFin (Equiv.Perm (Fin k))).symm j)
            b' i' q' e) := by
  refine fun b' i' q' e =>
    isPrincipalKernel_combinedKernel hA.compl oN (fun j => isLogForm_permutedForm β _)
      fun α _ => ?_
  rw [coeff_testState oN β b' i' q' α e, ← (Fintype.equivFin (Equiv.Perm (Fin k))).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  set π := (Fintype.equivFin (Equiv.Perm (Fin k))).symm j
  by_cases hm : e = 0 ∧ IsPermutedTuple b i q π b' i' q'
  swap
  · rw [if_neg hm, testCoefficient, if_neg hm, zero_mul]
  rw [if_pos hm, testCoefficient, if_pos hm]
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  have hrev : ∀ a, ((q (π a)).rev : ℕ) = n - (q (π a) : ℕ) := fun a => by simp [Fin.val_rev]
  have hle : ∀ a, (q (π a) : ℕ) ≤ n := fun a => Nat.lt_succ_iff.1 (q (π a)).isLt
  have hint := configurationIntegral_fieldFactors hn oN (fun a => ((q (π a)).rev : ℕ)) (fun a => (q (π a) : ℕ))
    (fun a => by rw [hrev]; exact Nat.add_sub_cancel' (hle a))
    (fun a => ⟨(α a).1, (α a).2.1, fun y hy => absurd (Set.mem_univ y) hy⟩)
    (fun a => ⟨(β (π a)).1, (β (π a)).2.1, fun y hy => absurd (Set.mem_univ y) hy⟩)
  have hfun : (fun (_ : Fin 0 → Empty) (y : Fin k → N)
        (v : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) =>
        ((wedgeValue (fieldFactors (fun a => (α a).1) y ++
          [⟨∑ a, (q a : ℕ), permutedForm β π y⟩]) fun r => (v r).2 : ℝ) : ℂ)) =
      fun _ y v => ((wedgeValue (fieldFactors (fun a => (α a).1) y ++
        fieldFactors (fun a => (β (π a)).1) y) fun r => (v r).2 : ℝ) : ℂ) := by
    funext x y v
    refine congrArg _ (wedgeValue_append_wedgeForm _ ?_ _ _)
    rw [fieldFactors, degreeSum_ofFn]
    exact Equiv.sum_comp π fun a => (q a : ℕ)
  rw [hfun]
  refine Eq.trans ?_ (congrArg (_ * ·) hint).symm
  have hexp : (∑ a, (q (π a) : ℕ) * ((q (π a)).rev : ℕ)) +
      ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (q (π a) : ℕ) * ((q (π a')).rev : ℕ) =
        gatheringExponent n fun a => q (π a) := by
    simp only [gatheringExponent, hrev]
  rw [hexp]
  have hsq : ((-1 : ℂ) ^ gatheringExponent n fun a => q (π a)) *
      (-1) ^ gatheringExponent n (fun a => q (π a)) = 1 := by
    rw [← pow_add, Even.neg_one_pow (Even.add_self _)]
  have hgoal : ∀ s P : ℂ,
      s * P = s * (-1) ^ (gatheringExponent n fun a => q (π a)) *
        ((-1) ^ (gatheringExponent n fun a => q (π a)) * P) := fun s P => by
    linear_combination -(s * P) * hsq
  exact hgoal _ _

end QuantisationTheory.BVBFV

end
