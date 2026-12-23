import Canon.Lemmas.WKnot.ReducedMap
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The reduced space of arrow diagrams is the space of power series without linear term

Modulo the relations of the reduced space every element of the graded completion is the
series of wheels of its reduction, so the reduction identifies the reduced space with the
power series in `x` without linear term.
-/

namespace WKnot

namespace ArrowSpace

/-- A monomial without the variable `X 0` does not have degree `1`. -/
theorem weight_ne_one_of_apply_zero {d : ℕ →₀ ℕ} (h : d 0 = 0) :
    Finsupp.weight (fun i : ℕ => i + 1) d ≠ 1 := by
  intro h1
  by_cases hd : d = 0
  · subst hd
    simp at h1
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
    have hi0 : i ≠ 0 := fun e => hi (by rw [e, h]; rfl)
    have h2 := Finsupp.le_weight_of_ne_zero' (w := fun i : ℕ => i + 1) (s := i) (f := d) hi
    rw [h1] at h2
    omega

namespace Completion

/-- The two-sided ideal spanned by the relations of the reduced space, before closure. -/
noncomputable def reducedSpan : TwoSidedIdeal Completion :=
  TwoSidedIdeal.span ({arrow} ∪
    {x | ∃ k l : ℕ, k ≠ 1 ∧ l ≠ 1 ∧ x = wheel k * wheel l - wheel (k + l)})

theorem arrow_mem_reducedSpan : arrow ∈ reducedSpan :=
  TwoSidedIdeal.subset_span (Or.inl rfl)

theorem wheel_mul_wheel_sub_mem_reducedSpan {k l : ℕ} (hk : k ≠ 1) (hl : l ≠ 1) :
    wheel k * wheel l - wheel (k + l) ∈ reducedSpan :=
  TwoSidedIdeal.subset_span (Or.inr ⟨k, l, hk, hl, rfl⟩)

theorem smul_mem_reducedSpan (c : ℚ) {a : Completion} (ha : a ∈ reducedSpan) :
    c • a ∈ reducedSpan := by
  rw [← one_mul a, ← smul_mul_assoc]
  exact reducedSpan.mul_mem_left _ _ ha

/-- The class of a monomial in the arrow and the wheels, modulo the relations of the reduced
space: it vanishes if the arrow occurs, and is the wheel of the same degree otherwise. -/
theorem of_mem_reducedSpan_of_monomial (d : ℕ →₀ ℕ) :
    ∀ y : ArrowSpace, weightSystem y = MvPolynomial.monomial d 1 →
      (d 0 ≠ 0 → of y ∈ reducedSpan) ∧
        (d 0 = 0 → of y - wheel (Finsupp.weight (fun i : ℕ => i + 1) d) ∈ reducedSpan) := by
  have h0 : ∀ y : ArrowSpace, weightSystem y = MvPolynomial.monomial 0 1 →
      ((0 : ℕ →₀ ℕ) 0 ≠ 0 → of y ∈ reducedSpan) ∧ ((0 : ℕ →₀ ℕ) 0 = 0 →
        of y - wheel (Finsupp.weight (fun i : ℕ => i + 1) (0 : ℕ →₀ ℕ)) ∈ reducedSpan) := by
    intro y hy
    have hy1 : y = 1 := weightSystem_injective (by
      rw [hy, map_one weightSystem, ← MvPolynomial.C_apply, MvPolynomial.C_1])
    have hw0 : Finsupp.weight (fun i : ℕ => i + 1) (0 : ℕ →₀ ℕ) = 0 := map_zero _
    refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
    rw [hw0, wheel_eq_of, wheelClass_zero, hy1, sub_self]
    exact reducedSpan.zero_mem
  have hadd : ∀ d e : ℕ →₀ ℕ,
      (∀ y : ArrowSpace, weightSystem y = MvPolynomial.monomial d 1 →
        (d 0 ≠ 0 → of y ∈ reducedSpan) ∧
          (d 0 = 0 → of y - wheel (Finsupp.weight (fun i : ℕ => i + 1) d) ∈ reducedSpan)) →
      (∀ y : ArrowSpace, weightSystem y = MvPolynomial.monomial e 1 →
        (e 0 ≠ 0 → of y ∈ reducedSpan) ∧
          (e 0 = 0 → of y - wheel (Finsupp.weight (fun i : ℕ => i + 1) e) ∈ reducedSpan)) →
      ∀ y : ArrowSpace, weightSystem y = MvPolynomial.monomial (d + e) 1 →
        ((d + e) 0 ≠ 0 → of y ∈ reducedSpan) ∧ ((d + e) 0 = 0 →
          of y - wheel (Finsupp.weight (fun i : ℕ => i + 1) (d + e)) ∈ reducedSpan) := by
    intro d e hd he y hy
    obtain ⟨y₁, hy₁⟩ := weightSystem_surjective (MvPolynomial.monomial d 1)
    obtain ⟨y₂, hy₂⟩ := weightSystem_surjective (MvPolynomial.monomial e 1)
    have hy12 : y = y₁ * y₂ := weightSystem_injective (by
      rw [hy, map_mul, hy₁, hy₂, MvPolynomial.monomial_mul, mul_one])
    have hof : of y = of y₁ * of y₂ := hy12 ▸ of_mul y₁ y₂
    rw [hof]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hd0 : d 0 = 0
      · have he0 : e 0 ≠ 0 := fun he0 => h (by rw [Finsupp.add_apply, hd0, he0])
        exact reducedSpan.mul_mem_left _ _ ((he y₂ hy₂).1 he0)
      · exact reducedSpan.mul_mem_right _ _ ((hd y₁ hy₁).1 hd0)
    · rw [Finsupp.add_apply, Nat.add_eq_zero_iff] at h
      have e1 : of y₁ * of y₂ - wheel (Finsupp.weight (fun i : ℕ => i + 1) (d + e)) =
          (of y₁ - wheel (Finsupp.weight (fun i : ℕ => i + 1) d)) * of y₂ +
            wheel (Finsupp.weight (fun i : ℕ => i + 1) d) *
              (of y₂ - wheel (Finsupp.weight (fun i : ℕ => i + 1) e)) +
            (wheel (Finsupp.weight (fun i : ℕ => i + 1) d) *
              wheel (Finsupp.weight (fun i : ℕ => i + 1) e) -
              wheel (Finsupp.weight (fun i : ℕ => i + 1) d +
                Finsupp.weight (fun i : ℕ => i + 1) e)) := by
        rw [map_add, sub_mul, mul_sub]
        abel
      rw [e1]
      exact reducedSpan.add_mem (reducedSpan.add_mem
        (reducedSpan.mul_mem_right _ _ ((hd y₁ hy₁).2 h.1))
        (reducedSpan.mul_mem_left _ _ ((he y₂ hy₂).2 h.2)))
        (wheel_mul_wheel_sub_mem_reducedSpan (weight_ne_one_of_apply_zero h.1)
          (weight_ne_one_of_apply_zero h.2))
  have hone : ∀ (i : ℕ) (y : ArrowSpace),
      weightSystem y = MvPolynomial.monomial (Finsupp.single i 1) 1 →
      ((Finsupp.single i 1 : ℕ →₀ ℕ) 0 ≠ 0 → of y ∈ reducedSpan) ∧
        ((Finsupp.single i 1 : ℕ →₀ ℕ) 0 = 0 → of y -
          wheel (Finsupp.weight (fun i : ℕ => i + 1) (Finsupp.single i 1)) ∈ reducedSpan) := by
    intro i y hy
    rcases i with _ | k
    · have hy1 : y = arrowClass := weightSystem_injective (by
        rw [hy, weightSystem_arrowClass]; rfl)
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · rw [hy1]
        exact arrow_mem_reducedSpan
      · rw [Finsupp.single_eq_same] at h
        exact absurd h one_ne_zero
    · have hy1 : y = wheelClass (k + 2) := weightSystem_injective (by
        rw [hy, weightSystem_wheelClass]; rfl)
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · rw [Finsupp.single_eq_of_ne (by omega)] at h
        exact absurd rfl h
      · rw [Finsupp.weight_single, one_smul, hy1, wheel_eq_of, sub_self]
        exact reducedSpan.zero_mem
  have hsingle : ∀ (i n : ℕ) (y : ArrowSpace),
      weightSystem y = MvPolynomial.monomial (Finsupp.single i n) 1 →
      ((Finsupp.single i n : ℕ →₀ ℕ) 0 ≠ 0 → of y ∈ reducedSpan) ∧
        ((Finsupp.single i n : ℕ →₀ ℕ) 0 = 0 → of y -
          wheel (Finsupp.weight (fun i : ℕ => i + 1) (Finsupp.single i n)) ∈ reducedSpan) := by
    intro i n
    induction n with
    | zero =>
      rw [Finsupp.single_zero]
      exact h0
    | succ n ih =>
      rw [Finsupp.single_add]
      exact hadd _ _ ih (hone i)
  exact Finsupp.induction_linear d h0 hadd hsingle

/-- Modulo the relations of the reduced space, an element of degree `m` is a multiple of the
wheel with `m` spokes. -/
theorem of_sub_smul_wheelClass_mem {m : ℕ} {x : ArrowSpace} (hx : x ∈ degreePart m) :
    of (x - wheelEval (weightSystem x) • wheelClass m) ∈ reducedSpan := by
  have hp := isWeightedHomogeneous_weightSystem hx
  set p := weightSystem x with hp'
  choose y hy using fun d : ℕ →₀ ℕ => weightSystem_surjective (MvPolynomial.monomial d 1)
  have hx' : ∑ d ∈ p.support, p.coeff d • y d = x := weightSystem_injective (by
    rw [map_sum, ← hp']
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) p.support_sum_monomial_coeff
    rw [map_smul, hy, MvPolynomial.smul_monomial, smul_eq_mul, mul_one])
  have he : ∑ d ∈ p.support, p.coeff d * wheelEval (MvPolynomial.monomial d 1) =
      wheelEval p := by
    conv_rhs => rw [← p.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← smul_eq_mul, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have key : x - wheelEval p • wheelClass m = ∑ d ∈ p.support,
      p.coeff d • (y d - wheelEval (MvPolynomial.monomial d 1) • wheelClass m) := by
    rw [← he, Finset.sum_smul]
    conv_lhs => rw [← hx']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_sub, mul_smul]
  rw [key, of_sum]
  refine sum_mem fun d hd => ?_
  rw [of_smul]
  refine smul_mem_reducedSpan _ ?_
  have hw : Finsupp.weight (fun i : ℕ => i + 1) d = m := hp (MvPolynomial.mem_support_iff.1 hd)
  rw [of_sub, of_smul, wheelEval_monomial]
  by_cases h0 : d 0 = 0
  · rw [if_pos h0, one_smul, ← wheel_eq_of, ← hw]
    exact (of_mem_reducedSpan_of_monomial d (y d) (hy d)).2 h0
  · rw [if_neg h0, zero_smul, sub_zero]
    exact (of_mem_reducedSpan_of_monomial d (y d) (hy d)).1 h0

/-- Modulo the relations of the reduced space, every element is a series of wheels. -/
theorem sub_wheelSeries_reduction_mem (a : Completion) :
    a - wheelSeries (reduction a) ∈ reducedIdeal := by
  have hy : ∀ m, (a m : ArrowSpace) - PowerSeries.coeff m (reduction a) • wheelClass m ∈
      degreePart m := fun m =>
    Submodule.sub_mem _ (a m).2 (Submodule.smul_mem _ _ (wheelClass_mem_degreePart m))
  have hs : HasSum
      (fun m => of ((a m : ArrowSpace) - PowerSeries.coeff m (reduction a) • wheelClass m))
      (a - wheelSeries (reduction a)) := by
    refine hasSum_of_forall_finset fun m => ⟨{m}, fun i hi => ?_, ?_⟩
    · apply Subtype.ext
      rw [coe_of_apply_of_mem (hy i),
        if_neg fun e => hi (by rw [e]; exact Finset.mem_singleton_self _)]
      rfl
    · rw [Finset.sum_singleton]
      apply Subtype.ext
      rw [coe_of_apply_of_mem (hy m), if_pos rfl, sub_apply, Submodule.coe_sub]
      congr 1
      show _ = ((PowerSeries.coeff m (reduction a) • wheel m m : degreePart m) : ArrowSpace)
      rw [Submodule.coe_smul, wheel_eq_of, coe_of_apply_of_mem (wheelClass_mem_degreePart m),
        if_pos rfl]
  refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun t => ?_)
  refine sum_mem fun m _ => ?_
  rw [coeff_reduction]
  exact of_sub_smul_wheelClass_mem (a m).2

theorem wheelSeries_zero : wheelSeries 0 = 0 := by
  funext m
  show PowerSeries.coeff m (0 : PowerSeries ℚ) • wheel m m = 0
  rw [map_zero, zero_smul]

/-- The reduced space is the space of power series without linear term, the class of an
element corresponding to its reduction. -/
theorem exists_reduced_equiv :
    ∃ e : Reduced ≃ₗ[ℚ] LinearMap.ker (PowerSeries.coeff 1 : PowerSeries ℚ →ₗ[ℚ] ℚ),
      ∀ a : Completion, (e (Reduced.mk a) : PowerSeries ℚ) = reduction a := by
  let f : Completion →ₗ[ℚ] LinearMap.ker (PowerSeries.coeff (R := ℚ) 1) :=
    reduction.codRestrict _ fun a => LinearMap.mem_ker.2 (coeff_one_reduction a)
  have hsurj : Function.Surjective f := fun g =>
    ⟨wheelSeries g, Subtype.ext (reduction_wheelSeries (LinearMap.mem_ker.1 g.2))⟩
  have hker : reducedIdeal.restrictScalars ℚ = LinearMap.ker f := by
    ext a
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker]
    constructor
    · intro ha
      exact Subtype.ext (reduction_eq_zero_of_mem ha)
    · intro ha
      have h0 : reduction a = 0 := congrArg Subtype.val ha
      have h := sub_wheelSeries_reduction_mem a
      rwa [h0, wheelSeries_zero, sub_zero] at h
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv ℚ reducedIdeal).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ f.quotKerEquivOfSurjective hsurj, fun a => rfl⟩

end Completion

end ArrowSpace

end WKnot