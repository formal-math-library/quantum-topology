import Canon.Lemmas.WKnot.WeightWheel
import Canon.WKnot.Expansion
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The reduction of the graded completion to power series in one variable

The map from the graded completion of the space of arrow diagrams to the power series in `x`
that sends the arrow to `0` and the wheel with `k ≠ 1` spokes to `x ^ k`: in every degree,
the weight system followed by the evaluation `X 0 = 0`, `X i = 1` for `i ≥ 1`. It is
multiplicative and vanishes on the relations of the reduced space.
-/

namespace WKnot

namespace ArrowSpace

/-- The evaluation of polynomials at `X 0 = 0` and `X i = 1` for `i ≥ 1`. -/
noncomputable def wheelEval : MvPolynomial ℕ ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun i : ℕ => if i = 0 then (0 : ℚ) else 1

theorem wheelEval_X_zero : wheelEval (MvPolynomial.X 0) = 0 := by
  rw [wheelEval, MvPolynomial.aeval_X, if_pos rfl]

theorem wheelEval_X_succ (k : ℕ) : wheelEval (MvPolynomial.X (k + 1)) = 1 := by
  rw [wheelEval, MvPolynomial.aeval_X, if_neg (Nat.succ_ne_zero k)]

/-- The evaluation of a monomial: its coefficient if it does not contain `X 0`, and zero if
it does. -/
theorem wheelEval_monomial (d : ℕ →₀ ℕ) (c : ℚ) :
    wheelEval (MvPolynomial.monomial d c) = if d 0 = 0 then c else 0 := by
  rw [wheelEval, MvPolynomial.aeval_monomial, Finsupp.prod]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    · rfl
    · intro i hi
      have hi0 : i ≠ 0 := fun e => (Finsupp.mem_support_iff.1 hi) (e ▸ h)
      rw [if_neg hi0, one_pow]
  · rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.2 h), mul_zero]
    rw [if_pos rfl, zero_pow h]

/-- The evaluation kills the polynomials that are homogeneous of degree one: they are
multiples of `X 0`. -/
theorem wheelEval_eq_zero_of_isWeightedHomogeneous_one {p : MvPolynomial ℕ ℚ}
    (h : MvPolynomial.IsWeightedHomogeneous (fun i : ℕ => i + 1) p 1) : wheelEval p = 0 := by
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [wheelEval_monomial, if_neg]
  intro h0
  have hw := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum] at hw
  by_cases hs : d.support = ∅
  · rw [hs, Finset.sum_empty] at hw
    exact zero_ne_one hw
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hs
    have hi0 : i ≠ 0 := fun e => (Finsupp.mem_support_iff.1 hi) (e ▸ h0)
    have hle := Finset.single_le_sum (f := fun j => d j • (j + 1)) (fun j _ => Nat.zero_le _) hi
    rw [hw] at hle
    have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    have : 2 ≤ d i • (i + 1) := by
      rw [smul_eq_mul]
      calc 2 = 1 * 2 := rfl
        _ ≤ d i * (i + 1) := Nat.mul_le_mul hdi (by omega)
    omega

/-- The evaluation of the weight of a wheel with `k ≠ 1` spokes is `1`. -/
theorem wheelEval_weightSystem_wheelClass {k : ℕ} (hk : k ≠ 1) :
    wheelEval (weightSystem (wheelClass k)) = 1 := by
  match k, hk with
  | 0, _ => rw [wheelClass_zero, map_one, map_one]
  | 1, hk => exact absurd rfl hk
  | k + 2, _ => rw [weightSystem_wheelClass, wheelEval_X_succ]

namespace Completion

/-- The reduction map: the coefficient of `x ^ m` is the evaluation of the weight of the term
of degree `m`. -/
noncomputable def reduction : Completion →ₗ[ℚ] PowerSeries ℚ where
  toFun a := PowerSeries.mk fun m => wheelEval (weightSystem (a m : ArrowSpace))
  map_add' a b := by
    ext m
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Completion.add_apply, Submodule.coe_add, map_add, map_add]
  map_smul' c a := by
    ext m
    rw [RingHom.id_apply, PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      Completion.smul_apply, Submodule.coe_smul, map_smul, map_smul]

theorem coeff_reduction (a : Completion) (m : ℕ) :
    PowerSeries.coeff m (reduction a) = wheelEval (weightSystem (a m : ArrowSpace)) :=
  PowerSeries.coeff_mk m fun m => wheelEval (weightSystem (a m : ArrowSpace))

theorem reduction_mul (a b : Completion) : reduction (a * b) = reduction a * reduction b := by
  ext m
  rw [coeff_reduction, PowerSeries.coeff_mul]
  have h : ((a * b) m : ArrowSpace) =
      ∑ p ∈ Finset.antidiagonal m, (a p.1 : ArrowSpace) * (b p.2 : ArrowSpace) :=
    Completion.coe_mul_apply a b m
  rw [h, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, map_mul, coeff_reduction, coeff_reduction]

theorem reduction_arrow : reduction arrow = 0 := by
  ext m
  rw [coeff_reduction, coe_arrow_apply, map_zero]
  split_ifs
  · rw [weightSystem_arrowClass, wheelEval_X_zero]
  · rw [map_zero, map_zero]

theorem reduction_wheel {k : ℕ} (hk : k ≠ 1) : reduction (wheel k) = PowerSeries.X ^ k := by
  ext m
  rw [coeff_reduction, coe_wheel_apply, PowerSeries.coeff_X_pow]
  split_ifs
  · exact wheelEval_weightSystem_wheelClass hk
  · rw [map_zero, map_zero]

/-- The series of wheels of a power series `∑ c_k x ^ k`: the element `∑ c_k w_k` of the graded
completion, whose term of degree `m` is `c_m` times the wheel with `m` spokes. -/
noncomputable def wheelSeries (f : PowerSeries ℚ) : Completion :=
  fun m => PowerSeries.coeff m f • wheel m m

/-- The reduction of a series of wheels without linear term is the series. -/
theorem reduction_wheelSeries {f : PowerSeries ℚ} (hf : PowerSeries.coeff 1 f = 0) :
    reduction (wheelSeries f) = f := by
  ext m
  have h : (wheelSeries f m : ArrowSpace) = PowerSeries.coeff m f • wheelClass m := by
    rw [wheelSeries, Submodule.coe_smul, coe_wheel_apply, if_pos rfl]
  rw [coeff_reduction, h, map_smul, map_smul, smul_eq_mul]
  by_cases hm : m = 1
  · subst hm
    rw [hf, zero_mul]
  · rw [wheelEval_weightSystem_wheelClass hm, mul_one]

/-- A reduction has no linear term. -/
theorem coeff_one_reduction (a : Completion) : PowerSeries.coeff 1 (reduction a) = 0 := by
  rw [coeff_reduction]
  exact wheelEval_eq_zero_of_isWeightedHomogeneous_one (isWeightedHomogeneous_weightSystem (a 1).2)

/-- The elements of the graded completion whose reduction vanishes form a two-sided ideal. -/
noncomputable def reductionKer : TwoSidedIdeal Completion :=
  TwoSidedIdeal.mk' {a | reduction a = 0} (map_zero reduction)
    (fun {x y} (hx : reduction x = 0) (hy : reduction y = 0) =>
      show reduction (x + y) = 0 by rw [map_add, hx, hy, add_zero])
    (fun {x} (hx : reduction x = 0) => show reduction (-x) = 0 by rw [map_neg, hx, neg_zero])
    (fun {x y} (hy : reduction y = 0) =>
      show reduction (x * y) = 0 by rw [reduction_mul, hy, mul_zero])
    (fun {x y} (hx : reduction x = 0) =>
      show reduction (x * y) = 0 by rw [reduction_mul, hx, zero_mul])

theorem mem_reductionKer {a : Completion} : a ∈ reductionKer ↔ reduction a = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem isClosed_reductionKer : IsClosed (reductionKer : Set Completion) := by
  have e : (reductionKer : Set Completion) =
      ⋂ m : ℕ, (fun a : Completion => a m) ⁻¹'
        {x | wheelEval (weightSystem (x : ArrowSpace)) = 0} := by
    ext a
    rw [SetLike.mem_coe, mem_reductionKer, Set.mem_iInter]
    constructor
    · intro h m
      have := coeff_reduction a m
      rw [h, map_zero] at this
      exact this.symm
    · intro h
      ext m
      rw [coeff_reduction, map_zero]
      exact h m
  rw [e]
  exact isClosed_iInter fun m => ⟨isLocallyConstant_apply m _ᶜ⟩

/-- The reduction vanishes on the ideal of the relations of the reduced space. -/
theorem reduction_eq_zero_of_mem {a : Completion} (ha : a ∈ reducedIdeal) :
    reduction a = 0 := by
  have h : TwoSidedIdeal.span ({arrow} ∪
      {x | ∃ k l : ℕ, k ≠ 1 ∧ l ≠ 1 ∧ x = wheel k * wheel l - wheel (k + l)}) ≤
      reductionKer := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro x (rfl | ⟨k, l, hk, hl, rfl⟩)
    · exact mem_reductionKer.2 reduction_arrow
    · refine mem_reductionKer.2 ?_
      rw [map_sub, reduction_mul, reduction_wheel hk, reduction_wheel hl,
        reduction_wheel (by omega : k + l ≠ 1), pow_add, sub_self]
  have hsub : (reducedIdeal : Set Completion) ⊆ reductionKer :=
    closure_minimal (fun x hx => h hx) isClosed_reductionKer
  exact mem_reductionKer.1 (hsub ha)

end Completion

end ArrowSpace

end WKnot
