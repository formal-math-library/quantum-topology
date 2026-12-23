import Canon.Lemmas.Jacobi.Wheeling.Kernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.OpenCircle
import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.BaseChange

/-!
# Change of coefficients of the kernel of the Wheeling theorem

The change of coefficients of Jacobi diagrams respects the products and the opening of a circle.
So it sends the wheels element and the kernel `Ω(x) · exp X`, which have rational coefficients,
to themselves.

## Main results

* `SkeinStructure.LoopExpansion.baseChange_stack_mul`,
  `SkeinStructure.LoopExpansion.baseChange_union`: products.
* `SkeinStructure.LoopExpansion.baseChange_component_wheelsElement`,
  `SkeinStructure.LoopExpansion.baseChange_component_kernel`: the two series.
* `SkeinStructure.LoopExpansion.baseChange_openCircle`: opening a circle.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace

namespace SkeinStructure.LoopExpansion

section ring

variable {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K) {S : Type} [DecidableEq S]
  {κ κ' : S → SiteKind}

/-- The change of coefficients commutes with placing an open diagram at a colour. -/
theorem baseChange_union [Invertible (2 : R)] [Invertible (2 : K)] (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (c : OpenSpace R)
    (x : TangleSpace R κ) :
    baseChange φ κ (union R κ s hs c x) =
      union K κ s hs (baseChange φ _ c) (baseChange φ κ x) := by
  induction c using induction_on with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hof D =>
    induction x using induction_on with
    | h0 => simp only [map_zero]
    | hof E => rw [union_of_of, baseChange_of, baseChange_of, baseChange_of, union_of_of]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, map_smulₛₗ, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, ha]

omit [DecidableEq S] in
/-- The change of coefficients commutes with the stacking product. -/
theorem baseChange_stack_mul [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    (x y : TangleSpace R κ) :
    baseChange φ κ (x * y) = baseChange φ κ x * baseChange φ κ y := by
  induction x using induction_on with
  | h0 => simp only [zero_mul, map_zero]
  | hof D =>
    induction y using induction_on with
    | h0 => simp only [mul_zero, map_zero]
    | hof E => rw [of_mul_of, baseChange_of, baseChange_of, baseChange_of, of_mul_of]
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]
    | hsmul r x hx => simp only [mul_smul_comm, map_smulₛₗ, hx]
  | hadd x z hx hz => simp only [add_mul, map_add, hx, hz]
  | hsmul r x hx => simp only [smul_mul_assoc, map_smulₛₗ, hx]

/-- The change of coefficients commutes with the opening of a circle. -/
theorem baseChange_openCircle [Invertible (2 : R)] [Invertible (2 : K)] {x : S}
    (h : IsOpening x κ κ') (f : TangleSpace R κ') :
    baseChange φ κ (openCircle R h f) = openCircle K h (baseChange φ κ' f) := by
  induction f using induction_on with
  | h0 => simp only [map_zero]
  | hof D => rw [openCircle_of, baseChange_of, baseChange_of, openCircle_of]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, map_smulₛₗ, ha]

end ring

section field

variable {L : Type*} [Field L] [CharZero L]

local instance : Invertible (2 : L) := invertibleOfNonzero two_ne_zero

/-- The change of coefficients of open diagrams is multiplicative. -/
theorem baseChange_openSpace_mul (a b : OpenSpace ℚ) :
    baseChange (algebraMap ℚ L) _ (a * b) =
      baseChange (algebraMap ℚ L) _ a * baseChange (algebraMap ℚ L) _ b :=
  baseChange_union _ _ _ a b

/-- **The wheels element has rational coefficients.** -/
theorem baseChange_component_wheelsElement (d : ℕ) :
    baseChange (algebraMap ℚ L) _ (GradedCompletion.component _ d (wheelsElement ℚ)) =
      GradedCompletion.component _ d (wheelsElement L) := by
  have hpow : ∀ {x : GradedCompletion (degreePart ℚ fun _ : Unit => SiteKind.asterisk)}
      {y : GradedCompletion (degreePart L fun _ : Unit => SiteKind.asterisk)},
      (∀ e, baseChange (algebraMap ℚ L) _ (GradedCompletion.component _ e x) =
        GradedCompletion.component _ e y) → ∀ n e,
      baseChange (algebraMap ℚ L) _ (GradedCompletion.component _ e (x ^ n)) =
        GradedCompletion.component _ e (y ^ n) := by
    intro x y h n
    induction n with
    | zero =>
      intro e
      rw [pow_zero, pow_zero, GradedCompletion.component_one, GradedCompletion.component_one]
      split_ifs
      · exact baseChange_of _ _ _
      · exact map_zero _
    | succ n ih =>
      intro e
      rw [pow_succ, pow_succ, GradedCompletion.component_mul, GradedCompletion.component_mul,
        map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [baseChange_openSpace_mul, ih, h]
  rw [wheelsElement, wheelsElement, GradedCompletion.component_exp,
    GradedCompletion.component_exp, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smulₛₗ]
  congr 1
  · refine hpow (fun e => ?_) n d
    show baseChange (algebraMap ℚ L) _
        (PowerSeries.coeff e (PowerSeries.mk fun m =>
          algebraMap ℚ ℚ (modifiedBernoulli m) • wheel ℚ m)) =
      PowerSeries.coeff e (PowerSeries.mk fun m =>
        algebraMap ℚ L (modifiedBernoulli m) • wheel L m)
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_smulₛₗ]
    congr 1
    exact baseChange_of _ _ _

variable {S : Type} [DecidableEq S] {κ : S → SiteKind}
  [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- **The kernel of the Wheeling theorem has rational coefficients.** -/
theorem baseChange_component_kernel (z x : S) (hzx : z ≠ x) (hx : κ x = SiteKind.asterisk)
    (d : ℕ) :
    baseChange (algebraMap ℚ L) κ
        (GradedCompletion.component (degreePart ℚ κ) d (kernel ℚ κ z x hzx hx)) =
      GradedCompletion.component (degreePart L κ) d (kernel L κ z x hzx hx) := by
  rw [component_kernel, component_kernel, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [baseChange_stack_mul, map_smulₛₗ, baseChange_of, colourHom_apply, colourHom_apply,
    baseChange_union, baseChange_component_wheelsElement]
  congr 2
  · rw [stack_one_def, stack_one_def, baseChange_of]
  · rw [map_inv₀, map_natCast]

end field

end SkeinStructure.LoopExpansion

end
