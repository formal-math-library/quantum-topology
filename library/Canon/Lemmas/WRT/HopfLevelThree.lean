/-
The coloured bracket at level 3 of the framed diagrams on the two-crossing diagram of the Hopf link.
-/
import Canon.WRT.Bracket
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.WittenValue
import Canon.Lemmas.Diagram.HopfProjection

/-!
# Level 3 on the diagram of the Hopf link

On the standard diagram of the Hopf link with two crossings both components have writhe `0`, so a
framing `f` is drawn by the diagram with `f` full twists added to each component.  At level `3`
the Kirby colour is `1 + ⟨e_1⟩ e_1`; the coloured bracket is the sum over the four sublinks, the
empty link, the two circles and the Hopf diagram itself, whose bracket is `-δ (A⁴ + A⁻⁴)` with
`δ = -A² - A⁻²` the value of a circle.

## Main results

* `WRT.component_hopfCode`, `WRT.linking_hopfCode`, `WRT.stateProfile_hopfCode`: the components,
  linking numbers and states of the diagram.
* `WRT.bracketAt_hopfCode`: its Kauffman bracket.
* `WRT.colouredSum_three_hopfCode`: the coloured bracket at level `3` of the diagram with the
  framings `f`: `1 + δ² (μ^(f X) + μ^(f Y)) - δ³ (A⁴ + A⁻⁴) μ^(f X + f Y)`, with `μ = -A³`.
* `WRT.card_component_hopfCode`, `WRT.rank_framedLinkingMatrix_hopfCode`: the diagram has two
  components, and its linking matrix with the framings `f`, `f X * f Y ≠ 1`, has rank `2`.
* `WRT.diagramInvariant_three_hopfCode`: at a primitive twelfth root of unity, for framings with
  `f X * f Y < 1`, the surgery formula gives `(1 + μ^(f X) + μ^(f Y) - μ^(f X + f Y)) / 2`.
-/

open Polynomial

namespace WRT

open Diagram Diagram.Example

set_option maxRecDepth 100000 in
/-- The Hopf diagram has two components, the one through the dart `0` of the first crossing and
the one through its dart `1`. -/
theorem component_hopfCode :
    hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) ≠
        hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4)) ∧
      ∀ c : hopfCode.Component, c = hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) ∨
        c = hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by
  decide

set_option maxRecDepth 100000 in
/-- In the Hopf diagram, directed so that both crossings are negative, the two components have
linking number `-1`, and each has writhe `0`. -/
theorem linking_hopfCode :
    ∀ a b, hopfCode.linking hopfCodeOrientation a b = if a = b then 0 else -1 := by
  decide

set_option maxRecDepth 100000 in
/-- The states of the Hopf diagram, and of its two cables with one component removed, which are
circles without crossings. -/
theorem stateProfile_hopfCode :
    LinkPoly.stateProfile hopfCode = {(0, 2), (1, 1), (1, 1), (2, 2)} ∧
      (hopfCode.cable fun c =>
        if c = hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0).numCrossings = 0 ∧
      LinkPoly.stateProfile (hopfCode.cable fun c =>
        if c = hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0) = {(0, 1)} ∧
      (hopfCode.cable fun c =>
        if c = hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1).numCrossings = 0 ∧
      LinkPoly.stateProfile (hopfCode.cable fun c =>
        if c = hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1) = {(0, 1)} := by
  decide

variable {R : Type*} [CommRing R]

/-- The Kauffman bracket of the Hopf diagram is `-δ (A⁴ + A⁻⁴)`, where `δ = -A² - A⁻²` is the
value of a circle. -/
theorem bracketAt_hopfCode (A : Rˣ) :
    LinkPoly.bracketAt A hopfCode =
      -((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * ((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4)) := by
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hn2 : hopfCode.numCrossings = 2 := rfl
  rw [LinkPoly.bracketAt_eq_sum_stateProfile, stateProfile_hopfCode.1, hn2]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  norm_num
  linear_combination (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2 +
    2 * (A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) + 2 * (A : R) * ((A⁻¹ : Rˣ) : R) ^ 3) * hAB

/-- The coloured bracket at level `3` of the Hopf diagram with the framings `f` is
`1 + δ² (μ^(f X) + μ^(f Y)) - δ³ (A⁴ + A⁻⁴) μ^(f X + f Y)`, where `δ = -A² - A⁻²` is the value of
a circle, `μ = -A³` is the twist factor and `X`, `Y` are the two components. -/
theorem colouredSum_three_hopfCode [Nontrivial R] (A : Rˣ) (f : hopfCode.Component → ℤ) :
    colouredSum A (Finset.range 2) hopfCode hopfCodeOrientation f =
      1 + (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 *
          ((((-A ^ 3) ^ f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) : Rˣ) : R) +
            (((-A ^ 3) ^ f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) : Rˣ) : R)) -
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 3 * ((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) *
          (((-A ^ 3) ^ (f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) +
            f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4)))) : Rˣ) : R) := by
  obtain ⟨hXY, hall⟩ := component_hopfCode
  obtain ⟨-, hc1, hP1, hc2, hP2⟩ := stateProfile_hopfCode
  have b1 : LinkPoly.bracketAt A (hopfCode.cable fun c =>
      if c = hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0) =
        -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP1, hc1]
    simp
  have b2 : LinkPoly.bracketAt A (hopfCode.cable fun c =>
      if c = hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1) =
        -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP2, hc2]
    simp
  have hcol : ∀ k : ℤ, twistedColor A (Finset.range 2) k =
      C (1 : R) + C ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (((-A ^ 3) ^ k : Rˣ) : R)) * X := by
    intro k
    have h0 : twistFactor A 0 = 1 := by simp [twistFactor]
    have h1 : twistFactor A 1 = -A ^ 3 := by simp [twistFactor]
    unfold twistedColor
    rw [Finset.sum_range_succ, Finset.sum_range_one, neg_sq_sub_inv_sq, h0, h1]
    simp
  unfold colouredSum
  simp only [linking_hopfCode, if_true, sub_zero, hcol]
  rw [LinkPoly.multiBracketAt_linear_of_two A hopfCode hXY hall (fun _ => 1)
    (fun c => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (((-A ^ 3) ^ f c : Rˣ) : R)), b1, b2,
    bracketAt_hopfCode, zpow_add, Units.val_mul]
  ring

/-- The linking matrix of the Hopf diagram with the framings `f`, with `f X * f Y < 1`, has one
positive and one negative eigenvalue: its determinant `f X * f Y - 1` is negative. -/
theorem inertia_framedLinkingMatrix_hopfCode (f : hopfCode.Component → ℤ)
    (hf : f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
      f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) < 1) :
    ((framedLinkingMatrix hopfCode hopfCodeOrientation f).map (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((framedLinkingMatrix hopfCode hopfCodeOrientation f).map
        (Int.cast : ℤ → ℝ)).negInertia = 1 := by
  obtain ⟨hXY, hall⟩ := component_hopfCode
  refine Matrix.posInertia_negInertia_of_card_two_of_det_neg ?_ ?_ ?_
  · refine Matrix.IsHermitian.ext fun a b => ?_
    by_cases hab : a = b
    · subst hab
      simp
    · simp [framedLinkingMatrix, linking_hopfCode, hab, Ne.symm hab]
  · rw [← Finset.card_univ]
    refine Finset.card_eq_two.2 ⟨_, _, hXY, ?_⟩
    ext c
    simpa using hall c
  · rw [Matrix.det_of_two _ hXY hall]
    simp only [Matrix.map_apply, framedLinkingMatrix, Matrix.of_apply, if_true, if_neg hXY,
      if_neg (Ne.symm hXY), linking_hopfCode]
    have h : ((f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
        f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) : ℤ) : ℝ) < 1 := by
      exact_mod_cast hf
    push_cast at h ⊢
    linarith

/-- The Hopf diagram has two components. -/
theorem card_component_hopfCode : Fintype.card hopfCode.Component = 2 := by
  obtain ⟨hXY, hall⟩ := component_hopfCode
  rw [← Finset.card_univ]
  refine Finset.card_eq_two.2 ⟨_, _, hXY, ?_⟩
  ext c
  simpa using hall c

/-- The linking matrix of the Hopf diagram with the framings `f`, with `f X * f Y ≠ 1`, has
rank `2`: its determinant `f X * f Y - 1` is not zero. -/
theorem rank_framedLinkingMatrix_hopfCode (f : hopfCode.Component → ℤ)
    (hf : f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
      f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) ≠ 1) :
    ((framedLinkingMatrix hopfCode hopfCodeOrientation f).map (Int.cast : ℤ → ℝ)).rank = 2 := by
  obtain ⟨hXY, hall⟩ := component_hopfCode
  rw [← card_component_hopfCode]
  refine Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ?_))
  rw [Matrix.det_of_two _ hXY hall]
  simp only [Matrix.map_apply, framedLinkingMatrix, Matrix.of_apply, if_true, if_neg hXY,
    if_neg (Ne.symm hXY), linking_hopfCode]
  have h : ((f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
      f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) : ℤ) : ℝ) ≠ 1 := by
    exact_mod_cast hf
  push_cast at h ⊢
  intro h0
  exact h (by linarith)

/-- At level `3` and a primitive twelfth root of unity `A`, the surgery formula on the Hopf
diagram with the framings `f`, with `f X * f Y < 1`, gives
`(1 + μ^(f X) + μ^(f Y) - μ^(f X + f Y)) / 2`, where `μ = -A³`: the circle has the value `-1`,
the linking matrix has one positive and one negative eigenvalue, and the product of the values
of the Kirby colour on the unknots with framing `1` and `-1` is `2`. -/
theorem diagramInvariant_three_hopfCode {K : Type*} [Field K] (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) 12) (f : hopfCode.Component → ℤ)
    (hf : f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
      f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) < 1) :
    diagramInvariant A 3 hopfCode hopfCodeOrientation f =
      (1 + (((-A ^ 3) ^ f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) : Kˣ) : K) +
          (((-A ^ 3) ^ f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4))) : Kˣ) : K) -
        (((-A ^ 3) ^ (f (hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) +
          f (hopfCode.componentOf ((0 : Fin 2), (1 : ZMod 4)))) : Kˣ) : K)) / 2 := by
  obtain ⟨hp, hn⟩ := inertia_framedLinkingMatrix_hopfCode f hf
  have hδ := loopValue_of_isPrimitiveRoot_twelve A hA
  have hAB : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  have h4 : (A : K) ^ 4 + ((A⁻¹ : Kˣ) : K) ^ 4 = -1 := by
    linear_combination (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 - 1) * hδ -
      (2 * ((A : K) * ((A⁻¹ : Kˣ) : K)) + 2) * hAB
  have hmul := colouredStabilizer_one_mul_neg_one A (r := 3) (by norm_num) hA
  have h0 : colouredStabilizer A (Finset.range (3 - 1)) 0 = 2 := by
    rw [colouredStabilizer_three A hA 0]
    norm_num
  have e3 : (3 - 1 : ℕ) = 2 := rfl
  unfold diagramInvariant
  rw [if_neg (by norm_num), hp, hn, pow_one, pow_one, hmul, h0, e3, colouredSum_three_hopfCode,
    hδ, h4]
  congr 1
  ring

end WRT
