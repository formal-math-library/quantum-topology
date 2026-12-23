/-
Multiplication by functions of the residual fields alone.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorSquare
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SquareKernel
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualAnticommute
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic

/-!
# Functions of the residual fields as factors

A functional that vanishes on every list with a composite field and has degree zero passes the
boundary operator.  The exponential of the residual action of a space of residual fields is one.

## Main definitions

* `QuantisationTheory.BVBFV.IsResidualOnly`: the functional sees no composite field.

## Main results

* `QuantisationTheory.BVBFV.boundaryOperator_mul_left`
* `QuantisationTheory.BVBFV.isResidualOnly_exp_residualAction`
* `QuantisationTheory.BVBFV.hasDegree_exp_residualAction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section General

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R] {p : W.Point → Prop}

/-- The entries of a list are those of the two parts of a division. -/
theorem mem_or_mem_of_mem_splits {l : List W.Point} {s : List W.Point × List W.Point × R}
    (hs : s ∈ splits R l) {x : W.Point} (hx : x ∈ l) : x ∈ s.1 ∨ x ∈ s.2.1 := by
  induction l generalizing s with
  | nil => exact absurd hx List.not_mem_nil
  | cons y l ih =>
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      exacts [Or.inl List.mem_cons_self, Or.inr List.mem_cons_self]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> rcases ih ht hx with h | h <;> simp [h]

/-- A product of functionals that vanish at marked entries vanishes there. -/
theorem mul_eq_zero_of_marked {f g : List W.Point → R} (hf : ∀ l, (∃ x ∈ l, p x) → f l = 0)
    (hg : ∀ l, (∃ x ∈ l, p x) → g l = 0) (l : List W.Point) (hl : ∃ x ∈ l, p x) :
    mul f g l = 0 := by
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
  obtain ⟨x, hx, hp⟩ := hl
  rcases mem_or_mem_of_mem_splits hs hx with h | h
  · rw [hf _ ⟨x, h, hp⟩, zero_mul, mul_zero]
  · rw [hg _ ⟨x, h, hp⟩, mul_zero, mul_zero]

/-- The powers of a functional that vanishes at marked entries vanish there. -/
theorem pow_eq_zero_of_marked {f : List W.Point → R} (hf : ∀ l, (∃ x ∈ l, p x) → f l = 0) :
    ∀ (m : ℕ) (l : List W.Point), (∃ x ∈ l, p x) → pow f m l = 0
  | 0, l, ⟨x, hx, _⟩ => if_neg (by have := List.length_pos_of_mem hx; omega)
  | m + 1, l, hl => mul_eq_zero_of_marked hf (pow_eq_zero_of_marked hf m) l hl

/-- The exponential of a functional that vanishes at marked entries vanishes there. -/
theorem exp_eq_zero_of_marked [Algebra ℝ R] {f : List W.Point → R}
    (hf : ∀ l, (∃ x ∈ l, p x) → f l = 0) (l : List W.Point) (hl : ∃ x ∈ l, p x) :
    exp f l = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [pow_eq_zero_of_marked (fun k hk => ?_) m l hl, smul_zero]
  obtain ⟨x, hx, _⟩ := id hk
  rw [if_neg (by have := List.length_pos_of_mem hx; omega)]
  exact hf k hk

/-- **A collapsing field that sees only marked entries passes a functional of degree zero of the
others.** -/
theorem collapseField_mul_left {κ : List W.Point → List (R × List W.Point)}
    (hκ : ∀ S, ∀ c ∈ κ S, c.2 = [] ∨ ∃ y, p y ∧ c.2 = [y]) {E F : List W.Point → R}
    (hE : ∀ l, (∃ x ∈ l, p x) → E l = 0) (hd : HasDegree 0 E) (l : List W.Point) :
    collapseField κ (mul E F) l = mul E (collapseField κ F) l := by
  have hins : ∀ S T, (listKernelValue (κ S) fun m => mul E F (m ++ T)) =
      splitSum (fun A B => E A * listKernelValue (κ S) fun m => F (m ++ B)) T := by
    intro S T
    simp only [← listKernelValue_const_mul, ← listKernelValue_splitSum]
    refine listKernelValue_congr fun c hc => ?_
    rcases hκ S c hc with h | ⟨y, hy, h⟩ <;> rw [h]
    · rfl
    · show splitSum (fun A B => E A * F B) (y :: T) = _
      rw [splitSum_cons]
      simp only [hE _ ⟨y, List.mem_cons_self, hy⟩, zero_mul]
      rw [show splitSum (fun _ _ : List W.Point => (0 : R)) T = 0 by simp [splitSum], zero_add]
      refine splitSum_congr fun A B _ => ?_
      by_cases hA : W.listDegree A = 0
      · simp [hA]
      · simp [hd A hA]
  calc collapseField κ (mul E F) l
      = splitSum (fun S T => listKernelValue (κ S) fun m => mul E F (m ++ T)) l := rfl
    _ = tripleSum (fun S A B => E A * listKernelValue (κ S) fun m => F (m ++ B)) l :=
        splitSum_congr fun S T _ => hins S T
    _ = tripleSum (fun A S B => E A * listKernelValue (κ S) fun m => F (m ++ B)) l := by
        rw [splitSum_swap]
        refine splitSum_congr fun A T _ => splitSum_congr fun S B _ => ?_
        by_cases hA : W.listDegree A = 0
        · simp [hA]
        · simp [hd A hA]
    _ = mul E (collapseField κ F) l := by
        simp only [tripleSum, splitSum_const_mul]
        rfl

/-- Agreement of the second factors to an order is kept by a product. -/
theorem agreeUpTo_mul {K : ℕ} (E : List W.Point → StateRing) {f g : List W.Point → StateRing}
    (h : ∀ l, AgreeUpTo K (f l) (g l)) (l : List W.Point) :
    AgreeUpTo K (mul E f l) (mul E g l) :=
  AgreeUpTo.list_sum _ fun _ _ => ((h _).mul_left _).mul_left _

end General

section Operator

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (G : GaugeData n M N)

/-- The functional vanishes on every list with a composite field. -/
def IsResidualOnly (E : List (G.variables ι).Point → StateRing) : Prop :=
  ∀ l, (∃ x ∈ l, CompositeIndex.block? x.1 ≠ none) → E l = 0

variable {G} [T2Space N] [CompactSpace N] [Fintype ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [Fintype ι] in
/-- **The boundary operator passes a function of the residual fields of degree zero.** -/
theorem boundaryOperator_mul_left (V : Interaction n M ι) (hA : IsClopen G.aPart) (hn : n ≠ 0)
    (oN : Manifold.Orientation (𝓡 n) N) {E F : List (G.variables ι).Point → StateRing}
    (hE : IsResidualOnly G E) (hd : HasDegree 0 E) (l : List (G.variables ι).Point) :
    boundaryOperator V G oN (mul E F) l = mul E (boundaryOperator V G oN F) l := by
  refine PowerSeries.ext fun K => ?_
  set c := constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1
  set D := boundaryMap (ι := ι) G hA
  have hpos : ∀ x : (G.variables ι).Point, CompositeIndex.block? x.1 ≠ none →
      ∀ y ∈ D.apply x, CompositeIndex.block? y.1 ≠ none := by
    intro x hx y hy
    obtain ⟨⟨b, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
    · exact absurd rfl hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
      obtain rfl := List.mem_singleton.1 he
      exact Option.some_ne_none _
  have hneg : ∀ x : (G.variables ι).Point, ¬CompositeIndex.block? x.1 ≠ none → D.apply x = [] := by
    intro x hx
    obtain ⟨⟨b, i, r⟩ | ⟨inA, I, q⟩, v⟩ := x
    · rfl
    · exact absurd (Option.some_ne_none _) hx
  have hDE : derivation D E = 0 :=
    funext (derivation_eq_zero_of_marked D hpos hneg hE)
  have htw : twist (-1) E = E := by
    funext m
    by_cases hm : (G.variables ι).listDegree m = 0
    · simp [twist, hm]
    · simp [twist, hd m hm]
  have hκ : ∀ S, ∀ e ∈ operatorKernel V G oN K S, e.2 = [] ∨
      ∃ y, CompositeIndex.block? (y : (G.variables ι).Point).1 ≠ none ∧ e.2 = [y] := by
    intro S e he
    rcases shape_of_mem_operatorKernel V G oN K he with h | ⟨inA, J, q, α, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨wordPoint inA J q α, by simp [CompositeIndex.block?], h⟩
  have hagree := agreeUpTo_boundaryOperator G hA V hn oN K
  rw [hagree (mul E F) l K le_rfl, agreeUpTo_mul E (hagree F) l K le_rfl]
  refine congrArg (PowerSeries.coeff K) ?_
  rw [derivation_mul, hDE, zero_mul', zero_add, htw, collapseField_mul_left hκ hE hd,
    show (fun m => c * derivation D F m + collapseField (operatorKernel V G oN K) F m) =
      c • derivation D F + collapseField (operatorKernel V G oN K) F from rfl,
    mul_add', mul_smul', Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end Operator

section Action

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [DecidableEq ι] (W : ResidualSpace P)

/-- The action on two residual coordinates, as a monomial. -/
theorem residualAction_pair_constant (x y : Bool × ι × W.Res) (v w : ℝ) :
    W.residualAction [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] =
      constantCoefficient (Complex.I * ((v * w * W.actionCoefficient x y : ℝ) : ℂ)) (-1) :=
  rfl

/-- The action is zero unless there are two residual coordinates. -/
theorem residualAction_eq_zero_of {l : List (W.gaugeData.variables ι).Point}
    (h : ∀ (x y : Bool × ι × W.Res) (v w : ℝ), l ≠ [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩]) :
    W.residualAction l = 0 := by
  match l with
  | [] => rfl
  | [_] => simp [ResidualSpace.residualAction]
  | [⟨Sum.inl x, v⟩, ⟨Sum.inl y, w⟩] => exact absurd rfl (h x y v w)
  | [⟨Sum.inr _, _⟩, _] => simp [ResidualSpace.residualAction]
  | [⟨Sum.inl _, _⟩, ⟨Sum.inr _, _⟩] => simp [ResidualSpace.residualAction]
  | _ :: _ :: _ :: _ => simp [ResidualSpace.residualAction]

/-- The action sees no composite field. -/
theorem isResidualOnly_residualAction : IsResidualOnly W.gaugeData (W.residualAction (ι := ι)) := by
  rintro l ⟨x, hx, hb⟩
  refine residualAction_eq_zero_of W fun a b v w h => ?_
  rw [h] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact hb rfl

/-- The exponential of the action sees no composite field. -/
theorem isResidualOnly_exp_residualAction :
    IsResidualOnly W.gaugeData (exp (W.residualAction (ι := ι))) :=
  exp_eq_zero_of_marked (isResidualOnly_residualAction W)

/-- The exponential of the action has degree zero. -/
theorem hasDegree_exp_residualAction : HasDegree 0 (exp (W.residualAction (ι := ι))) :=
  (hasDegree_residualAction W).exp

end Action

end QuantisationTheory.BVBFV
