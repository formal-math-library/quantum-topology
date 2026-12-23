import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Frame

/-!
# The exterior derivative as frame operators

In the invariant frame a form of degree zero, one, two or three with values in the Lie algebra is
a function with values in the fibre, in triples of it, again in triples (the component `c` being
the value on the frame vectors `c + 1`, `c + 2`) or in the fibre. The exterior derivatives are
three operators with constant coefficients.

## Main results

* `Canon.EquivariantForm.dZero`, `Canon.EquivariantForm.dOne`, `Canon.EquivariantForm.dTwo`
* `Canon.EquivariantForm.dOne_formalAdjoint_apply`
-/

noncomputable section

open Set Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Canon.EquivariantForm

/-- Triples of elements of the fibre. -/
abbrev Triple : Type := PiLp 2 fun _ : Fin 3 => Fibre

/-- The projection of a triple to a component. -/
abbrev component (c : Fin 3) : Triple →L[ℝ] Fibre := PiLp.proj 2 (fun _ : Fin 3 => Fibre) c

/-- The triple with the given components. -/
def tripleOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 3 → E →L[ℝ] Fibre) : E →L[ℝ] Triple :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => Fibre)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi L)

/-- The components of a triple. -/
@[simp]
theorem tripleOf_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Fin 3 → E →L[ℝ] Fibre) (x : E) (c : Fin 3) : tripleOf L x c = L c x := rfl

/-- The exterior derivative of functions in the frame. -/
def dZero : FrameOperator Fibre Triple where
  lead a := tripleOf fun c => if c = a then ContinuousLinearMap.id ℝ Fibre else 0
  zeroth := tripleOf frameShift

/-- The exterior derivative of one-forms in the frame. -/
def dOne : FrameOperator Triple Triple where
  lead a := tripleOf fun c =>
    (if c + 1 = a then component (c + 2) else 0) - if c + 2 = a then component (c + 1) else 0
  zeroth := tripleOf fun c =>
    (frameShift (c + 1) - (if c + 1 = 2 then (1 : ℝ) else 0) •
        ContinuousLinearMap.id ℝ Fibre).comp (component (c + 2)) -
      (frameShift (c + 2) - (if c + 2 = 2 then (1 : ℝ) else 0) •
        ContinuousLinearMap.id ℝ Fibre).comp (component (c + 1))

/-- The exterior derivative of two-forms in the frame. -/
def dTwo : FrameOperator Triple Fibre where
  lead := component
  zeroth := ∑ c, (frameShift c).comp (component c) - (2 : ℝ) • component 2

/-- The frame derivative of a component is the component of the derivative. -/
theorem component_frameDeriv {f : Space → Triple} {v : Space} (hf : DifferentiableAt ℝ f v)
    (a c : Fin 3) : (frameDeriv a f v) c = frameDeriv a (fun w => f w c) v := by
  have h : HasFDerivAt (fun w => f w c) ((component c).comp (fderiv ℝ f v)) v :=
    (component c).hasFDerivAt.comp v hf.hasFDerivAt
  simp [frameDeriv, h.fderiv]

/-- The derivative of a function in components. -/
theorem dZero_apply (f : Space → Fibre) (v : Space) (c : Fin 3) :
    dZero.apply f v c = frameDeriv c f v + frameShift c (f v) := by
  simp [dZero, FrameOperator.apply, Fin.sum_univ_three]
  fin_cases c <;> simp

/-- The derivative of a one-form in components. -/
theorem dOne_apply {V : Space → Triple} {v : Space} (hV : DifferentiableAt ℝ V v) (c : Fin 3) :
    dOne.apply V v c =
      frameDeriv (c + 1) (fun w => V w (c + 2)) v + frameShift (c + 1) (V v (c + 2)) -
        (if c + 1 = 2 then (1 : ℝ) else 0) • V v (c + 2) -
      (frameDeriv (c + 2) (fun w => V w (c + 1)) v + frameShift (c + 2) (V v (c + 1)) -
        (if c + 2 = 2 then (1 : ℝ) else 0) • V v (c + 1)) := by
  simp [dOne, FrameOperator.apply, Fin.sum_univ_three, ← component_frameDeriv hV]
  fin_cases c <;> simp <;> abel

/-- The derivative of a two-form in components. -/
theorem dTwo_apply {W : Space → Triple} {v : Space} (hW : DifferentiableAt ℝ W v) :
    dTwo.apply W v =
      ∑ c, (frameDeriv c (fun w => W w c) v + frameShift c (W v c)) - (2 : ℝ) • W v 2 := by
  simp [dTwo, FrameOperator.apply, Finset.sum_add_distrib, component_frameDeriv hW]
  abel

/-- The adjoint of the derivative of functions. -/
theorem dZero_formalAdjoint_apply {V : Space → Triple} {v : Space}
    (hV : DifferentiableAt ℝ V v) :
    dZero.formalAdjoint.apply V v =
      ∑ a, (-frameDeriv a (fun w => V w a) v + ContinuousLinearMap.adjoint (frameShift a) (V v a)) +
        (2 : ℝ) • V v 2 := by
  refine ext_inner_right ℝ fun x => ?_
  simp [dZero, FrameOperator.apply, FrameOperator.formalAdjoint, inner_add_left,
    inner_neg_left, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, inner_smul_left,
    Fin.sum_univ_three, ← component_frameDeriv hV]
  ring

/-- The adjoint of the derivative of one-forms, paired with a triple. -/
theorem dOne_formalAdjoint_apply {W : Space → Triple} {v : Space}
    (hW : DifferentiableAt ℝ W v) (b : Fin 3) :
    dOne.formalAdjoint.apply W v b =
      frameDeriv (b + 1) (fun w => W w (b + 2)) v - frameDeriv (b + 2) (fun w => W w (b + 1)) v +
        ContinuousLinearMap.adjoint (frameShift (b + 2)) (W v (b + 1)) -
        ContinuousLinearMap.adjoint (frameShift (b + 1)) (W v (b + 2)) +
        ((if b + 2 = 2 then (1 : ℝ) else 0) • W v (b + 1) -
          (if b + 1 = 2 then (1 : ℝ) else 0) • W v (b + 2)) := by
  refine ext_inner_right ℝ fun x => ?_
  rw [show ⟪dOne.formalAdjoint.apply W v b, x⟫ =
      ⟪dOne.formalAdjoint.apply W v, tripleOf (fun c =>
        if c = b then ContinuousLinearMap.id ℝ Fibre else 0) x⟫ by
    rw [PiLp.inner_apply (dOne.formalAdjoint.apply W v), Fin.sum_univ_three]
    fin_cases b <;> simp only [tripleOf_apply] <;> simp]
  simp [dOne, FrameOperator.apply, FrameOperator.formalAdjoint, inner_add_left, inner_sub_left,
    inner_neg_left, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply,
    inner_smul_left, Fin.sum_univ_three, ← component_frameDeriv hW, inner_sub_right]
  fin_cases b <;> simp <;> ring

end Canon.EquivariantForm

end
