import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspClass
import Mathlib.Analysis.RCLike.Basic

/-!
# Linearisation of the deformation equations

The scalars are real, or complex when every element of the group acts complex-linearly. Over them
the defect and the traces of the meridians are analytic near zero, with derivatives the coboundary
and the cusp classes.

## Main results

* `Canon.CoreCover.analyticAt_defect`
* `Canon.CoreCover.hasFDerivAt_defect`
* `Canon.CoreCover.hasFDerivAt_meridianTrace`
-/

noncomputable section

open Set Filter Asymptotics
open scoped MatrixGroups Matrix.Norms.Operator Topology

namespace Canon.CoreCover

open UpperHalfSpace3

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {n : ℕ}

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

variable (Γ 𝕜) in
/-- The scalars commute with the action of the group on the Lie algebra. -/
def ActsLinearly : Prop :=
  ∀ (γ : Γ) (a : 𝕜) (X : Sl2), Sl2.adjoint γ.1 (a • X) = a • Sl2.adjoint γ.1 X

/-- Every group acts real-linearly. -/
theorem actsLinearly_real : ActsLinearly Γ ℝ := fun γ a X => map_smul (Sl2.adjoint γ.1) a X

/-- A group of Poincaré extensions acts complex-linearly. -/
theorem actsLinearly_complex
    (hΓ : ∀ γ : Γ, ∃ A : SL(2, ℂ), γ.1 = toIsometryEquiv A) : ActsLinearly Γ ℂ := fun γ a X => by
  obtain ⟨A, hA⟩ := hΓ γ
  rw [hA, Sl2.adjoint_toIsometryEquiv_smul]

/-- A spread value as a continuous linear function of the values on base tuples. -/
def spreadL (hlin : ActsLinearly Γ 𝕜) (s : Fin (n + 1) → Γ × V) :
    (baseTuples Γ g h c r n → Sl2) →L[𝕜] Sl2 where
  toFun u := spread u s
  map_add' u v := congrFun (spread_add u v) s
  map_smul' a u := congrFun (spread_smul hlin a u) s
  cont := by
    by_cases hs : Meets g h c r s
    · simp only [spread_of_meets _ hs]
      exact (Sl2.adjoint (s 0).1.1).continuous.comp (continuous_apply _)
    · simp only [spread_of_not_meets _ hs]
      exact continuous_const

variable (g h c r n) in
/-- The coboundary on values on base tuples. -/
def coboundaryL (hlin : ActsLinearly Γ 𝕜) :
    (baseTuples Γ g h c r n → Sl2) →L[𝕜] (baseTuples Γ g h c r (n + 1) → Sl2) :=
  ContinuousLinearMap.pi fun s =>
    ∑ j : Fin (n + 2), (-1 : 𝕜) ^ (j : ℕ) • spreadL hlin (s.1 ∘ j.succAbove)

/-- The coboundary on values on base tuples is the coboundary of cochains. -/
theorem coboundaryL_apply (hlin : ActsLinearly Γ 𝕜) (u : baseTuples Γ g h c r n → Sl2)
    (s : baseTuples Γ g h c r (n + 1)) :
    coboundaryL g h c r n hlin u s = coboundary g h c r n (spread u) s.1 := by
  simp only [coboundaryL, coboundary, ContinuousLinearMap.pi_apply, LinearMap.coe_mk,
    AddHom.coe_mk, if_pos s.2.1, sum_apply, smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  show (-1 : 𝕜) ^ (j : ℕ) • spread u _ = _
  rcases (j : ℕ).even_or_odd with hj | hj <;> simp [hj.neg_one_pow]

/-- Spreading carries the coboundary on base tuples to the coboundary. -/
theorem spread_coboundaryL (hlin : ActsLinearly Γ 𝕜) (u : baseTuples Γ g h c r n → Sl2) :
    spread (coboundaryL g h c r n hlin u) = coboundary g h c r n (spread u) := by
  conv_rhs => rw [← spread_restrict (coboundary_mem_cochains (spread_mem_cochains u))]
  exact congrArg spread (funext (coboundaryL_apply hlin u))

/-- The sum of a spread cochain over a word as a continuous linear function. -/
def edgeSumL (hlin : ActsLinearly Γ 𝕜) (w : FreeGroup (Edge V Γ)) :
    (baseTuples Γ g h c r 1 → Sl2) →L[𝕜] Sl2 :=
  (FreeGroup.lift (fun e => Multiplicative.ofAdd (spreadL hlin ![e.1, e.2])) w).toAdd

/-- The linear sum over a word is the sum over the word. -/
theorem edgeSumL_apply (hlin : ActsLinearly Γ 𝕜) (u : baseTuples Γ g h c r 1 → Sl2)
    (w : FreeGroup (Edge V Γ)) : edgeSumL hlin w u = edgeSum (spread u) w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [edgeSumL, edgeSum]
  | of e =>
    rw [edgeSum_of]
    simp [edgeSumL]
    rfl
  | inv_of e ih =>
    rw [edgeSum_inv, ← ih]
    simp [edgeSumL]
  | mul v w hv hw =>
    rw [edgeSum_mul, ← hv, ← hw]
    simp [edgeSumL]

/-- The lower-left entry in a frame as a linear function. -/
def frameEntry (a : SL(2, ℂ)) : Sl2 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Sl2.adjoint (toIsometryEquiv a⁻¹) X 2
      map_add' := fun X Y => by simp
      map_smul' := fun z X => by
        rw [Sl2.adjoint_toIsometryEquiv_smul]
        rfl }

/-- The lower-left entry in a frame of a sum over a word is the class. -/
theorem frameEntry_edgeSum (a : SL(2, ℂ)) (x : (Fin 2 → Γ × V) → Sl2)
    (w : FreeGroup (Edge V Γ)) : frameEntry a (edgeSum x w) = cuspClass a x w :=
  rfl

/-- The trace against a translation in a frame reads the lower-left entry in the frame. -/
theorem trace_translation_conj_mul_toMatrix (a : SL(2, ℂ)) (w : ℂ) (X : Sl2) :
    ((a * translationMatrix w * a⁻¹).1 * Sl2.toMatrix X).trace = w * frameEntry a X := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  show ((translationMatrix w).1 * ((a⁻¹).1 * Sl2.toMatrix X * a.1)).trace =
    w * Sl2.adjoint (toIsometryEquiv a⁻¹) X 2
  rw [show ((a⁻¹).1 * Sl2.toMatrix X * a.1) =
      Sl2.toMatrix (Sl2.adjoint (toIsometryEquiv a⁻¹) X) by
    rw [Sl2.toMatrix_adjoint_toIsometryEquiv, inv_inv]]
  simp [translationMatrix, Sl2.toMatrix, Matrix.trace_fin_two]

/-- The matrix of every word at zero is the identity. -/
theorem edgeHom_zero (w : FreeGroup (Edge V Γ)) :
    edgeHom (0 : baseTuples Γ g h c r 1 → Sl2) w = 1 := by
  induction w using FreeGroup.induction_on with
  | C1 => exact map_one _
  | of e =>
    rw [edgeHom_of]
    by_cases hs : Meets g h c r ![e.1, e.2]
    · rw [spread_of_meets _ hs, Pi.zero_apply, map_zero, Sl2.toSL_zero]
    · rw [spread_of_not_meets _ hs, Sl2.toSL_zero]
  | inv_of e ih => rw [map_inv, ih, inv_one]
  | mul v w hv hw => rw [map_mul, hv, hw, one_mul]

variable [Fintype (baseTuples Γ g h c r 1)]

/-- The matrix of a word is analytic at small values. -/
theorem analyticAt_edgeHom (hlin : ActsLinearly Γ 𝕜) (w : FreeGroup (Edge V Γ))
    {u₀ : baseTuples Γ g h c r 1 → Sl2} (hu : IsSmall u₀) :
    AnalyticAt 𝕜 (fun u => (edgeHom u w).1) u₀ := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    simp only [map_one, Matrix.SpecialLinearGroup.coe_one]
    exact analyticAt_const
  | of e =>
    simp only [edgeHom_of]
    exact ((Sl2.analyticAt_toSL (hu.spread _)).restrictScalars (𝕜 := 𝕜)).comp_of_eq
      ((spreadL hlin ![e.1, e.2]).analyticAt u₀) rfl
  | inv_of e ih =>
    simp only [map_inv, Sl2.coe_inv_eq_trace_smul_sub]
    exact ((((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).restrictScalars
      𝕜).analyticAt _).comp ih |>.smul analyticAt_const).sub ih
  | mul v w hv hw =>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact hv.mul hw

variable (g) in
/-- The traces of the meridians, less two, for the matrices of their paths. -/
def meridianTrace (P : ι → List (Γ × V)) (u : baseTuples Γ g h c r 1 → Sl2) (i : ι) : ℂ :=
  ((edgeHom u (pathWord (P i))).1 * (g i * translationMatrix 1 * (g i)⁻¹).1).trace - 2

section

variable [Fintype ι]

/-- The traces of the meridians are analytic at small values. -/
theorem analyticAt_meridianTrace (hlin : ActsLinearly Γ 𝕜) (P : ι → List (Γ × V))
    {u₀ : baseTuples Γ g h c r 1 → Sl2} (hu : IsSmall u₀) :
    AnalyticAt 𝕜 (meridianTrace g P) u₀ :=
  AnalyticAt.pi fun _ =>
    (((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).restrictScalars
      𝕜).analyticAt _ |>.comp ((analyticAt_edgeHom hlin _ hu).mul analyticAt_const)).sub
        analyticAt_const

omit [Fintype ι] in
/-- The derivatives at zero of the traces of the meridians are the classes. -/
theorem hasFDerivAt_meridianTrace (hlin : ActsLinearly Γ 𝕜) (P : ι → List (Γ × V)) :
    HasFDerivAt (𝕜 := 𝕜) (meridianTrace g P : (baseTuples Γ g h c r 1 → Sl2) → ι → ℂ)
      (ContinuousLinearMap.pi fun i =>
        ((frameEntry (g i)).restrictScalars 𝕜).comp (edgeSumL hlin (pathWord (P i)))) 0 := by
  refine hasFDerivAt_pi.2 fun i => HasFDerivAt.of_isLittleO ?_
  have h0 := (isFirstOrder_edgeHom (g := g) (h := h) (c := c) (r := r)
    (pathWord (P i))).trace_mul
    (U := fun _ => g i * translationMatrix 1 * (g i)⁻¹) tendsto_const_nhds
  refine h0.congr (fun u => ?_) fun u => (sub_zero u).symm
  rw [Matrix.trace_mul_comm (Sl2.toMatrix _), trace_translation_conj_mul_toMatrix, one_mul,
    sub_zero, ContinuousLinearMap.comp_apply, edgeSumL_apply]
  simp [meridianTrace, edgeHom_zero]

end

variable [Fintype (baseTuples Γ g h c r 2)]

/-- The defect is analytic at small values. -/
theorem analyticAt_defect (hlin : ActsLinearly Γ 𝕜) {u₀ : baseTuples Γ g h c r 1 → Sl2}
    (hu : IsSmall u₀) :
    AnalyticAt 𝕜 (defect : _ → baseTuples Γ g h c r 2 → Sl2) u₀ :=
  AnalyticAt.pi fun _ =>
    ((Sl2.ofMatrixL.restrictScalars 𝕜).analyticAt _).comp (analyticAt_edgeHom hlin _ hu)

omit [Fintype (baseTuples Γ g h c r 2)] in
/-- The derivative of the defect at zero is the coboundary. -/
theorem hasFDerivAt_defect (hlin : ActsLinearly Γ 𝕜) :
    HasFDerivAt (𝕜 := 𝕜) (defect : _ → baseTuples Γ g h c r 2 → Sl2)
      (coboundaryL g h c r 1 hlin) 0 := by
  refine hasFDerivAt_pi'.2 fun s => ?_
  refine Sl2.IsFirstOrder.hasFDerivAt ((isFirstOrder_edgeHom _).congr_term fun u => ?_)
    (edgeHom_zero _)
  show edgeSum (spread u) (triangleWord s.1) = coboundaryL g h c r 1 hlin u s
  rw [coboundaryL_apply, edgeSum_triangleWord _ s.2.1]

end Canon.CoreCover

end
