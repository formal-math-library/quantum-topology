import Canon.StatementNotions.FlatOneForm
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates of flat one-forms

Whether a one-form with values in a Lie algebra is flat can be read in any smooth coordinates.

## Main results

* `StatementNotions.isFlatOneForm_iff`
-/

open scoped ContDiff

namespace StatementNotions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E L : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A smooth map on an open set is differentiable at its points. -/
theorem hasFDerivAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContDiffOn 𝕜 ∞ f U) {z : E} (hz : z ∈ U) :
    HasFDerivAt f (fderiv 𝕜 f z) z :=
  ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt

section Module

variable [AddCommGroup L] [Module 𝕜 L] {U : Set E}

/-- A linear functional of the derivatives of the coordinates is the derivative of the functional
of the form. -/
theorem dual_sum_fderiv_smul (hU : IsOpen U) {ι : Type*} [Fintype ι] (T : ι → L)
    {f : ι → E → E →L[𝕜] 𝕜} (hf : ∀ i, ContDiffOn 𝕜 ∞ (f i) U) (c : Module.Dual 𝕜 L) {z : E}
    (hz : z ∈ U) (u v : E) :
    c (∑ i, fderiv 𝕜 (f i) z u v • T i) = fderiv 𝕜 (fun w => c (∑ i, f i w v • T i)) z u := by
  have h1 := fun i => hasFDerivAt_of_contDiffOn hU (hf i) hz
  have h2 : HasFDerivAt (fun w => ∑ i, f i w v * c (T i)) (∑ i, c (T i) •
      (ContinuousLinearMap.apply 𝕜 𝕜 v).comp (fderiv 𝕜 (f i) z)) z :=
    HasFDerivAt.fun_sum fun i _ =>
      HasFDerivAt.mul_const ((ContinuousLinearMap.apply 𝕜 𝕜 v).hasFDerivAt.comp z (h1 i)) (c (T i))
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [h2.fderiv]
  simp [mul_comm]

/-- The derivatives of the coordinates depend on the form alone. -/
theorem sum_fderiv_smul_eq (hU : IsOpen U) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : ι → L} {f : ι → E → E →L[𝕜] 𝕜} {S : κ → L} {g : κ → E → E →L[𝕜] 𝕜}
    (hf : ∀ i, ContDiffOn 𝕜 ∞ (f i) U) (hg : ∀ i, ContDiffOn 𝕜 ∞ (g i) U)
    (h : ∀ z ∈ U, ∀ u, ∑ i, f i z u • T i = ∑ i, g i z u • S i) {z : E} (hz : z ∈ U) (u v : E) :
    ∑ i, fderiv 𝕜 (f i) z u v • T i = ∑ i, fderiv 𝕜 (g i) z u v • S i := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff 𝕜 _).1 fun c => ?_)
  rw [map_sub, dual_sum_fderiv_smul hU T hf c hz, dual_sum_fderiv_smul hU S hg c hz, sub_eq_zero]
  refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) u
  filter_upwards [hU.mem_nhds hz] with w hw
  rw [h w hw]

end Module

variable [LieRing L] [LieAlgebra 𝕜 L] {p : E → Prop} {Ω : {z // p z} → E → L}

/-- **Flatness in coordinates.** -/
theorem isFlatOneForm_iff (hp : IsOpen {z | p z}) {ι : Type*} [Fintype ι] {T : ι → L}
    {f : ι → E → E →L[𝕜] 𝕜} (hf : ∀ i, ContDiffOn 𝕜 ∞ (f i) {z | p z})
    (hΩ : ∀ z u, Ω z u = ∑ i, f i z u • T i) :
    IsFlatOneForm 𝕜 Ω ↔ ∀ (z : {z // p z}) (u v : E),
      ∑ i, (fderiv 𝕜 (f i) z u v - fderiv 𝕜 (f i) z v u) • T i + ⁅Ω z u, Ω z v⁆ = 0 := by
  constructor
  · rintro ⟨-, m, S, g, hg, h⟩ z u v
    have key := fun u v => sum_fderiv_smul_eq hp hf hg (fun z hz u =>
      (hΩ ⟨z, hz⟩ u).symm.trans (h ⟨z, hz⟩ u u).1) z.2 u v
    refine Eq.trans (congrArg (· + _) ?_) (h z u v).2
    simp only [sub_smul, Finset.sum_sub_distrib, key]
  · intro h
    let e := (Fintype.equivFin ι).symm
    refine ⟨hp, Fintype.card ι, T ∘ e, f ∘ e, fun i => hf (e i), fun z u v => ⟨?_, ?_⟩⟩
    · exact (hΩ z u).trans (e.sum_comp fun i => f i z u • T i).symm
    · refine Eq.trans (congrArg (· + _) ?_) (h z u v)
      exact e.sum_comp fun i => (fderiv 𝕜 (f i) z u v - fderiv 𝕜 (f i) z v u) • T i

end StatementNotions
