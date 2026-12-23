import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Smooth coordinates from the inverse function theorem

A smooth map with bijective differential at a point is, near the point, a smooth open partial
homeomorphism with smooth inverse.
-/

open Set Function
open scoped ContDiff

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map with bijective differential at a point is a smooth chart near it. -/
theorem exists_smoothChart {f : E → F} {N : Set E} (hN : IsOpen N) (hf : ContDiffOn ℝ ∞ f N)
    {x : E} (hx : x ∈ N) (hbij : Bijective (fderiv ℝ f x)) :
    ∃ ψ : OpenPartialHomeomorph E F, x ∈ ψ.source ∧ ψ.source ⊆ N ∧ EqOn ψ f ψ.source ∧
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  let L : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbij).toContinuousLinearEquiv
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hN.mem_nhds hx)
  have hL : HasFDerivAt f (L : E →L[ℝ] F) x :=
    (hfx.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  set M : Set E := N ∩ fderiv ℝ f ⁻¹' {A | A.IsInvertible}
  have hM : IsOpen M := (hf.continuousOn_fderiv_of_isOpen hN (by simp)).isOpen_inter_preimage hN
    ContinuousLinearEquiv.isOpen
  set e := hfx.toOpenPartialHomeomorph f hL (by simp)
  set ψ := e.restrOpen M hM
  have hsrc : ψ.source = e.source ∩ M := rfl
  refine ⟨ψ, ⟨hfx.mem_toOpenPartialHomeomorph_source hL (by simp), hx, L, ?_⟩, fun y hy => ?_,
    fun y _ => rfl, hf.mono fun y hy => ?_, fun z hz => ?_⟩
  · exact ContinuousLinearMap.ext fun _ => rfl
  · exact (hsrc ▸ hy).2.1
  · exact (hsrc ▸ hy).2.1
  · have hy := ψ.map_target hz
    obtain ⟨-, hyN, A, hA⟩ := hsrc ▸ hy
    have hAd : HasFDerivAt ψ (A : E →L[ℝ] F) (ψ.symm z) := by
      rw [hA]
      exact ((hf.contDiffAt (hN.mem_nhds hyN)).differentiableAt (by simp)).hasFDerivAt
    exact (ψ.contDiffAt_symm hz hAd (hf.contDiffAt (hN.mem_nhds hyN))).contDiffWithinAt

/-- An injective smooth map with bijective differential on an open set is a chart with smooth
inverse. -/
theorem exists_smoothChart_of_injOn {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f U) (hd : ∀ x ∈ U, Bijective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E F, e.source = U ∧ e.target = f '' U ∧ (∀ x, e x = f x) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have key : ∀ x ∈ U, f '' U ∈ nhds (f x) ∧ ContDiffAt ℝ ∞ (invFunOn f U) (f x) := fun x hx => by
    obtain ⟨ψ, hxψ, hψU, hψ, -, hψs⟩ := exists_smoothChart hU hf hx (hd x hx)
    have hmem : f x ∈ ψ.target := hψ hxψ ▸ ψ.map_source hxψ
    refine ⟨Filter.mem_of_superset (ψ.open_target.mem_nhds hmem) fun y hy =>
      ⟨ψ.symm y, hψU (ψ.map_target hy), (hψ (ψ.map_target hy)).symm.trans (ψ.right_inv hy)⟩, ?_⟩
    refine (hψs.contDiffAt (ψ.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_target.mem_nhds hmem] with y hy
    have hz := hψU (ψ.map_target hy)
    have hy' : f (ψ.symm y) = y := (hψ (ψ.map_target hy)).symm.trans (ψ.right_inv hy)
    exact hinj (invFunOn_mem ⟨_, hz, hy'⟩) hz ((invFunOn_eq ⟨_, hz, hy'⟩).trans hy'.symm)
  refine ⟨{
    toPartialEquiv := hinj.toPartialEquiv f U
    open_source := hU
    open_target := isOpen_iff_mem_nhds.2 ?_
    continuousOn_toFun := hf.continuousOn
    continuousOn_invFun := ?_ }, rfl, rfl, fun x => rfl, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).2.continuousAt.continuousWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).2.contDiffWithinAt

end Canon
