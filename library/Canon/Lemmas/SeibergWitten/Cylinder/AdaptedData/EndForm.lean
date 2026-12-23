/-
The perturbation of the end: the dual two-form of the direction, cut off behind the end.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedParallel
import Canon.Lemmas.SeibergWitten.FrameForm

/-!
# The two-form of an end

On a region flat up to rotation the direction, as a vector field, has no divergence, and it has
no component across.  Times a function of the coordinate across which vanishes behind, its dual
two-form extends by zero to a smooth closed two-form of the manifold.

## Main definitions

* `SeibergWitten.Cylinder.endForm`: the two-form.

## Main results

* `Manifold.isSmoothForm_frameTwoForm`: forms with smooth components are smooth.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.isSmoothForm_endForm`: it is smooth.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.integral_endForm`: it is closed.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter MeasureTheory Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A two-form with smooth components in a frame is smooth. -/
theorem isSmoothForm_frameTwoForm (he : IsLocalFrameOn I E ∞ e univ) {c : M → Fin 3 → ℝ}
    (hc : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => c x i) : IsSmoothForm I (frameTwoForm he c) := by
  classical
  let θ : Fin 3 → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := fun k =>
    ofFrame he fun l _ => if l = k then 1 else 0
  have hθ : ∀ k, IsSmoothForm I (θ k) := fun k => isSmoothForm_ofFrame he fun l => contMDiff_const
  have heq : frameTwoForm he c = ∑ i : Fin 3, fun x =>
      c x i • wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (θ (i + 1)) (θ (i + 2)) x := by
    funext x
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : ∀ k, θ k x = ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff k x)) := fun k => by
      refine congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1))
        (ContinuousLinearMap.ext fun v => ?_)
      show ofFrameMap he (fun l _ => if l = k then (1 : ℝ) else 0) x v = he.coeff k x v
      simp [ofFrameMap]
    show c x i • wedgeLinear (E := E) _ _ = c x i • wedgeOneAt (E := E) _
      (show E [⋀^Fin 1]→L[ℝ] ℝ from θ (i + 1) x) (show E [⋀^Fin 1]→L[ℝ] ℝ from θ (i + 2) x)
    rw [h, h]
    rfl
  rw [heq]
  exact CechDeRham.isSmoothForm_sum _ fun i _ =>
    IsSmoothForm.fun_smul (hc i) (IsSmoothForm.wedgeOne _ (hθ _) (hθ _))

end Manifold

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ} {g : ℝ → ℝ} {a : ℝ}

/-- The components of the form of an end: the direction times the profile. -/
def endComponent (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (U : Set M)
    (τ : M → ℝ) (g : ℝ → ℝ) (x : M) (i : Fin 3) : ℝ :=
  U.indicator (fun y => direction he u y i * g (τ y)) x

/-- **The two-form of an end.** -/
def endForm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (U : Set M)
    (τ : M → ℝ) (g : ℝ → ℝ) : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  frameTwoForm he (endComponent he u U τ g)

/-- The components in the frame. -/
theorem endForm_apply (x : M) (i : Fin 3) :
    endForm he u U τ g x ![e (i + 1) x, e (i + 2) x] =
      U.indicator (fun y => direction he u y i * g (τ y)) x :=
  frameTwoForm_apply_succ he _ x i

/-- Behind the end the form vanishes. -/
theorem endForm_eq_zero {x : M} (hx : x ∈ U → g (τ x) = 0) : endForm he u U τ g x = 0 := by
  have h : ∀ i, endComponent he u U τ g x i = 0 := fun i =>
    indicator_apply_eq_zero.2 fun hU => by simp [hx hU]
  refine Finset.sum_eq_zero (M := E [⋀^Fin 2]→L[ℝ] ℝ) (s := Finset.univ)
    (f := fun i : Fin 3 => endComponent he u U τ g x i • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x))) fun i _ => ?_
  rw [h i]
  exact zero_smul ℝ _

namespace IsRotatedFlatRegion

variable [BoundarylessManifold I M] (h : IsRotatedFlatRegion he u U)
include h

/-- The direction has no divergence. -/
theorem sum_frameDeriv_direction_add {x : M} (hx : x ∈ U) :
    ∑ i, (frameDeriv e i (fun y => direction he u y i) x +
      frameDivergence he i x * direction he u x i) = 0 := by
  have hp := h.isParallelRegion.isParallelAt x hx
  have hd : ∀ i, frameDeriv e i (fun y => direction he u y i) x =
      (direction he u x ⨯₃ spinVector he i x) i := fun i => by
    rw [← hp.frameDeriv_eq i]
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) i)
      hp.mdifferentiableAt
  simp only [hd, frameDivergence_eq_spinVector, Fin.sum_univ_three, cross_apply]
  simp
  ring

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] h in
theorem eventually_endComponent_eq_zero (hK : IsClosed (U ∩ τ ⁻¹' Ici a))
    (hg0 : ∀ t < a, g t = 0) {x : M} (hx : x ∉ U) (i : Fin 3) :
    (fun y => endComponent he u U τ g y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
  filter_upwards [hK.isOpen_compl.mem_nhds (fun h' => hx h'.1)] with y hy
  refine indicator_apply_eq_zero.2 fun hU => ?_
  rw [hg0 _ (not_le.1 fun hle => hy ⟨hU, hle⟩), mul_zero]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
theorem endComponent_eventuallyEq {x : M} (hx : x ∈ U) (i : Fin 3) :
    (fun y => endComponent he u U τ g y i) =ᶠ[𝓝 x] fun y => direction he u y i * g (τ y) := by
  filter_upwards [h.isOpen.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

variable (hτ : ContMDiffOn I 𝓘(ℝ) ∞ τ U) (hg : ContDiff ℝ ∞ g)
  (hK : IsClosed (U ∩ τ ⁻¹' Ici a)) (hg0 : ∀ t < a, g t = 0)
include hτ hg hK hg0

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
theorem contMDiff_endComponent (i : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => endComponent he u U τ g x i := fun x => by
  by_cases hx : x ∈ U
  · exact ((contMDiffAt_pi_space.1 (h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hx))
      i).mul ((hg.contMDiff (τ x)).comp x
        (hτ.contMDiffAt (h.isOpen.mem_nhds hx)))).congr_of_eventuallyEq
      (h.endComponent_eventuallyEq hx i)
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_endComponent_eq_zero (he := he) (u := u) hK hg0 hx i)

/-- **The form of an end is smooth.** -/
theorem isSmoothForm_endForm : IsSmoothForm I (endForm he u U τ g) :=
  isSmoothForm_frameTwoForm he (h.contMDiff_endComponent hτ hg hK hg0)

variable (hτ2 : ∀ x ∈ U, ∀ i, i ≠ 2 → frameDeriv e i τ x = 0)
include hτ2

/-- Its components are co-closed. -/
theorem sum_frameDeriv_endComponent_add (x : M) :
    ∑ i, (frameDeriv e i (fun y => endComponent he u U τ g y i) x +
      frameDivergence he i x * endComponent he u U τ g x i) = 0 := by
  by_cases hx : x ∈ U
  · have hnd : ∀ i, MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y i) x := fun i =>
      (contMDiffAt_pi_space.1 (h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hx))
        i).mdifferentiableAt (by simp)
    have hτd : MDifferentiableAt I 𝓘(ℝ) τ x :=
      (hτ.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt I 𝓘(ℝ) (fun y => g (τ y)) x :=
      ((hg.contMDiff (τ x)).mdifferentiableAt (by simp)).comp x hτd
    have hgi : ∀ i, i ≠ 2 → frameDeriv e i (fun y => g (τ y)) x = 0 := fun i hi => by
      have h1 := hτ2 x hx i hi
      unfold frameDeriv at h1 ⊢
      rw [show (fun y => g (τ y)) = g ∘ τ from rfl,
        mfderiv_comp x ((hg.contMDiff (τ x)).mdifferentiableAt (by simp)) hτd]
      exact (congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ) g (τ x)) h1).trans (map_zero _)
    have hd : ∀ i, frameDeriv e i (fun y => endComponent he u U τ g y i) x =
        frameDeriv e i (fun y => direction he u y i * g (τ y)) x := fun i => by
      unfold frameDeriv
      rw [(h.endComponent_eventuallyEq hx i).mfderiv_eq]
      rfl
    have hn := h.sum_frameDeriv_direction_add hx
    simp only [hd, frameDeriv_fun_mul e _ (hnd _) hgd]
    simp only [endComponent, indicator_of_mem hx, Fin.sum_univ_three, hgi 0 (by decide),
      hgi 1 (by decide), h.direction_two x hx] at hn ⊢
    linear_combination g (τ x) * hn
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := eventually_endComponent_eq_zero (he := he) (u := u) hK hg0 hx i
    rw [show endComponent he u U τ g x i = 0 from h0.self_of_nhds, mul_zero, add_zero,
      frameDeriv, h0.mfderiv_eq, mfderiv_const]
    rfl

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- **The form of an end is closed**, tested on functions of compact support. -/
theorem integral_endForm {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hcs : HasCompactSupport w) :
    ∫ x, ∑ i : Fin 3, frameDeriv e i w x * endForm he u U τ g x ![e (i + 1) x, e (i + 2) x]
      ∂frameVolume e = 0 := by
  simp only [endForm_apply]
  refine ((integral_sum_frameDeriv_mul_eq_neg he (c := endComponent he u U τ g)
    (fun i => (h.contMDiff_endComponent hτ hg hK hg0 i).of_le (by simp)) hw hcs).2).trans ?_
  simp [h.sum_frameDeriv_endComponent_add hτ hg hK hg0 hτ2]

end IsRotatedFlatRegion

end SeibergWitten.Cylinder
