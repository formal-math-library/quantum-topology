/-
Derivatives at the zeros of carried spinors.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives

/-!
# Derivatives at zeros

At a zero of a function the derivative of its product with linear maps sees these maps only at the
zero. If they are invertible, then this is true also where the function has no derivative. We apply
it to the zeros of spinors that an isometry carries to another frame.

## Main result

* `SeibergWitten.VortexSurface.FrameTurn.Carries.fderiv_spinor`
-/

open Filter Manifold Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Zero

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {A : E → V →L[ℝ] W} {s : E → V} {x : E}

/-- The derivative of the product with linear maps at a zero of a function. -/
theorem hasFDerivAt_clm_apply_of_eq_zero {s' : E →L[ℝ] V} (hA : ContinuousAt A x) (h0 : s x = 0)
    (hs : HasFDerivAt s s' x) : HasFDerivAt (fun y => A y (s y)) (A x ∘L s') x := by
  have h1 : HasFDerivAt (fun y => (A y - A x) (s y)) (0 : E →L[ℝ] W) x := by
    refine .of_isLittleO ?_
    simp only [h0, map_zero, sub_zero, zero_apply]
    have h2 : s =O[𝓝 x] fun y => y - x := by simpa [h0] using hs.isBigO_sub
    have h3 : (fun y => A y - A x) =o[𝓝 x] fun _ => (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using hA.sub_const (A x))
    have h4 : (fun y => (A y - A x) (s y)) =O[𝓝 x] fun y => ‖A y - A x‖ * ‖s y‖ :=
      Asymptotics.isBigO_of_le _ fun y => by
        simpa [abs_of_nonneg] using (A y - A x).le_opNorm (s y)
    refine h4.trans_isLittleO ?_
    simpa using h3.norm_left.mul_isBigO h2.norm_norm
  refine ((((A x).hasFDerivAt.comp x hs).add h1).congr_fderiv (add_zero _)).congr_of_eventuallyEq
    (.of_forall fun y => ?_)
  simp

/-- **Invertible linear maps**: the derivative at a zero, also if it does not exist. -/
theorem fderiv_clm_apply_of_eq_zero [CompleteSpace V] (hA : ContinuousAt A x)
    (hx : (A x).IsInvertible) (h0 : s x = 0) :
    fderiv ℝ (fun y => A y (s y)) x = A x ∘L fderiv ℝ s x := by
  by_cases hs : DifferentiableAt ℝ s x
  · exact (hasFDerivAt_clm_apply_of_eq_zero hA h0 hs.hasFDerivAt).fderiv
  · rw [fderiv_zero_of_not_differentiableAt hs, ContinuousLinearMap.comp_zero]
    refine fderiv_zero_of_not_differentiableAt fun h => hs ?_
    obtain ⟨e, he⟩ := hx
    have h1 : ContinuousAt (fun y => (A y).inverse) x :=
      (contDiffAt_map_inverse (n := 0) e).continuousAt.comp_of_eq hA he.symm
    refine (hasFDerivAt_clm_apply_of_eq_zero h1 (by simp [h0])
      h.hasFDerivAt).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [hA.eventually (he ▸ e.nhds)] with y ⟨e', hy⟩
    simp [← hy]

end Zero

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]} {T : FrameTurn Y}

/-- **The derivative of a carried spinor** at a zero is turned. The map `f` has its values in the
first frame, and `f₁` is its image. -/
theorem FrameTurn.Carries.fderiv_spinor (hT : T.Carries he u he' u') {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f₁ : E → Y} {x : E} (hf : ContinuousAt f x)
    (hm : ∀ᶠ q in 𝓝 x, T.map (f q) = f₁ q) {t : ℝ} (h0 : σ t (f₁ x) = 0) :
    fderiv ℝ (fun q => T.spinor σ t (f q)) x =
      T.turn (f x) ∘L fderiv ℝ (fun q => σ t (f₁ q)) x := by
  have h1 : (T.turn (f x)).IsInvertible := by
    let L : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] := ⟨(T.turn (f x)).toLinearMap, hT.norm_turn _⟩
    exact ⟨(L.toLinearIsometryEquiv rfl).toContinuousLinearEquiv, rfl⟩
  refine .trans (EventuallyEq.fderiv_eq ?_) (fderiv_clm_apply_of_eq_zero
    (A := fun q => T.turn (f q)) (s := fun q => σ t (f₁ q))
    (hT.contMDiff_turn.continuous.continuousAt.comp hf) h1 h0)
  filter_upwards [hm] with q hq
  rw [FrameTurn.spinor, hq]

end SeibergWitten.VortexSurface
