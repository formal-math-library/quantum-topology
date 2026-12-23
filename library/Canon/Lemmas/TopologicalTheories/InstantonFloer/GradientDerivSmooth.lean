/-
The derivative of the gradient of a perturbation is smooth.
-/
import Canon.Lemmas.InstantonFloer.SeriesInFrame
import Canon.Lemmas.InstantonFloer.PerturbationSeries
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.InstantonFloer.Closed.HessianSymbol
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily

/-!
# Smoothness of the derivative of the gradient

Each term of the series for the derivative of the gradient is smooth, and the weights dominate
all its derivatives along the frame, so the sum is smooth and the perturbed Hessian maps smooth
pairs to smooth pairs.

## Main results

* `FarTopology.InstantonClosed.isConnection_gradientDeriv`: the derivative of the gradient.
* `FarTopology.InstantonClosed.isSmoothPair_hessian`: the perturbed Hessian.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

omit [CompactSpace M] in
/-- A gradient along a line of connections is a smooth family. -/
theorem isSmoothFamily_grad_line (i : ℕ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (a : Fin 3) :
    IsSmoothFamily fun (s : ℝ) (x : M) => P.grad i (A + s • b) a x := by
  have h := ((P.smooth i 1 A (fun _ => b) hA fun _ => hb).2 a).comp
    ((((contDiff_pi.2 fun _ => contDiff_id (𝕜 := ℝ) (n := ∞)) : ContDiff ℝ ∞
      fun s : ℝ => fun _ : Fin 1 => s).contMDiff.comp contMDiff_fst).prodMk
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (M := ℝ) (N := M)))
  simpa [Function.comp_def] using h

omit [CompactSpace M] in
/-- The line derivative of one gradient is smooth. -/
theorem contMDiff_deriv_grad (i : ℕ) {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x => _root_.deriv (fun s : ℝ => P.grad i (A + s • b) a x) 0 :=
  contMDiff_slice (contMDiff_timeDeriv (isSmoothFamily_grad_line P i hA hb a)) 0

/-- **The derivative of the gradient is a smooth imaginary form.** -/
theorem isConnection_gradientDeriv {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    IsConnection (P.gradientDeriv π A b) := by
  intro a
  refine ⟨?_, fun x => ?_⟩
  · rw [show P.gradientDeriv π A b a = fun x =>
      ∑' i, π.1 i • _root_.deriv (fun s : ℝ => P.grad i (A + s • b) a x) 0 from
        funext (gradientDeriv_eq_tsum P π hA hb a)]
    refine e.contMDiff_tsum (fun i => (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := π.1 i)).smul
      (contMDiff_deriv_grad P i hA hb a)) fun m => ?_
    obtain ⟨K, hK⟩ := P.bound_grad_smooth 1 m
    obtain ⟨R, hR0, hR⟩ := hA.exists_hasCBound e m
    obtain ⟨S, hS0, hS⟩ := hb.exists_hasCBound e m
    set c := S + 1 with hc
    have hc0 : 0 < c := by linarith
    refine ⟨fun i => c * |K| * (1 + R) ^ m * (P.weight i * |π.1 i|), π.2.mul_left _,
      fun i w hw x => ?_⟩
    have hb' : IsConnection (c⁻¹ • b) := hb.smul _
    have hb1 : HasCBound e m 1 (c⁻¹ • b) := fun v hv j y => by
      rw [Pi.smul_apply, e.iteratedDeriv_const_smul v _ (hb j).1, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc0), inv_mul_le_iff₀ hc0, mul_one]
      exact (hS v hv j y).trans (by linarith)
    have h := hK i A _ R hA hb' hR0 hR hb1 w hw a x
    have he : (fun x => π.1 i • _root_.deriv (fun s : ℝ => P.grad i (A + s • b) a x) 0) =
        (π.1 i * c) • fun x => derivAlong (P.grad i) 1 A (c⁻¹ • b) a x := by
      funext y
      simp only [derivAlong, iteratedDeriv_one, Pi.smul_apply]
      set g : ℝ → ℍ[ℝ] := fun s => P.grad i (A + s • b) a y
      have hg : HasDerivAt g (_root_.deriv g 0) 0 :=
        (((P.smooth_along i A b hA hb).2 a y).differentiable (by simp) 0).hasDerivAt
      have hcomp : HasDerivAt (fun s : ℝ => g (s * c⁻¹)) (c⁻¹ • _root_.deriv g 0) 0 := by
        rw [show (0 : ℝ) = 0 * c⁻¹ by simp] at hg
        simpa [Function.comp_def] using hg.scomp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const c⁻¹)
      have hlin : (fun s : ℝ => P.grad i (A + s • c⁻¹ • b) a y) = fun s => g (s * c⁻¹) := by
        funext s; simp [g, smul_smul]
      rw [hlin, hcomp.deriv, smul_smul, mul_assoc, mul_inv_cancel₀ hc0.ne', mul_one]
    have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (derivAlong (P.grad i) 1 A (c⁻¹ • b) a) := by
      rw [show derivAlong (P.grad i) 1 A (c⁻¹ • b) a = fun x =>
          _root_.deriv (fun s : ℝ => P.grad i (A + s • c⁻¹ • b) a x) 0 from
        funext fun y => by simp [derivAlong, iteratedDeriv_one]]
      exact contMDiff_deriv_grad P i hA hb' a
    rw [he, e.iteratedDeriv_const_smul w _ hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hc0]
    calc |π.1 i| * c * _ ≤ |π.1 i| * c * (|K| * P.weight i * (1 + R) ^ m) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
          gcongr
          · exact (P.weight_pos i).le
          · exact le_abs_self K
      _ = c * |K| * (1 + R) ^ m * (P.weight i * |π.1 i|) := by ring
  · let re : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hre : ∀ s : ℝ, re (P.gradient π (A + s • b) a x) = 0 := fun s =>
      (P.isConnection_gradient π (hA.add (hb.smul s)) a).2 x
    exact (re.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_gradient_zero P π hA hb a x)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun s => hre s))

/-- **The perturbed Hessian maps smooth pairs to smooth pairs.** -/
theorem isSmoothPair_hessian {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) : IsSmoothPair (hessian P π A u) := by
  obtain ⟨h1, h2, h3⟩ := isSmoothPair_extendedHessian e hA hu
  refine ⟨?_, fun x => ?_, ?_⟩
  · simpa [hessian] using h1
  · simpa [hessian] using h2 x
  · simpa [hessian] using h3.add (isConnection_gradientDeriv P π hA hu.2.2)

end FarTopology.InstantonClosed
