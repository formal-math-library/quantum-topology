/-
The extended Hessian of the functional of Chern, Simons and Dirac near a vortex in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator

/-!
# The extended Hessian in a linear tube

In a linear tube, at a vortex along the orbit plus `(x, y)`, the extended Hessian is the operator of
`VortexLine.operatorFirst` and `VortexLine.operatorSecond`.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.sliceOperator_eq`: the formula.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open StableMappingClass.Moduli
open FarTopology.InstantonClosed (FrameFields)
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {p : ℝ × ℂ}
  {κ ρ : ℝ} {q α : ℂ → ℂ} {x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives along the frame of a section that is a pair `(x, y)` in lengths `ρ⁻¹`. -/
theorem LinearTube.frameDeriv_pairValue (hρ : ρ ≠ 0) {f : Y → SpinorPair}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ f) (hxy : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius →
      f (T p) = pairValue (x p.1 (ρ * p.2)) (y p.1 (ρ * p.2))) (hp : ‖p.2‖ < T.radius) :
    DifferentiableAt ℝ (x p.1) (ρ * p.2) ∧ DifferentiableAt ℝ (y p.1) (ρ * p.2) ∧
      ∀ k, frameDeriv e k f (T p) = pairValue
        ((T.field k p).1 • deriv (fun t => x t (ρ * p.2)) p.1 +
          ρ • fderiv ℝ (x p.1) (ρ * p.2) (T.field k p).2)
        ((T.field k p).1 • deriv (fun t => y t (ρ * p.2)) p.1 +
          ρ • fderiv ℝ (y p.1) (ρ * p.2) (T.field k p).2) := by
  have hs : DifferentiableAt ℝ (fun p => f (T p)) p := by
    have h := hf.contMDiffAt.comp p (LinearTube.contMDiffAt hp)
    exact h.contDiffAt.differentiableAt (by simp)
  have he : (fun p : ℝ × ℂ => (x p.1 (ρ * p.2), y p.1 (ρ * p.2))) =ᶠ[𝓝 p]
      fun p => pairEquiv.symm (f (T p)) := by
    filter_upwards [LinearTube.eventually_lt hp] with p' hp'
    rw [hxy p' hp', ← pairEquiv_apply (x p'.1 (ρ * p'.2), y p'.1 (ρ * p'.2)),
      ContinuousLinearEquiv.symm_apply_apply]
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℂ => (x p.1 (ρ * p.2), y p.1 (ρ * p.2))) p :=
    (pairEquiv.symm.differentiableAt.comp p hs).congr_of_eventuallyEq he
  have h1 := fderiv_scaled hρ hd.fst
  have h2 := fderiv_scaled hρ hd.snd
  refine ⟨h1.1, h2.1, fun k => ?_⟩
  rw [LinearTube.frameDeriv_apply (hf.mdifferentiableAt (by simp)) hp]
  have h3 : (fun p => f (T p)) =ᶠ[𝓝 p]
      fun p => pairEquiv (x p.1 (ρ * p.2), y p.1 (ρ * p.2)) := by
    filter_upwards [LinearTube.eventually_lt hp] with p' hp' using hxy p' hp'
  rw [h3.fderiv_eq, ← h1.2, ← h2.2]
  have h4 := (pairEquiv.hasFDerivAt.comp p (hd.fst.hasFDerivAt.prodMk hd.snd.hasFDerivAt)).fderiv
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] SpinorPair => L (T.field k p)) h4

/-- **The extended Hessian in a linear tube.** -/
theorem LinearTube.IsAdapted.sliceOperator_eq (hT : T.IsAdapted he u v b) (hρ : 0 < ρ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {w : MonopoleFloer.Field Y}
    (hw : IsSmoothField w) (hxy : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → extendedSection (0, w) (T p) =
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
        (ρ * √(2 * κ)) • pairValue (x p.1 (ρ * p.2)) (y p.1 (ρ * p.2)))
    {V : FrameFields he SpinorPair} (hV : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius →
      V (T p) = pairValue (x' p.1 (ρ * p.2)) (y' p.1 (ρ * p.2))) (hp : ‖p.2‖ < T.radius) :
    sliceOperator hn isSmoothMap_zero hw V (T p) =
      pairValue (operatorFirst κ q α ρ T.rotation T.shear x y x' y' p.1 (ρ * p.2))
        (operatorSecond κ q α ρ T.rotation T.shear x y x' y' p.1 (ρ * p.2)) := by
  obtain ⟨h1, h2, h3⟩ := LinearTube.frameDeriv_pairValue hρ.ne' V.contMDiff hV hp
  have h4 := hxy p hp
  rw [vortexSection, ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← map_smul, ← map_add,
    Prod.smul_mk, Prod.mk_add_mk, pairEquiv_apply] at h4
  have h5 : ((2 : ℝ) • w.2 (T p), w.1 (T p)) =
      tripleToPair (valueTriple (extendedSection (0, w) (T p))) := by
    rw [extendedSection_apply, valueTriple_apply, tripleToPair_apply]
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> simp [imQ_imI, imQ_imJ, imQ_imK]
  have h6 : (extendedSection (0, w) (T p)).fst.re = 0 := by
    simp [extendedSection_apply, imQ_re]
  have h7 := linearizationSymbol_eq_add_cross he u (T p) ((2 : ℝ) • w.2 (T p)) (w.1 (T p))
    (valueTriple (V (T p)), fun k => valueTriple (frameDeriv e k V (T p)))
  rw [h5, hT.direction_eq p hp] at h7
  rw [coe_sliceOperator, extendedSection_pairHessian hn hw V.contMDiff, h7, map_add]
  simp only [h3, hV p hp]
  rw [h4] at h6 ⊢
  rw [hT.tripleValue_linearizationSymbol hn hp, tripleValue_linearizationCross _ _ _ _ h6,
    ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← map_add, Prod.mk_add_mk, pairEquiv_apply]
  have hF := flow_ofReal_mul (T.rotation p.1) ρ (T.shear p.1) p.2
  simp only [operatorFirst, operatorSecond, transport, cotransport, adjointLinearised, linearised,
    bracketFirst, hF, along_eq, del, dbar, wirtinger, wirtingerBar, fderiv_coordinate h1,
    fderiv_coordinate h2, map_smul]
  generalize √(2 * κ) = k
  congr 1
  · ext i
    fin_cases i
    · simp [LinearTube.field]
      ring
    · simp [LinearTube.field]
      linear_combination (-(T.rotation p.1 / 2) * x' p.1 (ρ * p.2) 1) * I_mul_I
  · ext i
    fin_cases i
    · simp [LinearTube.field]
      ring
    · simp [LinearTube.field, Complex.conj_ofNat]
      linear_combination (-(T.rotation p.1 / 2) * y' p.1 (ρ * p.2) 1) * I_mul_I

end SeibergWitten.VortexLine
