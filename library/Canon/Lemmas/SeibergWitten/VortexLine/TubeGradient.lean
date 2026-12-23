/-
The Seiberg-Witten equations near a vortex in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.GradientAdd
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator

/-!
# The equations in a linear tube

In a linear tube, at a vortex along the orbit plus `(x, y)`, the gradient of the functional of
Chern, Simons and Dirac with the infinitesimal action of the gauge group is given by
`VortexLine.lineFirst` and `VortexLine.lineSecond`, but for the real part of the first quaternion,
which is the gauge condition.

## Main definition

* `SeibergWitten.VortexLine.lineConnection`: the connection of the vortex along the line.

## Main result

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_gradient_eq`: the formula.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.LargeField StableMappingClass.Moduli
open FarTopology.InstantonClosed (FrameFields)
open scoped ComplexConjugate ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {p : ℝ × ℂ}
  {κ ρ : ℝ} {q α : ℂ → ℂ} {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {w : Extended Y}

variable (T q ρ) in
/-- The connection of the vortex along the line. -/
def lineConnection (p : ℝ × ℂ) : ℝ :=
  (conj (ρ * q (ρ * p.2)) * flow (T.rotation p.1) (T.shear p.1) p.2).re + T.rotation p.1 / 2

omit [IsManifold (𝓡 3) ∞ Y] in
theorem differentiable_lineConnection (hq : ContDiff ℝ ∞ q) :
    Differentiable ℝ (lineConnection T ρ q) := by
  have h0 := LinearTube.contDiff_field (T := T) 0
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => conj (ρ * q (ρ * p.2)) :=
    conjCLE.contDiff.comp (contDiff_const.mul (hq.comp (contDiff_const.mul contDiff_snd)))
  have h2 : ContDiff ℝ ∞ (lineConnection T ρ q) :=
    (reCLM.contDiff.comp (h1.mul h0.snd)).add ((T.contDiff_rotation.comp contDiff_fst).div_const 2)
  exact h2.differentiable (by simp)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem fderiv_lineConnection (hq : ContDiff ℝ ∞ q) (p : ℝ × ℂ) (z : ℂ) :
    fderiv ℝ (lineConnection T ρ q) p (0, z) =
      (conj (ρ * (ρ * fderiv ℝ q (ρ * p.2) z)) * flow (T.rotation p.1) (T.shear p.1) p.2 +
        conj (ρ * q (ρ * p.2)) * flow (T.rotation p.1) (T.shear p.1) z).re := by
  have hl : HasDerivAt (fun s : ℝ => p + s • ((0, z) : ℝ × ℂ)) (0, z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, z) : ℝ × ℂ)).const_add p
  have h1 := (differentiable_lineConnection (T := T) (ρ := ρ) hq
    p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have hm : HasDerivAt (fun s : ℝ => (ρ : ℂ) * (p.2 + s * z)) (ρ * z) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).const_add p.2).const_mul (ρ : ℂ)
  have h2 : HasDerivAt (fun s : ℝ => q (ρ * (p.2 + s * z))) (fderiv ℝ q (ρ * p.2) (ρ * z)) 0 :=
    (hq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hm (by simp)
  have h3 := conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.const_mul (ρ : ℂ))
  have h4 : HasDerivAt (fun s : ℝ => flow (T.rotation p.1) (T.shear p.1) p.2 +
      s * flow (T.rotation p.1) (T.shear p.1) z) (flow (T.rotation p.1) (T.shear p.1) z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
      (flow (T.rotation p.1) (T.shear p.1) z)).const_add (flow (T.rotation p.1) (T.shear p.1) p.2)
  have h5 := (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h3.mul h4)).add_const (T.rotation p.1 / 2)
  refine (h1.unique (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))).trans ?_
  · simp [lineConnection, flow]
    ring
  · have h6 : fderiv ℝ q (ρ * p.2) (ρ * z) = ρ * fderiv ℝ q (ρ * p.2) z := by
      simpa only [real_smul] using (fderiv ℝ q (ρ * p.2)).map_smul ρ z
    simp [h6]

/-- The derivative of a pair of functions. -/
theorem fderiv_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ} {p : E}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun p => (!₂[f p, g p] : EuclideanSpace ℂ (Fin 2))) p ∧
      ∀ v, fderiv ℝ (fun p => (!₂[f p, g p] : EuclideanSpace ℂ (Fin 2))) p v =
        !₂[fderiv ℝ f p v, fderiv ℝ g p v] := by
  set L : ℂ × ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v.1, v.2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  have h := L.hasFDerivAt.comp p (hf.hasFDerivAt.prodMk hg.hasFDerivAt)
  exact ⟨h.differentiableAt, fun v => congrArg (fun L : E →L[ℝ] EuclideanSpace ℂ (Fin 2) => L v)
    h.fderiv⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives along the frame of a vortex along the orbit plus `(x, y)`. -/
theorem LinearTube.frameDeriv_vortexSection (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (hκ : 0 < κ)
    (hρ : 0 < ρ) {f : Y → SpinorPair} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ f)
    (hxy : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → f (T p) =
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
        (ρ * √(2 * κ)) • pairValue (x p.1 (ρ * p.2)) (y p.1 (ρ * p.2)))
    (hp : ‖p.2‖ < T.radius) :
    DifferentiableAt ℝ (x p.1) (ρ * p.2) ∧ DifferentiableAt ℝ (y p.1) (ρ * p.2) ∧
      ∀ k, frameDeriv e k f (T p) = pairValue
        (!₂[ρ * (ρ * fderiv ℝ q (ρ * p.2) (T.field k p).2),
            ρ * √(2 * κ) * (ρ * fderiv ℝ α (ρ * p.2) (T.field k p).2)] +
          (ρ * √(2 * κ)) • ((T.field k p).1 • deriv (fun t => x t (ρ * p.2)) p.1 +
            ρ • fderiv ℝ (x p.1) (ρ * p.2) (T.field k p).2))
        (!₂[I * fderiv ℝ (lineConnection T ρ q) p (T.field k p), 0] +
          (ρ * √(2 * κ)) • ((T.field k p).1 • deriv (fun t => y t (ρ * p.2)) p.1 +
            ρ • fderiv ℝ (y p.1) (ρ * p.2) (T.field k p).2)) := by
  have hk : ρ * √(2 * κ) ≠ 0 := by positivity
  have hs : DifferentiableAt ℝ (fun p => f (T p)) p := by
    have h := hf.contMDiffAt.comp p (LinearTube.contMDiffAt hp)
    exact h.contDiffAt.differentiableAt (by simp)
  set a : ℝ × ℂ → EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) := fun p =>
    (!₂[ρ * q (ρ * p.2), ρ * √(2 * κ) * α (ρ * p.2)], !₂[I * lineConnection T ρ q p, 0]) with ha
  have hv (p : ℝ × ℂ) :
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 = pairEquiv (a p) := rfl
  have hq' := (hq.differentiable (by simp)).comp
    (differentiable_snd.const_mul (ρ : ℂ) : Differentiable ℝ fun p : ℝ × ℂ => (ρ : ℂ) * p.2)
  have hα' := (hα.differentiable (by simp)).comp
    (differentiable_snd.const_mul (ρ : ℂ) : Differentiable ℝ fun p : ℝ × ℂ => (ρ : ℂ) * p.2)
  have a1 := fderiv_vec ((hq' p).const_mul (ρ : ℂ)) ((hα' p).const_mul (ρ * √(2 * κ) : ℂ))
  have a2 := fderiv_vec (((ofRealCLM.differentiableAt.comp p
    (differentiable_lineConnection (T := T) (ρ := ρ) hq p)).const_mul I))
      (differentiableAt_const (c := (0 : ℂ)))
  have ha' : DifferentiableAt ℝ a p := a1.1.prodMk a2.1
  have he : (fun p : ℝ × ℂ => (x p.1 (ρ * p.2), y p.1 (ρ * p.2))) =ᶠ[𝓝 p]
      fun p => (ρ * √(2 * κ))⁻¹ • (pairEquiv.symm (f (T p)) - a p) := by
    filter_upwards [LinearTube.eventually_lt hp] with p' hp'
    rw [hxy p' hp', hv, ← pairEquiv_apply (x p'.1 (ρ * p'.2), y p'.1 (ρ * p'.2)), ← map_smul,
      ← map_add, ContinuousLinearEquiv.symm_apply_apply, add_sub_cancel_left, inv_smul_smul₀ hk]
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℂ => (x p.1 (ρ * p.2), y p.1 (ρ * p.2))) p :=
    (((pairEquiv.symm.differentiableAt.comp p hs).sub ha').const_smul
      (ρ * √(2 * κ))⁻¹).congr_of_eventuallyEq he
  have h1 := fderiv_scaled hρ.ne' hd.fst
  have h2 := fderiv_scaled hρ.ne' hd.snd
  refine ⟨h1.1, h2.1, fun k => ?_⟩
  rw [LinearTube.frameDeriv_apply (hf.mdifferentiableAt (by simp)) hp]
  have h3 : (fun p => f (T p)) =ᶠ[𝓝 p]
      fun p => pairEquiv (a p + (ρ * √(2 * κ)) • (x p.1 (ρ * p.2), y p.1 (ρ * p.2))) := by
    filter_upwards [LinearTube.eventually_lt hp] with p' hp'
    rw [hxy p' hp', hv, map_add, map_smul, pairEquiv_apply (x p'.1 (ρ * p'.2), y p'.1 (ρ * p'.2))]
  have h4 := pairEquiv.hasFDerivAt.comp p ((a1.1.hasFDerivAt.prodMk a2.1.hasFDerivAt).add
    ((hd.fst.hasFDerivAt.prodMk hd.snd.hasFDerivAt).const_smul (ρ * √(2 * κ))))
  rw [h3.fderiv_eq, ← h1.2, ← h2.2]
  refine (congrArg (fun L : ℝ × ℂ →L[ℝ] SpinorPair => L (T.field k p)) h4.fderiv).trans ?_
  have h5 (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (c : ℂ) (v : ℝ × ℂ) :
      fderiv ℝ (fun p : ℝ × ℂ => c * g (ρ * p.2)) p v = c * (ρ * fderiv ℝ g (ρ * p.2) v.2) := by
    have hg' : DifferentiableAt ℝ (fun p : ℝ × ℂ => g (ρ * p.2)) p :=
      (hg.differentiable (by simp)).comp
        (differentiable_snd.const_mul (ρ : ℂ) : Differentiable ℝ fun p : ℝ × ℂ => (ρ : ℂ) * p.2) p
    have h6 := (fderiv_scaled (f := fun _ => g) hρ.ne' hg').2 v.1 v.2
    rw [fderiv_const_mul hg', _root_.smul_apply, h6]
    simp
  have h6 := ((ofRealCLM.hasFDerivAt.comp p
    (differentiable_lineConnection (T := T) (ρ := ρ) hq p).hasFDerivAt).const_mul I).fderiv
  have e1 := (a1.2 (T.field k p)).trans (congrArg₂ (fun z w : ℂ =>
    (!₂[z, w] : EuclideanSpace ℂ (Fin 2))) (h5 q hq ρ _) (h5 α hα (ρ * √(2 * κ) : ℂ) _))
  have e2 := (a2.2 (T.field k p)).trans (congrArg₂ (fun z w : ℂ =>
    (!₂[z, w] : EuclideanSpace ℂ (Fin 2)))
      (congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ => L (T.field k p)) h6)
      (show fderiv ℝ (fun _ : ℝ × ℂ => (0 : ℂ)) p (T.field k p) = 0 by simp))
  change pairEquiv ((fderiv ℝ _ p (T.field k p), fderiv ℝ _ p (T.field k p)) + _) = _
  rw [e1, e2]
  rfl

/-- The quadratic form of the gradient in terms of pairs `(x, y)`. -/
theorem pairValue_quadratic (x y : EuclideanSpace ℂ (Fin 2)) :
    WithLp.toLp 2
      ((-(1 / 2) : ℝ) • ((pairValue x y).snd * imQ ![-1, 0, 0] * star (pairValue x y).snd),
        (pairValue x y).fst * (pairValue x y).snd * imQ ![-1, 0, 0]) =
    pairValue !₂[I * conj (x 1) * y 1, I * (conj (x 0) * y 1 - y 0 * x 1)]
      !₂[I * (x 1 * conj (x 1) - y 1 * conj (y 1)) / 2, -(I * (x 0 * x 1 + conj (y 0) * y 1))] := by
  refine pair_ext ?_ ?_
  · ext <;> simp [pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring
  · ext <;> simp [pairValue_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring

/-- The gradient at zero is the perturbation. -/
theorem LinearTube.IsAdapted.extendedSection_gradient_zero (hT : T.IsAdapted he u v b)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ‖p.2‖ < T.radius) (r : ℝ) :
    extendedSection (0, gradient he u (perturbation v b r) 0) (T p) =
      pairValue 0 !₂[-(I * r / 2), 0] := by
  have hd := LinearTube.frameDeriv_eq_zero (hn.mdifferentiableAt (by simp)) hT.direction_eq hp
  have h0 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : Fin 3) :
      frameDeriv e k (fun _ => (0 : V)) (T p) = 0 :=
    LinearTube.frameDeriv_eq_zero mdifferentiableAt_const (fun _ _ => rfl) hp k
  have h1 (k : Fin 3) : quadratic (direction he u (T p)) 0 (Pi.single k 1) = 0 := by
    apply Complex.ext <;> simp [quadratic, spinorInner, clifford, spinorSMul]
  have h2 : diracOperator he u 0 (0 : Y → ℍ[ℝ]) (T p) = 0 := by
    have h3 (k : Fin 3) : frameDeriv e k (0 : Y → ℍ[ℝ]) (T p) = 0 := h0 k
    simp [diracOperator, dirac, spinorDeriv, clifford, h3]
  refine pair_ext ?_ ?_
  · ext <;> simp [extendedSection_apply, MonopoleFloer.gradient, perturbation, pairValue_components,
      hT.field_eq p hp, hT.perturbation_eq p hp, starCurvature, curvature, hd, h0, h1, imQ_re,
      imQ_imI, imQ_imJ, imQ_imK]
    ring
  · ext <;> simp [extendedSection_apply, MonopoleFloer.gradient, perturbation,
      pairValue_components, h2]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The curvature of the vortex on the line and a direction of the plane. -/
theorem vortex_identity (h : IsVortex κ q α) (p : ℝ × ℂ) :
    ρ * (ρ * fderiv ℝ q (ρ * p.2) (flow (T.rotation p.1) (T.shear p.1) p.2)) -
        I * T.rotation p.1 * (ρ * q (ρ * p.2)) + T.shear p.1 * conj (ρ * q (ρ * p.2)) -
      (fderiv ℝ (lineConnection T ρ q) p (0, 1) + I * fderiv ℝ (lineConnection T ρ q) p (0, I)) =
    I * ((ρ ^ 2 * (κ * (1 - ‖α (ρ * p.2)‖ ^ 2)) : ℝ) : ℂ) *
      flow (T.rotation p.1) (T.shear p.1) p.2 := by
  have h1 := h.curvature_eq (ρ * p.2)
  rw [← h1, wirtinger]
  have h2 (z : ℂ) : fderiv ℝ q (ρ * p.2) z =
      z.re * fderiv ℝ q (ρ * p.2) 1 + z.im * fderiv ℝ q (ρ * p.2) I := by
    have hz : z = z.re • (1 : ℂ) + z.im • I := by simp
    conv_lhs => rw [hz, map_add, map_smul, map_smul]
    simp
  rw [fderiv_lineConnection h.contDiff_connection, fderiv_lineConnection h.contDiff_connection, h2]
  set A := flow (T.rotation p.1) (T.shear p.1) p.2
  simp only [flow]
  apply Complex.ext
  · simp [-ofReal_mul, -ofReal_pow]
    ring
  · simp [-ofReal_mul, -ofReal_pow]
    ring

/-- **The equations in a linear tube.** -/
theorem LinearTube.IsAdapted.exists_gradient_eq (hT : T.IsAdapted he u v b)
    (h : IsVortex κ q α) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hw : IsSmoothExtended w)
    (hxy : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → extendedSection w (T p) =
      vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 +
        (ρ * √(2 * κ)) • pairValue (x p.1 (ρ * p.2)) (y p.1 (ρ * p.2)))
    (hp : ‖p.2‖ < T.radius) : ∃ c : ℝ, extendedSection (fun _ => c,
        gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w.2 + orbitDirection he u w.2 w.1) (T p) =
      (ρ * √(2 * κ)) • pairValue (lineFirst κ q α ρ T.rotation T.shear x y p.1 (ρ * p.2))
        (lineSecond κ q α ρ T.rotation T.shear x y p.1 (ρ * p.2)) := by
  set V : FrameFields he SpinorPair := .mk he (extendedSection w) (contMDiff_extendedSection hw)
  have hV : extendedSection.symm ⇑V = w := by
    rw [FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
  have hw0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h17 := extendedSection_gradient_add (v := v) (b := b) hn hw0 V (2 * κ * ρ ^ 2) (T p)
  rw [hV, zero_add, hT.extendedSection_gradient_zero hn hp, coe_sliceOperator,
    extendedSection_pairHessian hn hw0 V.contMDiff, hT.direction_eq p hp] at h17
  obtain ⟨h1, h2, h3⟩ := LinearTube.frameDeriv_vortexSection h.contDiff_connection
    h.contDiff_section hκ hρ (contMDiff_extendedSection hw) hxy hp
  have h4 : V (T p) = pairValue
      (!₂[ρ * q (ρ * p.2), ρ * √(2 * κ) * α (ρ * p.2)] + (ρ * √(2 * κ)) • x p.1 (ρ * p.2))
      (!₂[I * lineConnection T ρ q p, 0] + (ρ * √(2 * κ)) • y p.1 (ρ * p.2)) := by
    refine (hxy p hp).trans ?_
    rw [← pairEquiv_apply (x p.1 (ρ * p.2), y p.1 (ρ * p.2)), ← map_smul]
    exact (map_add pairEquiv (_, _) _).symm
  have h5 (k : Fin 3) : frameDeriv e k V (T p) = _ := h3 k
  have h6 : ((2 : ℝ) • (0 : MonopoleFloer.Field Y).2 (T p)) = 0 := smul_zero _
  simp only [h5, h4] at h17
  rw [h6, show (0 : MonopoleFloer.Field Y).1 (T p) = 0 from rfl,
    hT.tripleValue_linearizationSymbol hn hp, pairValue_quadratic, ← pairEquiv_apply (_, _),
    ← pairEquiv_apply (_, _), ← pairEquiv_apply (_, _), ← map_add, ← map_add, Prod.mk_add_mk,
    Prod.mk_add_mk, pairEquiv_apply] at h17
  generalize hX : (0 + _ + _ : EuclideanSpace ℂ (Fin 2)) = X at h17
  generalize hZ : (!₂[-(I * ((2 * κ * ρ ^ 2 : ℝ) : ℂ) / 2), 0] + _ + _ :
    EuclideanSpace ℂ (Fin 2)) = Z at h17
  set L := (ρ * √(2 * κ)) • lineSecond κ q α ρ T.rotation T.shear x y p.1 (ρ * p.2) with hL
  have hF := flow_ofReal_mul (T.rotation p.1) ρ (T.shear p.1) p.2
  have hv := vortex_identity (T := T) (ρ := ρ) h p
  rw [map_mul, conj_ofReal] at hv
  push_cast at hv
  have hα : fderiv ℝ α (ρ * p.2) (flow (T.rotation p.1) (T.shear p.1) p.2) -
      I * ((conj (q (ρ * p.2)) * flow (T.rotation p.1) (T.shear p.1) p.2).re : ℝ) * α (ρ * p.2) =
        flow (T.rotation p.1) (T.shear p.1) p.2 * del q α (ρ * p.2) / 2 := by
    rw [← along_eq, along, h.dbar_eq_zero]
    ring
  have hl : lineConnection T ρ q p = ρ * (conj (q (ρ * p.2)) *
      flow (T.rotation p.1) (T.shear p.1) p.2).re + T.rotation p.1 / 2 := by
    simp [lineConnection]
    ring
  have hk : √(κ / 2) = √(2 * κ) / 2 := by
    rw [show κ / 2 = 2 * κ / 2 ^ 2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq two_pos.le]
  have hk2 : ((√(2 * κ) : ℝ) : ℂ) ^ 2 = 2 * κ := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  have e1 : X = (ρ * √(2 * κ)) • lineFirst κ q α ρ T.rotation T.shear x y p.1 (ρ * p.2) := by
    rw [← hX, hl]
    simp only [lineFirst, transport, adjointLinearised, bracketFirst, hF, along_eq, del, wirtinger,
      wirtingerBar, fderiv_coordinate h1, fderiv_coordinate h2, map_smul, translationMode, hk]
      at hα ⊢
    generalize √(2 * κ) = k at hk2
    ext i
    fin_cases i
    · simp [LinearTube.field]
      linear_combination I * hv - (1 / 2) * I ^ 2 * ρ ^ 2 *
        flow (T.rotation p.1) (T.shear p.1) p.2 * (1 - ‖α (ρ * p.2)‖ ^ 2) * hk2
    · simp [LinearTube.field] at hα ⊢
      linear_combination I * ρ * k * ρ * hα - T.rotation p.1 / 2 * ρ * k *
        (α (ρ * p.2) + x p.1 (ρ * p.2) 1) * I_mul_I
  have e2 : Z 1 = L 1 := by
    have hβ := h.dbar_eq_zero (ρ * p.2)
    rw [← hZ, hL, hl]
    simp only [lineSecond, cotransport, linearised, bracketSecond, hF, along_eq, dbar, wirtinger,
      wirtingerBar, fderiv_coordinate h1, fderiv_coordinate h2, map_smul] at hβ ⊢
    generalize √(2 * κ) = k
    simp [LinearTube.field, Complex.conj_ofNat]
    linear_combination ρ ^ 2 * k * hβ - T.rotation p.1 / 2 * ρ * k * y p.1 (ρ * p.2) 1 * I_mul_I
  have e3 : (Z 0).im = (L 0).im := by
    have hγ := h.curvature_eq (ρ * p.2)
    have hk3 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
    rw [← hZ, hL]
    simp only [lineSecond, cotransport, linearised, bracketSecond, hF, wirtinger,
      fderiv_coordinate h1, fderiv_coordinate h2, map_smul, Complex.sq_norm, normSq_apply] at hγ ⊢
    generalize √(2 * κ) = k at hk3
    have hr : ((ρ : ℂ) ^ 2).re = ρ ^ 2 := by rw [← ofReal_pow, ofReal_re]
    simp [LinearTube.field, hr] at hγ ⊢
    linear_combination ρ ^ 2 * hγ + 1 / 2 * ρ ^ 2 * ((α (ρ * p.2)).re * (α (ρ * p.2)).re +
      (α (ρ * p.2)).im * (α (ρ * p.2)).im) * hk3
  refine ⟨-(L 0).re, ?_⟩
  rw [← pairEquiv_apply (_, _), ← map_smul, Prod.smul_mk, pairEquiv_apply, ← e1, ← hL]
  have h7 := pairValue_components X Z
  have h8 := pairValue_components X L
  simp only [← h17, extendedSection_apply] at h7
  refine pair_ext ?_ ?_
  · ext
    · simp [extendedSection_apply, imQ_re, pairValue_components]
    · rw [h8.1.2.1, ← e3, ← h7.1.2.1]
      simp [extendedSection_apply]
    · rw [h8.1.2.2.1, ← h7.1.2.2.1]
      simp [extendedSection_apply]
    · rw [h8.1.2.2.2, ← h7.1.2.2.2]
      simp [extendedSection_apply]
  · ext
    · rw [h8.2.1, ← e2, ← h7.2.1]
      rfl
    · rw [h8.2.2.1, ← e2, ← h7.2.2.1]
      rfl
    · rw [h8.2.2.2.1, ← h7.2.2.2.1]
      rfl
    · rw [h8.2.2.2.2, ← h7.2.2.2.2]
      rfl

end SeibergWitten.VortexLine
