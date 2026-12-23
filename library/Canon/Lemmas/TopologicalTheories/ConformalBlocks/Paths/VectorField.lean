/-
Motions of a constant path of pointed curves are meromorphic vector fields.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# Motions of a constant path

The derivative in time of a smooth family of holomorphic functions is holomorphic, so along a
constant path the vector field of a motion has, in every holomorphic coordinate off the points, a
holomorphic speed.

## Main results

* `FarTopology.ConformalBlocks.differentiableAt_deriv_family`: derivatives of holomorphic families.
* `FarTopology.ConformalBlocks.PointedCurve.differentiableAt_mfderiv_of_isMotion_const`: the field
  of a motion of a constant path, read in a coordinate.
-/

open BordismB Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **The derivative in time of a smooth family of holomorphic functions is holomorphic.** -/
theorem differentiableAt_deriv_family {G : ℝ × ℂ → ℂ} {P : Set (ℝ × ℂ)} (hP : IsOpen P)
    (hG : ContDiffOn ℝ ∞ G P) (hC : ∀ q ∈ P, DifferentiableAt ℂ (fun w => G (q.1, w)) q.2)
    {t : ℝ} {w : ℂ} (hw : (t, w) ∈ P) :
    DifferentiableAt ℂ (fun u => deriv (fun τ => G (τ, u)) t) w := by
  set D : ℝ × ℂ → (ℝ × ℂ →L[ℝ] ℂ) := fderiv ℝ G
  have hd : ∀ q ∈ P, HasFDerivAt G (D q) q := fun q hq =>
    ((hG.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hq)).hasFDerivAt
  have hCR : ∀ q ∈ P, D q (0, Complex.I) = Complex.I • D q (0, 1) := fun q hq => by
    have h := (differentiableAt_complex_iff_differentiableAt_real.1 (hC q hq)).2
    have e : fderiv ℝ (fun v => G (q.1, v)) q.2 = (D q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
      ((hd q hq).comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
    rw [e] at h
    exact h
  have hD : HasFDerivAt D (fderiv ℝ D (t, w)) (t, w) :=
    (((hG.contDiffAt (hP.mem_nhds hw)).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
  set L := fderiv ℝ D (t, w)
  have hsymm : ∀ a b, L a b = L b a :=
    (second_derivative_symmetric_of_eventually
      (eventually_of_mem (hP.mem_nhds hw) hd) hD)
  have hF : HasFDerivAt (fun u => D (t, u) (1, 0))
      (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).comp L).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
    (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).hasFDerivAt).comp (t, w) hD).comp w
      (hasFDerivAt_prodMk_right t w)
  have hCRdiff : L (1, 0) (0, Complex.I) = Complex.I • L (1, 0) (0, 1) := by
    have h₁ : HasFDerivAt (fun q => D q (0, Complex.I))
        ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), Complex.I)).comp L) (t, w) :=
      (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), Complex.I)).hasFDerivAt.comp (t, w) hD
    have h₂ : HasFDerivAt (fun q => Complex.I • D q (0, 1))
        (Complex.I • (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℂ))).comp L) (t, w) :=
      ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℂ))).hasFDerivAt.comp (t, w) hD).const_smul
        Complex.I
    exact DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq
      (eventually_of_mem (hP.mem_nhds hw) hCR))) (1, 0)
  have hev : (fun u => deriv (fun τ => G (τ, u)) t) =ᶠ[𝓝 w] fun u => D (t, u) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hP.mem_nhds hw)] with u hu
    exact ((hd (t, u) hu).comp_hasDerivAt t (f := fun τ : ℝ => (τ, u))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))).deriv
  refine DifferentiableAt.congr_of_eventuallyEq
    (differentiableAt_complex_iff_differentiableAt_real.2 ⟨hF.differentiableAt, ?_⟩) hev
  rw [hF.fderiv]
  show L (0, Complex.I) (1, 0) = Complex.I • L (0, 1) (1, 0)
  rw [hsymm (0, Complex.I), hsymm (0, 1), hCRdiff]

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- **The field of a motion of a constant path, read in a coordinate, is holomorphic** off the
points. -/
theorem differentiableAt_mfderiv_of_isMotion_const {c : PointedCurve S m} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    (h : ∀ x ∉ Set.range c.point, ∃ z, IsCoordinateFamilyAt (fun _ => c) z t x ∧
      ∃ W ∈ 𝓝 x, c.complexStructure.IsHolomorphicOn (flowSpeed z t V) W)
    {e : OpenPartialHomeomorph S.surface.carrier ℂ}
    (he : letI := c.complexStructure.chartedSpace; e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω
        S.surface.carrier)
    (hes : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target)
    (hef : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    {w : ℂ} (hw : w ∈ e.target) (hoff : e.symm w ∉ Set.range c.point) :
    DifferentiableAt ℂ (fun u =>
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e (e.symm u) (V (e.symm u)) : ℂ)) w := by
  let := c.complexStructure.chartedSpace
  have : RiemannSurface S.surface.carrier := c.complexStructure.isRiemannSurface
  obtain ⟨z, ⟨U, hU, hz, hhol, hbij⟩, W, hW, hspeed⟩ := h _ hoff
  obtain ⟨O, hOU, hO, hOmem⟩ := mem_nhds_iff.1 hU
  set G : ℝ × ℂ → ℂ := fun q => z q.1 (e.symm q.2)
  set j : ℝ × ℂ → ℝ × S.surface.carrier := fun q => (q.1, e.symm q.2)
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j (univ ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hes.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  set P : Set (ℝ × ℂ) := (univ ×ˢ e.target) ∩ j ⁻¹' O
  have hP : IsOpen P :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod e.open_target) hO
  have hG : ContDiffOn ℝ ∞ G P :=
    contMDiffOn_iff_contDiffOn.1 (hz.comp (hj.mono inter_subset_left) fun q hq => hOU hq.2)
  have hC : ∀ q ∈ P, DifferentiableAt ℂ (fun u => G (q.1, u)) q.2 := fun q hq =>
    mdifferentiableAt_iff_differentiableAt.1 ((hhol q.1 _ (hOU hq.2)).comp q.2
      (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds hq.1.2)).mdifferentiableAt (by simp)))
  have hwP : (t, w) ∈ P := ⟨⟨trivial, hw⟩, hOmem⟩
  obtain ⟨W', hWW', hW'o, hW'mem⟩ := mem_nhds_iff.1 hW
  have hn : ∀ᶠ u in 𝓝 w, (t, u) ∈ P ∧ e.symm u ∈ W' := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hP.mem_nhds hwP), (e.symm.continuousAt hw).preimage_mem_nhds
          (hW'o.mem_nhds hW'mem)] with u h₁ h₂
    exact ⟨h₁, h₂⟩
  -- the speed of the family in terms of that of the coordinate
  set g : ℂ → ℂ := fun u =>
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e (e.symm u) (V (e.symm u)) : ℂ)
  set a : ℂ → ℂ := deriv fun u => G (t, u)
  have hchain : ∀ u, (t, u) ∈ P → ∀ v : TangentSpace (𝓡 2) (e.symm u),
      (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) (e.symm u) v) =
        a u * (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e (e.symm u) v) := by
    intro u hu v
    have hsrc : e.symm u ∈ e.source := e.map_target hu.1.2
    have hev : z t =ᶠ[𝓝 (e.symm u : S.surface.carrier)] fun y => G (t, e y) := by
      filter_upwards [e.open_source.mem_nhds hsrc] with y hy
      exact congrArg (z t) (e.left_inv hy).symm
    have hd : HasDerivAt (fun r => G (t, r)) (a u) (e (e.symm u)) := by
      rw [e.right_inv hu.1.2]
      exact (hC _ hu).hasDerivAt
    rw [hev.mfderiv_eq]
    exact DFunLike.congr_fun ((hd.complexToReal_fderiv.hasMFDerivAt).comp _
      ((hef.contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv v
  have hformula : ∀ u, (t, u) ∈ P →
      flowSpeed z t V (e.symm u) = deriv (fun τ => G (τ, u)) t + a u * g u := fun u hu => by
    simp only [flowSpeed]
    exact congrArg (_ + ·) (hchain u hu (V (e.symm u)))
  have ha0 : a w ≠ 0 := by
    intro h0
    have hzero : ∀ v : TangentSpace (𝓡 2) (e.symm w),
        (show ℂ from mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) (e.symm w) v) = 0 := fun v =>
      (hchain w hwP v).trans ((congrArg (· * _) h0).trans (zero_mul _))
    let one' : ℂ := 1
    obtain ⟨v, hv⟩ := hbij.2 one'
    exact one_ne_zero (α := ℂ) (hv.symm.trans (hzero v))
  have hflow : DifferentiableAt ℂ (fun u => flowSpeed z t V (e.symm u)) w :=
    mdifferentiableAt_iff_differentiableAt.1 ((hspeed _ (mem_of_mem_nhds hW)).comp w
      (((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
        (e.open_target.mem_nhds hw)).mdifferentiableAt (by simp)))
  have ha : DifferentiableAt ℂ a w := by
    have hon : DifferentiableOn ℂ (fun u => G (t, u)) {u | (t, u) ∈ P} := fun u hu =>
      (hC _ hu).differentiableWithinAt
    exact ((hon.analyticOnNhd (hP.preimage (continuous_const.prodMk continuous_id))) w
      hwP).deriv.differentiableAt
  refine ((hflow.sub (differentiableAt_deriv_family hP hG hC hwP)).div ha ha0).congr_of_eventuallyEq
    ?_
  filter_upwards [hn, ha.continuousAt.eventually_ne ha0] with u hu hau
  show g u = _ / a u
  simp only [Pi.sub_apply]
  rw [hformula u hu.1]
  field_simp
  ring

end PointedCurve

end FarTopology.ConformalBlocks

end
