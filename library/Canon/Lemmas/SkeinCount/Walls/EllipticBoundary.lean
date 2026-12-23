/-
Lemmas only: the direction of the boundary circle created at an elliptic crossing.
-/
import Canon.Lemmas.SkeinCount.Walls.Direction
import Canon.Lemmas.SkeinCount.Walls.EllipticModel

/-!
# The boundary circle of an elliptic smoothing

Where a piece of a curve is the smoothing of radius `r`, its boundary circle goes to the circle of
radius `2r` of the plane `x₃ = 0`, run clockwise by the boundary with the surface on its left.

* `SkeinsOnBranes.NodalMap.IsModelParam.exists_pos_smul_partialDeriv`: the direction of the circle.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- **The direction of the new boundary circle.**  Where a model piece is the smoothing, the
boundary of the curve is run, in the coordinates, clockwise along the circle of radius `2r`. -/
theorem NodalMap.IsModelParam.exists_pos_smul_partialDeriv {u : NodalMap E X} {U : Set X}
    {Φ : X → Fin 3 → ℂ} {r : ℝ} {ψ : Unit → ℂ → u.carrier}
    (h : u.IsModelParam U Φ (ellipticDomain r) (fun _ => ellipticSmoothing r) ψ) (hr : 0 < r)
    (hU : IsOpen U) (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U) {w : ℂ} (hw : ‖w‖ = r) :
    ∃ l : ℝ, 0 < l ∧
      (show E →L[ℝ] (Fin 3 → ℂ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun (ψ () w)))
          (u.partialDeriv (ψ () w) 1) =
        l • ![((2 * w.im : ℝ) : ℂ), ((-(2 * w.re) : ℝ) : ℂ), 0] := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ hr.ne')
  have hD : ∀ _ : Unit, IsModelDomain (ellipticDomain r) (ellipticSmoothing r) := fun _ =>
    isModelDomain_ellipticSmoothing hr
  set c : ℝ → ℂ := fun x => w * Complex.exp (-((x : ℂ) * Complex.I)) with hc
  have hcn : ∀ x, ‖c x‖ = r := fun x => by simp [hc, Complex.norm_exp, hw]
  have hc0 : c 0 = w := by simp [hc]
  have hcb : ∀ x, c x ∈ ellipticDomain r ∧ c x ∉ interior (ellipticDomain r) := fun x =>
    ⟨(hcn x).ge, by rw [interior_ellipticDomain hr.ne']; exact fun hx => lt_irrefl r (hcn x ▸ hx)⟩
  have hcd : HasDerivAt c (-Complex.I * w) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -((x : ℂ) * Complex.I)) (-(1 * Complex.I)) 0 :=
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).neg
    simpa [hc, mul_comm] using h1.cexp.const_mul w
  have hcs : ContDiff ℝ ∞ c :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).neg.cexp)
  have hspeed : 0 < BorderedRiemannSurface.boundarySpeed (fun x => ψ () (c x)) univ 0 := by
    refine h.boundarySpeed_pos hD hU hΦ (i := ()) hcd
      (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hw0) (Eventually.of_forall hcb) ?_
    refine eventually_nhdsWithin_of_forall fun a (ha : 0 < a) => ?_
    show r ≤ ‖c 0 + a • (Complex.I * (-Complex.I * w))‖
    have e : c 0 + a • (Complex.I * (-Complex.I * w)) = ((1 + a : ℝ) : ℂ) * w := by
      rw [hc0, Complex.real_smul, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, hw, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith
  -- the composite is the smoothing along the circle
  have hv : HasDerivAt (fun x => Φ (u.toFun (ψ () (c x))))
      ![((2 * w.im : ℝ) : ℂ), ((-(2 * w.re) : ℝ) : ℂ), 0] 0 := by
    have e : (fun x => Φ (u.toFun (ψ () (c x)))) = ellipticSmoothing r ∘ c :=
      funext fun x => h.eq_model () _ (hcb x).1
    rw [e, ← smul_deriv_ellipticSmoothing_of_norm_eq hr hw]
    exact (hasDerivAt_ellipticSmoothing hw0).scomp_of_eq (0 : ℝ) hcd hc0.symm
  have h1 := NodalMap.exists_pos_smul_partialDeriv (δ := fun x => ψ () (c x))
    ((hΦ.contMDiffAt (hU.mem_nhds (h.toFun_mem (hcb 0).1))).mdifferentiableAt (by simp))
    ((h.contMDiffOn ()).comp_contMDiff hcs.contMDiff fun x => (hcb x).1)
    (fun x => (h.mem_boundary_iff hD hU hΦ.continuousOn (hcb x).1).2 (hcb x).2) hspeed hv
  rwa [hc0] at h1

end SkeinsOnBranes
