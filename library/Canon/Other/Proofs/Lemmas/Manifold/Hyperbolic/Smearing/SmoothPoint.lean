import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.ConeLift

/-!
# Smooth functions of points, read on the cone of forms

A function of points is smooth when it is smooth as a function of forms on the open cone. The
coordinates of a point and the isometries are smooth in this sense, and a map of hyperbolic space
with smooth forms lifts to a smooth map of the cone.

## Main results

* `Canon.UpperHalfSpace3.contDiffOn_lorentzPoint_of_coordinates`
* `Canon.UpperHalfSpace3.contDiffOn_coneLift`
-/

noncomputable section

open Matrix Set Topology Filter
open scoped MatrixGroups ContDiff

namespace Canon.UpperHalfSpace3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The root of the square is smooth on the interior. -/
theorem contDiffOn_sqrt_formInner :
    ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => √(formInner x x)) timelike :=
  contDiff_formInner_self.contDiffOn.sqrt fun _ hx => (formInner_self_pos hx).ne'

/-- The form of the point of a form is smooth. -/
theorem contDiffOn_lorentzPoint :
    ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (rayPoint x)) timelike := by
  refine ((contDiffOn_sqrt_formInner.inv fun x hx =>
    (Real.sqrt_pos.2 (formInner_self_pos hx)).ne').smul contDiffOn_id).congr fun x hx => ?_
  show _ = (√(formInner x x))⁻¹ • x
  conv_rhs => arg 2; rw [eq_smul_lorentzPoint hx]
  rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 (formInner_self_pos hx)).ne', one_smul]

/-- The coordinates of the form of a point. -/
theorem lorentzPoint_coords (p : UpperHalfSpace3) : lorentzPoint p 1 = p.height⁻¹ ∧
    lorentzPoint p 2 = p.height⁻¹ * p.base.re ∧ lorentzPoint p 3 = p.height⁻¹ * p.base.im := by
  simp [lorentzPoint_eq]

/-- The height is smooth. -/
theorem contDiffOn_height : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => (rayPoint x).height) timelike :=
    by
  refine (((contDiff_apply ℝ ℝ (1 : Fin 4)).comp_contDiffOn contDiffOn_lorentzPoint).inv
    fun x _ => ?_).congr fun x _ => ?_
  · simpa [(lorentzPoint_coords _).1] using (rayPoint x).height_pos.ne'
  · simp [(lorentzPoint_coords _).1]

/-- The horizontal coordinate is smooth. -/
theorem contDiffOn_base : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => (rayPoint x).base) timelike := by
  have h : ∀ k : Fin 4,
      ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (rayPoint x) k) timelike := fun k =>
    (contDiff_apply ℝ ℝ k).comp_contDiffOn contDiffOn_lorentzPoint
  refine ((contDiffOn_height.mul (h 2)).smul (contDiffOn_const (c := (1 : ℂ)))).add
    ((contDiffOn_height.mul (h 3)).smul (contDiffOn_const (c := Complex.I))) |>.congr fun x _ => ?_
  obtain ⟨-, h2, h3⟩ := lorentzPoint_coords (rayPoint x)
  have := (rayPoint x).height_pos.ne'
  refine Complex.ext ?_ ?_ <;> simp [h2, h3] <;> field_simp

/-- A map with smooth coordinates has smooth forms. -/
theorem contDiffOn_lorentzPoint_of_coordinates {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hb : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => (f (rayPoint x)).base) timelike)
    (hh : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => (f (rayPoint x)).height) timelike) :
    ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (f (rayPoint x))) timelike := by
  simp only [lorentzPoint_eq]
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hb
  have him := Complex.imCLM.contDiff.comp_contDiffOn hb
  refine (hh.inv fun x _ => (f (rayPoint x)).height_pos.ne').smul (contDiffOn_pi.2 fun k => ?_)
  fin_cases k <;> simp [Complex.normSq_apply]
  · exact ((hre.mul hre).add (him.mul him)).add (hh.pow 2)
  · exact contDiffOn_const
  · exact hre
  · exact him

/-- Congruence carries the interior to itself and the point to its image. -/
theorem congrMatrix_mulVec_timelike (g : SL(2, ℂ)) {x : (Fin 4 → ℝ)} (hx : x ∈ timelike) :
    congrMatrix g *ᵥ x = √(formInner x x) • lorentzPoint (g • rayPoint x) := by
  conv_lhs => rw [eq_smul_lorentzPoint hx]
  rw [Matrix.mulVec_smul, ← lorentzPoint_smul]

/-- Smoothness is kept by the isometries of the source. -/
theorem contDiffOn_comp_smul {φ : UpperHalfSpace3 → E}
    (hφ : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => φ (rayPoint x)) timelike) (g : SL(2, ℂ)) :
    ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => φ (g • rayPoint x)) timelike := by
  have hlin : ContDiff ℝ ∞ fun x : (Fin 4 → ℝ) => congrMatrix g *ᵥ x :=
    (Matrix.toLin' (congrMatrix g)).toContinuousLinearMap.contDiff
  refine (hφ.comp hlin.contDiffOn fun x hx => ?_).congr fun x hx => ?_
  · rw [congrMatrix_mulVec_timelike g hx]
    exact smul_mem_timelike (lorentzPoint_timelike _) (Real.sqrt_pos.2 (formInner_self_pos hx))
  · simp only [Function.comp_apply, congrMatrix_mulVec_timelike g hx,
      rayPoint_smul_lorentzPoint (Real.sqrt_pos.2 (formInner_self_pos hx))]

/-- The forms of the images under an isometry of smooth forms are smooth. -/
theorem contDiffOn_smul_comp {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (f (rayPoint x))) timelike) (g :
        SL(2, ℂ)) :
    ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (g • f (rayPoint x))) timelike := by
  simp only [lorentzPoint_smul]
  exact (Matrix.toLin' (congrMatrix g)).toContinuousLinearMap.contDiff.comp_contDiffOn hf

/-- The lift of a map with smooth forms is smooth. -/
theorem contDiffOn_coneLift {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ ∞ (fun x : (Fin 4 → ℝ) => lorentzPoint (f (rayPoint x))) timelike) :
    ContDiffOn ℝ ∞ (coneLift f) timelike :=
  contDiffOn_sqrt_formInner.smul hf

/-- A map with smooth lift is continuous. -/
theorem continuous_of_contDiffOn_coneLift {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : ContDiffOn ℝ ∞ (coneLift f) timelike) : Continuous f := by
  have h : f = fun p => rayPoint (coneLift f (lorentzPoint p)) := funext fun p => by
    rw [rayPoint_coneLift f (lorentzPoint_timelike p), ← one_smul ℝ (lorentzPoint p),
      rayPoint_smul_lorentzPoint one_pos]
  rw [h]
  refine continuousOn_rayPoint.comp_continuous
    (hf.continuousOn.comp_continuous continuous_lorentzPoint lorentzPoint_timelike) fun p => ?_
  exact coneLift_mem f (lorentzPoint_timelike p)

end Canon.UpperHalfSpace3

end
