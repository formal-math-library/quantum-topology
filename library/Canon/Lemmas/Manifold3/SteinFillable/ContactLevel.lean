/-
The field of complex tangencies to the levels of a function on a complex surface.
-/
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Dolbeault.RealChange
import Canon.Lemmas.Manifold3.SteinFillable.LevelFrame
import Canon.Lemmas.Manifold3.SteinFillable.LeviChart

/-!
# Contact levels

The complex tangencies to a level of a function `f` on a complex surface are the kernel of the
one-form `-df ∘ i` on the level.  This is a positive contact form if and only if the level is
strictly pseudoconvex.

## Main definition

* `Manifold3.SteinFillable.levelForm f`: the one-form `-df ∘ i`.

## Main result

* `Manifold3.SteinFillable.wedgeOne_levelForm_pos_iff`
-/

open scoped Manifold Topology ContDiff
open Set Filter

noncomputable section

namespace Manifold3.SteinFillable

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]

/-- The one-form `-φ ∘ i` of a functional `φ` on the complex plane. -/
def rotatedForm : (ℂ × ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  -ContinuousLinearMap.comp
    (ContinuousAlternatingMap.ofSubsingletonLIE 0).toContinuousLinearEquiv.toContinuousLinearMap
    ((ContinuousLinearMap.compL ℝ (ℂ × ℂ) (ℂ × ℂ) ℝ).flip (Complex.I • .id ℝ (ℂ × ℂ)))

/-- The one-form `-df ∘ i` of a function on a complex surface.  On a level of `f` it vanishes on the
complex tangencies. -/
def levelForm (f : V → ℝ) (x : V) : TangentSpace 𝓘(ℝ, ℂ × ℂ) x [⋀^Fin 1]→L[ℝ] ℝ :=
  rotatedForm (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x)

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {f : V → ℝ}

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The values of the form `-φ ∘ i`. -/
theorem rotatedForm_apply (φ : ℂ × ℂ →L[ℝ] ℝ) (v : Fin 1 → ℂ × ℂ) :
    rotatedForm φ v = -φ (Complex.I • v 0) :=
  rfl

/-- The form `-df ∘ i` in a chart. -/
theorem formInChart_levelForm (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (x₀ : V) {z : ℂ × ℂ}
    (hz : z ∈ (chartAt (ℂ × ℂ) x₀).target) :
    Manifold.formInChartB 𝓘(ℝ, ℂ × ℂ) x₀ (levelForm f) z =
      rotatedForm (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x₀).symm) z) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (chartAt (ℂ × ℂ) x₀).source, chartAt (ℂ × ℂ) x₀ x = z :=
    ⟨_, (chartAt (ℂ × ℂ) x₀).map_target hz, (chartAt (ℂ × ℂ) x₀).right_inv hz⟩
  have hx' : x ∈ (extChartAt 𝓘(ℝ, ℂ × ℂ) x₀).source := by rwa [extChartAt_source]
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (chartAt (ℂ × ℂ) x₀).symm
      (chartAt (ℂ × ℂ) x₀ x) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ x₀) ((chartAt (ℂ × ℂ) x₀).map_source hx)
  have h1 : ∀ w : ℂ × ℂ, fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x₀).symm) (chartAt (ℂ × ℂ) x₀ x) w =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x (tangentCoordChange 𝓘(ℝ, ℂ × ℂ) x₀ x x w) := fun w => by
    have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange
      (I := 𝓘(ℝ, ℂ × ℂ)) hx
    simp only [mfld_simps, mfderivWithin_univ] at h2
    rw [← h2, ← mfderiv_eq_fderiv, mfderiv_comp _ (hf.mdifferentiableAt (by simp)) hd]
    rw [(chartAt (ℂ × ℂ) x₀).left_inv hx]
    rfl
  ext v
  suffices h : ∀ p, p = x → levelForm f p
      (fun i => tangentCoordChange 𝓘(ℝ, ℂ × ℂ) x₀ p p (v i)) =
        rotatedForm (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x₀).symm) (chartAt (ℂ × ℂ) x₀ x)) v from
    h _ ((chartAt (ℂ × ℂ) x₀).left_inv hx)
  rintro p rfl
  rw [rotatedForm_apply, h1, Manifold.tangentCoordChange_real hx' (mem_extChartAt_source _)]
  exact congrArg (fun w : ℂ × ℂ => -(mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f p w))
    ((tangentCoordChange 𝓘(ℂ, ℂ × ℂ) x₀ p p).map_smul Complex.I (v 0)).symm

/-- The form `-df ∘ i` is smooth. -/
theorem isSmoothForm_levelForm (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) :
    Manifold.IsSmoothForm 𝓘(ℝ, ℂ × ℂ) (levelForm f) := fun x₀ => by
  have h1 : ContDiffOn ℝ ∞ (fun z => rotatedForm (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x₀).symm) z))
      (chartAt (ℂ × ℂ) x₀).target := fun z hz => by
    have h2 := contDiffAt_comp_chartAt_symm hf ((chartAt (ℂ × ℂ) x₀).map_target hz)
    rw [(chartAt (ℂ × ℂ) x₀).right_inv hz] at h2
    exact (rotatedForm.contDiff.contDiffAt.comp z (h2.fderiv_right (by simp))).contDiffWithinAt
  simpa only [mfld_simps] using h1.congr fun z hz => formInChart_levelForm hf x₀ hz

/-- The exterior derivative of the form `-df ∘ i`. -/
theorem extDeriv_levelForm (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (x : V) (u v : ℂ × ℂ) :
    Manifold.extDeriv 𝓘(ℝ, ℂ × ℂ) (levelForm f) x ![u, v] =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v (Complex.I • u) -
        fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) u
          (Complex.I • v) := by
  have h1 : Manifold.formInChartB 𝓘(ℝ, ℂ × ℂ) x (levelForm f) =ᶠ[𝓝 (chartAt (ℂ × ℂ) x x)]
      fun z => rotatedForm (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm) z) := by
    filter_upwards [(chartAt (ℂ × ℂ) x).open_target.mem_nhds (mem_chart_target _ x)] with z hz
    exact formInChart_levelForm hf x hz
  have h2 := ((contDiffAt_comp_chartAt_symm hf (mem_chart_source _ x)).fderiv_right (m := 1)
    (by norm_cast)).differentiableAt one_ne_zero
  have h3 := (rotatedForm.hasFDerivAt.comp _ h2.hasFDerivAt).congr_of_eventuallyEq h1
  have h4 := Manifold.extDeriv_apply_eq_fderivWithin (isSmoothForm_levelForm hf) x u v
  simp only [mfld_simps, fderivWithin_univ] at h4
  rw [h4, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, rotatedForm_apply, Matrix.cons_val_zero]
  ring

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The differential of a function in the chart at the point. -/
theorem mfderiv_eq_fderiv_chartAt (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (x : V) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x =
      fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) := by
  rw [(hf.mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  rfl

/-- **Contact levels.**  At a regular point the level of a function on a complex surface is a
positive contact manifold, its contact planes being the complex tangencies, if and only if it is
pseudoconvex. -/
theorem wedgeOne_levelForm_pos_iff (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) {x : V}
    (hx : ¬Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x) :
    (∀ e : Fin 3 → TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
      (∀ j, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x (e j) = 0) →
        IsSteinFillable.IsBoundaryFrame (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x) e →
          0 < Manifold.wedgeOne 𝓘(ℝ, ℂ × ℂ) (ContinuousLinearMap.mul ℝ ℝ) (levelForm f)
            (Manifold.extDeriv 𝓘(ℝ, ℂ × ℂ) (levelForm f)) x e) ↔ IsLeviPositiveAt f f x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ × ℂ →L[ℝ] ℝ, φ = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x := ⟨_, rfl⟩
  have hφ0 : φ ≠ 0 := fun h => hx ⟨hf.mdifferentiableAt (by simp), hφ.symm.trans h⟩
  rw [IsLeviPositiveAt, ← mfderiv_eq_fderiv_chartAt hf, ← hφ]
  refine forall_isBoundaryFrame_iff hφ0 (η := (Manifold.wedgeOne 𝓘(ℝ, ℂ × ℂ)
    (ContinuousLinearMap.mul ℝ ℝ) (levelForm f)
      (Manifold.extDeriv 𝓘(ℝ, ℂ × ℂ) (levelForm f)) x).toAlternatingMap) fun r v hr hv hv' => ?_
  have h1 : ∀ u : ℂ × ℂ, levelForm f x ![u] = -φ (Complex.I • u) := fun u => by
    rw [hφ]
    exact rotatedForm_apply _ _
  refine (Manifold.wedgeOne_apply_two _ _ _ x r v (Complex.I • v)).trans ?_
  have h2 : φ (Complex.I • Complex.I • v) = 0 := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hv, neg_zero]
  rw [h1, h1, h1, hv', h2, extDeriv_levelForm hf]
  simp only [ContinuousLinearMap.mul_apply', smul_smul, Complex.I_mul_I]
  simp only [neg_one_smul, map_neg]
  ring

end Manifold3.SteinFillable
