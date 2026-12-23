/-
Definitions and first lemmas: the coordinate frame of the flat torus.
-/
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Manifold.FrameCalculus
import Canon.Manifold.FrameSobolev
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The coordinate frame of the flat torus: definitions and first lemmas

## Main definitions

* `Manifold.FlatTorus.torusFrame`: the frame of the coordinate vector fields of the flat torus.
* `Manifold.FlatTorus.haar d`: the Haar measure of mass one of the torus, the product of the
  Haar measures of mass one of the circles.
* `Manifold.FlatTorus.torusPhase n`: the character `exp (2 π i ∑ j, n j * x j)` of the torus.

## Main results

* `Manifold.FlatTorus.isLocalFrameOn_torusFrame`: the coordinate fields form a smooth frame.
* `Manifold.FlatTorus.mfderiv_proj_eq_fderiv`, `Manifold.FlatTorus.frameDeriv_torusFrame_proj`:
  the differential of a function on the torus is the derivative of its pull-back to `ℝᵈ`.
-/

open Set Filter Topology MeasureTheory Module
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- The frame of the coordinate vector fields on the flat torus: the `i`-th field is the
constant vector field with value the `i`-th vector of the standard basis of `ℝᵈ`. -/
def torusFrame : Fin d → (q : FlatTorus d) → TangentSpace (𝓡 d) q :=
  fun i _ => EuclideanSpace.single i (1 : ℝ)

/-- The value of a field of the frame of the torus. -/
theorem torusFrame_apply (i : Fin d) (q : FlatTorus d) :
    torusFrame i q = (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := rfl

/-- The fields of the frame of the torus are smooth: in the preferred charts they are constant,
the changes of coordinates being translations. -/
theorem contMDiff_torusFrame (i : Fin d) :
    ContMDiff (𝓡 d) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun q : FlatTorus d => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) q
        (torusFrame i q) : TangentBundle (𝓡 d) (FlatTorus d))) := by
  intro q₀
  rw [Bundle.contMDiffAt_section]
  have hev : (fun q : FlatTorus d =>
      (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) q₀
        (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) q (torusFrame i q))).2) =ᶠ[𝓝 q₀]
      fun _ => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := by
    have hs : (extChartAt (𝓡 d) q₀).source ∈ 𝓝 q₀ := extChartAt_source_mem_nhds q₀
    filter_upwards [hs] with q hq
    rw [TangentBundle.trivializationAt_apply]
    have h := tangentCoordChange_eq_id (x := q) (y := q₀) (z := q) (mem_extChartAt_source q) hq
    rw [tangentCoordChange_def] at h
    simp only [extChartAt, mfld_simps] at h ⊢
    rw [h]
    rfl
  exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- The coordinate vector fields form a smooth frame of the flat torus. -/
theorem isLocalFrameOn_torusFrame :
    IsLocalFrameOn (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞ (torusFrame (d := d)) univ where
  linearIndependent {q} _ := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent
    have h2 : (fun i => torusFrame i q) = ⇑(EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
      funext i
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, torusFrame_apply]
    rw [h2]
    exact h
  generating {q} _ := by
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq
    have h2 : (fun i => torusFrame i q) = ⇑(EuclideanSpace.basisFun (Fin d) ℝ).toBasis := by
      funext i
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, torusFrame_apply]
    rw [h2]
    exact h.ge
  contMDiffOn i := (contMDiff_torusFrame i).contMDiffOn

/-- A function which is the composite of a function on the torus with the covering projection is
invariant under the translations which exchange two points of a fibre. -/
theorem comp_proj_add_sub {α : Type*} (f : FlatTorus d → α) {x y : EuclideanSpace ℝ (Fin d)}
    (h : proj x = proj y) : (fun z => (f ∘ proj) (z + (y - x))) = f ∘ proj := by
  funext z
  simp only [Function.comp_apply]
  rw [exists_translation h z]

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The covering projection is an open quotient map. -/
theorem isOpenQuotientMap_proj :
    IsOpenQuotientMap (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  ⟨proj_surjective, continuous_proj, isOpenMap_proj⟩

/-- In every preferred chart a function on the torus reads as its composite with the covering
projection. -/
theorem writtenInExtChartAt_eq (q : FlatTorus d) (f : FlatTorus d → V) :
    writtenInExtChartAt (𝓡 d) 𝓘(ℝ, V) q f = f ∘ proj := by
  funext z
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, Function.comp_apply,
    PartialEquiv.refl_coe, id_eq]
  rw [extChartAt_symm_apply]

/-- A function on the torus is differentiable at a point exactly when its composite with the
covering projection is differentiable at a point, any point, above it. -/
theorem mdifferentiableAt_proj_iff (f : FlatTorus d → V) (x : EuclideanSpace ℝ (Fin d)) :
    MDifferentiableAt (𝓡 d) 𝓘(ℝ, V) f (proj x) ↔ DifferentiableAt ℝ (f ∘ proj) x := by
  have hy : proj x = proj (extChartAt (𝓡 d) (proj x) (proj x)) :=
    (proj_extChartAt (proj x) (mem_extChartAt_source (proj x))).symm
  have htr : DifferentiableAt ℝ (f ∘ proj) (extChartAt (𝓡 d) (proj x) (proj x)) ↔
      DifferentiableAt ℝ (f ∘ proj) x := by
    have h1 := differentiableAt_comp_add_right (𝕜 := ℝ) (f := f ∘ proj) (x := x)
      (extChartAt (𝓡 d) (proj x) (proj x) - x)
    rw [comp_proj_add_sub f hy, add_sub_cancel] at h1
    exact h1.symm
  rw [mdifferentiableAt_iff, writtenInExtChartAt_eq, modelWithCornersSelf_coe, range_id,
    differentiableWithinAt_univ, htr]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨isOpenQuotientMap_proj.continuousAt_comp_iff.1 h.continuousAt, h⟩

/-- The differential of a function on the torus is the derivative of its composite with the
covering projection. -/
theorem mfderiv_proj_eq_fderiv (f : FlatTorus d → V) (x : EuclideanSpace ℝ (Fin d)) :
    mfderiv (𝓡 d) 𝓘(ℝ, V) f (proj x) = fderiv ℝ (f ∘ proj) x := by
  by_cases h : MDifferentiableAt (𝓡 d) 𝓘(ℝ, V) f (proj x)
  · have hy : proj x = proj (extChartAt (𝓡 d) (proj x) (proj x)) :=
      (proj_extChartAt (proj x) (mem_extChartAt_source (proj x))).symm
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := f ∘ proj) (x := x)
      (extChartAt (𝓡 d) (proj x) (proj x) - x)
    rw [comp_proj_add_sub f hy, add_sub_cancel] at h1
    rw [h.mfderiv, writtenInExtChartAt_eq, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, h1]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h,
      fderiv_zero_of_not_differentiableAt (fun h' => h ((mdifferentiableAt_proj_iff f x).2 h'))]
    rfl

/-- The derivative of a function on the torus along a coordinate vector field is the partial
derivative of its composite with the covering projection. -/
theorem frameDeriv_torusFrame_proj (i : Fin d) (f : FlatTorus d → V)
    (x : EuclideanSpace ℝ (Fin d)) :
    frameDeriv torusFrame i f (proj x) = fderiv ℝ (f ∘ proj) x (EuclideanSpace.single i 1) := by
  rw [frameDeriv, mfderiv_proj_eq_fderiv]
  rfl

/-- The Haar measure of mass one on the flat torus: the product of the Haar measures of mass one
of the circles `ℝ / ℤ`. -/
def haar (d : ℕ) : Measure (FlatTorus d) :=
  Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The Haar measure of the torus has mass one. -/
instance isProbabilityMeasure_haar : IsProbabilityMeasure (haar d) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle)))

/-- The character of the flat torus with frequency `n`: the function induced by
`x ↦ exp (2 π i ∑ j, n j * x j)`. -/
def torusPhase (n : Fin d → ℤ) (q : FlatTorus d) : ℂ :=
  UnitAddTorus.mFourier n (q : UnitAddTorus (Fin d))

/-- The character with frequency `n`, read on `ℝᵈ`. -/
theorem torusPhase_proj (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    torusPhase n (proj x) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (x j : ℂ)) := by
  have h : torusPhase n (proj x) = ∏ j, fourier (n j) ((x j : ℝ) : AddCircle (1 : ℝ)) := rfl
  rw [h, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The characters of the torus have modulus one. -/
theorem norm_torusPhase (n : Fin d → ℤ) (q : FlatTorus d) : ‖torusPhase n q‖ = 1 := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [torusPhase_proj]
  have h : (2 * Real.pi * Complex.I * ∑ j, (n j : ℂ) * (x j : ℂ) : ℂ) =
      ((2 * Real.pi * ∑ j, (n j : ℝ) * x j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

end FlatTorus

end Manifold
