/-
Flat space as a bifold without singular set, with the data for testing twisted instanton
complexes on it.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Manifold.ChartFrame

/-!
# Flat space for twisted complexes

Directions of unit fields on space and in two charts of it, the standard orientation, and the
values at the origin of the unperturbed extended Hessian on a few pairs of forms, at the product
connection and at the connection `J dx₀`.
-/

noncomputable section

namespace FarTopology.Excision.SpaceModel

open scoped Manifold ContDiff Topology
open Set Filter Module
open InstantonWeb InstantonWeb.FlatModel

/-- The lift in one piece on all of space. -/
def trivialLift : SpinLift trivialBundle (univ \ ((∅ : Set (Coord 3)) ∪ ∅)) :=
  flatLift (by simp)

/-- The perturbation without terms. -/
abbrev noPerturbation : Perturbation (smoothAtlas 3) univ ∅ := []

/-- The components of the product connection. -/
def flatForm : FrameOneForm (smoothAtlas 3) := fun _ _ _ => 0

/-- The components `J dx₀`. -/
def axisForm : FrameOneForm (smoothAtlas 3) := fun _ _ μ => if μ = 0 then generator else 0

/-- The generator of the rotations about the axis `1`. -/
def sideGenerator : End3 := ofMatrix !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- The direction of `∂/∂x₀`. -/
def axisDir : (smoothAtlas 3).Index → Coord 3 → Coord 3 := fun _ _ => EuclideanSpace.single 0 1

/-- The direction that turns with `x₂` in the plane of the first two axes. -/
def turnDir : (smoothAtlas 3).Index → Coord 3 → Coord 3 :=
  fun _ x => pt (Real.cos (x 2)) (Real.sin (x 2)) 0

/-- A direction that jumps on the plane `x₀ = 0`. -/
def roughDir : (smoothAtlas 3).Index → Coord 3 → Coord 3 :=
  fun _ x => EuclideanSpace.single 0 (if 0 ≤ x 0 then 1 else -1)

/-- The flat metric has the unit Gram matrix. -/
theorem gram_eq_one (x : Coord 3) : flatMetric.gram () x = 1 := rfl

/-- The axis field has length one. -/
theorem unit_axisDir (i : (smoothAtlas 3).Index) (x : Coord 3) :
    ∑ μ, ∑ ν, flatMetric.gram i x μ ν * axisDir i x μ * axisDir i x ν = 1 := by
  obtain ⟨⟩ := i
  simp [gram_eq_one, axisDir, Matrix.one_apply]

/-- The turning field has length one. -/
theorem unit_turnDir (i : (smoothAtlas 3).Index) (x : Coord 3) :
    ∑ μ, ∑ ν, flatMetric.gram i x μ ν * turnDir i x μ * turnDir i x ν = 1 := by
  obtain ⟨⟩ := i
  simp [gram_eq_one, turnDir, Fin.sum_univ_three, Matrix.one_apply]
  linear_combination Real.sin_sq_add_cos_sq (x 2)

/-- The rough field has length one. -/
theorem unit_roughDir (i : (smoothAtlas 3).Index) (x : Coord 3) :
    ∑ μ, ∑ ν, flatMetric.gram i x μ ν * roughDir i x μ * roughDir i x ν = 1 := by
  obtain ⟨⟩ := i
  by_cases h : 0 ≤ x 0 <;> simp [gram_eq_one, roughDir, h, Matrix.one_apply]

/-- The turning field is smooth. -/
theorem contDiffOn_turnDir (i : (smoothAtlas 3).Index) :
    ContDiffOn ℝ ∞ (turnDir i) ((smoothAtlas 3).domain i) := by
  refine (contDiff_euclidean.2 fun k => ?_).contDiffOn
  fin_cases k
  · exact Real.contDiff_cos.comp (contDiff_piLp_apply (p := 2))
  · exact Real.contDiff_sin.comp (contDiff_piLp_apply (p := 2))
  · exact contDiff_const

/-- In the one chart of space every family of directions is carried into itself. -/
theorem fderiv_lift_smoothAtlas (v : (smoothAtlas 3).Index → Coord 3 → Coord 3)
    (i j : (smoothAtlas 3).Index) (U : Set (Coord 3)) (ψ : Coord 3 → Coord 3)
    (hl : (smoothAtlas 3).IsLift i j U ψ) (r : Coord 3) (hr : r ∈ U) :
    fderiv ℝ ψ r (v i r) = v j (ψ r) := by
  obtain ⟨h, h'⟩ := smoothAtlas_lift hl hr
  rw [h.fderiv_eq, fderiv_id, h']
  rfl

/-! ### Two charts -/

/-- The flat metric in two charts. -/
def twoChartMetric : BifoldMetric doubleAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    have e' : jacobian ψ r = jacobian id r := by
      ext a b
      simp [jacobian, e.fderiv_eq]
    simp [e', jacobian_id]

/-- The direction that is `∂/∂x₀` in one chart and `∂/∂x₁` in the other. -/
def splitDir : doubleAtlas.Index → Coord 3 → Coord 3 :=
  fun (i : Bool) _ => if i then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1

/-- The split field has length one. -/
theorem unit_splitDir (i : doubleAtlas.Index) (x : Coord 3) :
    ∑ μ, ∑ ν, twoChartMetric.gram i x μ ν * splitDir i x μ * splitDir i x ν = 1 := by
  show ∑ μ, ∑ ν, (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * _ * _ = 1
  change Bool at i
  cases i <;> simp [splitDir, Matrix.one_apply]

/-! ### Orientation and marking -/

/-- The standard frame of space. -/
def spaceFrame : Basis (Fin (finrank ℝ (Coord 3))) ℝ (Coord 3) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin).symm

/-- The standard orientation of space. -/
def spaceOrientation : Manifold.Orientation 𝓘(ℝ, Coord 3) (Coord 3) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, Coord 3) spaceFrame.orientation

/-- The frame of the chart is the standard frame of space. -/
theorem chartFrame_eq (x : Coord 3) :
    (fun k => mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ((smoothAtlas 3).chart ()) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = ⇑spaceFrame := by
  funext k
  show mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) id x _ = _
  rw [mfderiv_id]
  simp [spaceFrame]
  rfl

/-- The identity chart is positive for the standard orientation. -/
theorem frameSign_chart (x : Coord 3) :
    Manifold.frameSign (spaceOrientation.toFun ((smoothAtlas 3).chart () x))
      (fun k => mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ((smoothAtlas 3).chart ()) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1 := by
  rw [chartFrame_eq]
  exact Manifold.frameSign_basis_of_eq rfl

/-- It is negative for the reversed one. -/
theorem frameSign_chart_neg (x : Coord 3) :
    Manifold.frameSign ((-spaceOrientation).toFun ((smoothAtlas 3).chart () x))
      (fun k => mfderiv 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ((smoothAtlas 3).chart ()) x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = -1 := by
  rw [chartFrame_eq]
  show Manifold.frameSign (-spaceFrame.orientation) ⇑spaceFrame = -1
  rw [Manifold.frameSign_neg_basis, Manifold.frameSign_basis_of_eq rfl]

/-- The atlas of space is oriented. -/
theorem isOriented_space : (smoothAtlas 3).IsOriented := fun i j V ψ hl r hr => by
  rw [show jacobian ψ r = jacobian id r by
    ext a b; simp [jacobian, (smoothAtlas_lift hl hr).1.fderiv_eq], jacobian_id]
  simp

/-- Space marked everywhere carries no marked connection. -/
theorem isEmpty_marked :
    IsEmpty (MarkedConnection (smoothAtlas 3) (univ : Set (Coord 3)) univ) := by
  refine ⟨fun c => ?_⟩
  refine (c.isMarking.2 0 ⟨⟨mem_univ _, mem_univ _⟩, notMem_empty _⟩).2 univ isOpen_univ (mem_univ _)
    (by simp)
    { pieces := {((), univ)}
      isOpen_piece := by
        rintro p rfl
        exact ⟨isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, mem_univ _⟩⟩
      exists_piece := fun m _ => ⟨_, rfl, m, mem_univ _, rfl⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := by
        rintro p rfl q rfl x - y - (rfl : x = y)
        rw [c.bundle.transition_self () x ⟨mem_univ _, isFree_empty x⟩]
        exact liftsRotation_one
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const } ?_
  exact ⟨fun _ _ _ _ => 1, fun _ _ _ _ _ _ _ _ _ hT => absurd (mem_univ _) hT.2,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT => absurd (mem_univ _) hT.2,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩

/-! ### The extended Hessian at the origin -/

/-- Constants have no partial derivatives. -/
theorem pderiv_constant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 3) (c : F)
    (x : Coord 3) : pderiv μ (fun _ => c) x = 0 := by
  simp [pderiv]

/-- The zero 1-form at a point. -/
theorem zero_form_apply (x : Coord 3) (μ : Fin 3) :
    (0 : FrameOneForm (smoothAtlas 3)) () x μ = 0 := rfl

/-- The zero section at a point. -/
theorem zero_section_apply (x : Coord 3) : (0 : FrameZeroForm (smoothAtlas 3)) () x = 0 := rfl

/-- Differences of 1-forms are pointwise. -/
theorem form_sub_apply (a b : FrameOneForm (smoothAtlas 3)) (x : Coord 3) (μ : Fin 3) :
    (a - b) () x μ = a () x μ - b () x μ := rfl

/-- Sums of 1-forms are pointwise. -/
theorem form_sum_apply (a b : FrameOneForm (smoothAtlas 3)) (x : Coord 3) (μ : Fin 3) :
    (a + b) () x μ = a () x μ + b () x μ := rfl

/-- Negatives of 1-forms are pointwise. -/
theorem form_neg_apply (a : FrameOneForm (smoothAtlas 3)) (x : Coord 3) (μ : Fin 3) :
    (-a) () x μ = -a () x μ := rfl

/-- Negatives of sections are pointwise. -/
theorem section_neg_apply (a : FrameZeroForm (smoothAtlas 3)) (x : Coord 3) :
    (-a) () x = -a () x := rfl

/-- The zero section as a function. -/
theorem zero_section_eq : (0 : FrameZeroForm (smoothAtlas 3)) () = fun _ => (0 : End3) := rfl

/-- No perturbation has no derivative of the gradient. -/
theorem gradientDeriv_nil (B b : FrameOneForm (smoothAtlas 3)) :
    noPerturbation.gradientDeriv flatMetric trivialLift B b = 0 := by
  funext i x μ
  simp [Perturbation.gradientDeriv, gradient_nil_eq]

/-- The section `J` and the 1-form zero. -/
def unitPair : FramePair (smoothAtlas 3) := (fun _ _ => generator, 0)

/-- The section `J'` and the 1-form zero. -/
def sidePair : FramePair (smoothAtlas 3) := (fun _ _ => sideGenerator, 0)

/-- At the product connection the constant section is in the kernel. -/
theorem hessian_unitPair :
    extendedHessian flatMetric noPerturbation trivialLift flatForm unitPair = 0 := by
  have hk : ∀ μ : Fin 3, raised flatMetric unitPair.2 () μ = fun _ => (0 : End3) := fun μ => by
    funext x
    simp [raised, unitPair, zero_form_apply, smul_zero_end]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;> obtain ⟨⟩ := i
  · simp [extendedHessian, section_neg_apply, covAdjoint, hk, pderiv_constant, flatForm,
      gram_eq_one]
    rfl
  · simp [extendedHessian, gradientDeriv_nil, form_sub_apply, starTwo, covCurl, covDeriv,
      unitPair, zero_form_apply, pderiv_constant, flatForm]

/-- The form of the turning direction goes at the origin to `-J dx₀`. -/
theorem hessian_turnForm (μ : Fin 3) :
    (extendedHessian flatMetric noPerturbation trivialLift flatForm
        (0, fun i x ν => turnDir i x ν • generator)).2 () 0 μ =
      if μ = 0 then -generator else 0 := by
  have hd : ∀ (μ k : Fin 3), pderiv μ (fun y : Coord 3 => turnDir () y k • generator) 0 =
      (if μ = 2 ∧ k = 1 then (1 : ℝ) else 0) • generator := by
    intro μ k
    have hp : HasFDerivAt (fun y : Coord 3 => y 2) (EuclideanSpace.proj (𝕜 := ℝ) 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    fin_cases k
    · have h := ((Real.hasDerivAt_cos ((0 : Coord 3) 2)).comp_hasFDerivAt 0 hp).smul_const generator
      rw [pderiv]
      simp only [Fin.zero_eta, turnDir, pt_zero]
      erw [h.fderiv]
      simp [zero_smul_end]
    · have h := ((Real.hasDerivAt_sin ((0 : Coord 3) 2)).comp_hasFDerivAt 0 hp).smul_const generator
      rw [pderiv]
      simp only [Fin.mk_one, turnDir, pt_one]
      erw [h.fderiv]
      fin_cases μ <;> simp [zero_smul_end]
    · simp [turnDir, pt, pderiv_constant, zero_smul_end]
  fin_cases μ <;>
    simp [extendedHessian, gradientDeriv_nil, form_sub_apply, starTwo, covCurl, covDeriv, hd,
      flatForm, gram_eq_one, Fin.sum_univ_three, pderiv_constant, zero_section_apply,
      zero_section_eq, zero_smul_end]

/-- At `J dx₀` the section `J'` goes to `-[J, J'] dx₀` in the direction `0`. -/
theorem hessian_sidePair :
    (extendedHessian flatMetric noPerturbation trivialLift axisForm sidePair).2 () 0 0 =
      -(generator * sideGenerator - sideGenerator * generator) := by
  simp [extendedHessian, gradientDeriv_nil, form_sub_apply, starTwo, covCurl, covDeriv, sidePair,
    axisForm, gram_eq_one, pderiv_constant, zero_form_apply]

/-- At `J dx₀` the 1-form `J' dx₀` has for section part `[J, J']`. -/
theorem hessian_sideForm :
    (extendedHessian flatMetric noPerturbation trivialLift axisForm
        (0, fun _ _ μ => if μ = 0 then sideGenerator else 0)).1 () 0 =
      generator * sideGenerator - sideGenerator * generator := by
  have hr : ∀ μ, raised flatMetric (fun _ _ ν => if ν = 0 then sideGenerator else 0) () μ =
      fun _ => if μ = 0 then sideGenerator else 0 := fun μ => by
    funext y
    fin_cases μ <;> simp [raised, gram_eq_one, Matrix.one_apply, zero_smul_end, smul_zero_end]
  simp [extendedHessian, section_neg_apply, covAdjoint, hr, axisForm, gram_eq_one,
    pderiv_constant]

/-- At `c J dx₀` the two values are those at `J dx₀` times `c`. -/
theorem hessian_scaled (c : ℝ) :
    (extendedHessian flatMetric noPerturbation trivialLift
          (fun _ _ μ => if μ = 0 then c • generator else 0) sidePair).2 () 0 0 =
        -(c • (generator * sideGenerator - sideGenerator * generator)) ∧
      (extendedHessian flatMetric noPerturbation trivialLift
          (fun _ _ μ => if μ = 0 then c • generator else 0)
          (0, fun _ _ μ => if μ = 0 then sideGenerator else 0)).1 () 0 =
        c • (generator * sideGenerator - sideGenerator * generator) := by
  have hr : ∀ μ, raised flatMetric (fun _ _ ν => if ν = 0 then sideGenerator else 0) () μ =
      fun _ => if μ = 0 then sideGenerator else 0 := fun μ => by
    funext y
    fin_cases μ <;> simp [raised, gram_eq_one, Matrix.one_apply, zero_smul_end, smul_zero_end]
  constructor
  · simp [extendedHessian, gradientDeriv_nil, form_sub_apply, starTwo, covCurl, covDeriv,
      sidePair, gram_eq_one, pderiv_constant, zero_form_apply]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [mul_apply_eq_comp]
    module
  · simp [extendedHessian, section_neg_apply, covAdjoint, hr, gram_eq_one, pderiv_constant]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [mul_apply_eq_comp]
    module

end FarTopology.Excision.SpaceModel

end
