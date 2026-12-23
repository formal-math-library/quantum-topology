/-
A family of connections on the product bundle over the plane, and their curvature tensors.
-/
import Canon.Lemmas.Manifold.VectorBundle.ProductConnection
import Canon.Manifold.DifferentialForm
import Canon.Lemmas.Analysis.AlternatingWedge

/-!
# Connections on the product bundle over the plane

For complex endomorphisms `a`, `b`, `c` of a complex normed space `F`, the connection
`d + a dx + (b + x c) dy` on the product bundle `ℝ² × F` (`Bundle.Trivial.planeConnection`) has
the curvature `(c + [a, b + x c]) dx ∧ dy` (`Bundle.Trivial.planeCurvature`,
`Bundle.Trivial.planeConnection_curvature`).  The family contains the line bundle
with constant curvature `i dx ∧ dy` (`a = b = 0`, `c = i`) and the constant connections
`d + a dx + b dy`, with curvature `[a, b] dx ∧ dy`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Bundle.Trivial

section TwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The alternating two-form `(α ∧ β) ⊗ T` on a normed space, for two linear forms `α`, `β` and a
vector `T`: on `u, w` it is `(α u * β w - α w * β u) • T`. -/
def wedgeSMul (α β : E →L[ℝ] ℝ) (T : G) : E [⋀^Fin 2]→L[ℝ] G :=
  Manifold.wedgeOneAt (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) α)
    (ContinuousAlternatingMap.ofSubsingleton ℝ E G (0 : Fin 1) (β.smulRight T))

/-- On the vectors `u, w` the two-form `wedgeSMul α β T` takes the value `(α u * β w - α w * β u) •
T`. -/
theorem wedgeSMul_apply (α β : E →L[ℝ] ℝ) (T : G) (u w : E) :
    wedgeSMul α β T ![u, w] = (α u * β w - α w * β u) • T := by
  unfold wedgeSMul Manifold.wedgeOneAt
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one]
  simp [sub_smul, mul_smul, smul_comm (β w) (α u) T, smul_comm (β u) (α w) T]

end TwoForm

section Plane

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The one-form `a dx + (b + x c) dy` on the plane with values in the endomorphisms of `F`. -/
def planeForm (a b c : F →L[ℂ] F) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] F →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a.restrictScalars ℝ)
    + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((b + p.1 • c).restrictScalars ℝ)

/-- At the point `p` of the plane, the one-form `planeForm a b c` takes a vector `v` to the
endomorphism `z ↦ v.1 • a z + v.2 • (b z + p.1 • c z)`. -/
theorem planeForm_apply (a b c : F →L[ℂ] F) (p v : ℝ × ℝ) (z : F) :
    planeForm a b c p v z = v.1 • a z + v.2 • (b z + p.1 • c z) := by
  simp [planeForm]

/-- The values of the one-form `planeForm a b c` commute with the complex scalars. -/
theorem planeForm_smul (a b c : F →L[ℂ] F) (p v : ℝ × ℝ) (k : ℂ) (z : F) :
    planeForm a b c p v (k • z) = k • planeForm a b c p v z := by
  simp only [planeForm_apply, map_smul, smul_add]
  rw [smul_comm v.1 k, smul_comm v.2 k, smul_comm p.1 k, smul_comm v.2 k]

/-- The one-form `planeForm a b c` is smooth. -/
theorem contDiff_planeForm (a b c : F →L[ℂ] F) : ContDiff ℝ ∞ (planeForm a b c) := by
  have h := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ →L[ℝ] F →L[ℝ] F)
    (n := ∞) ((ContinuousLinearMap.toSpanSingleton ℝ
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c.restrictScalars ℝ))).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have h' : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a.restrictScalars ℝ)
        + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b.restrictScalars ℝ))
      + ((ContinuousLinearMap.toSpanSingleton ℝ
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c.restrictScalars ℝ))).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := contDiff_const.add h
  have he : planeForm a b c = fun p : ℝ × ℝ =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a.restrictScalars ℝ)
        + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (b.restrictScalars ℝ))
      + ((ContinuousLinearMap.toSpanSingleton ℝ
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c.restrictScalars ℝ))).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    funext p
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun z => ?_
    simp [planeForm]
    module
  rw [he]
  exact h'

/-- The connection `d + a dx + (b + x c) dy` on the product bundle over the plane with fibre a
complex normed space `F`, for complex endomorphisms `a`, `b`, `c` of `F`. -/
def planeConnection (a b c : F →L[ℂ] F) :
    ComplexVectorBundle.Connection 𝓘(ℝ, ℝ × ℝ) F (Trivial (ℝ × ℝ) F) :=
  productConnection (planeForm a b c) (planeForm_smul a b c) (contDiff_planeForm a b c)

/-- The covariant derivative of the connection `planeConnection a b c` takes a section `σ` to `D_v σ
+ v.1 • a (σ p) + v.2 • (b (σ p) + p.1 • c (σ p))` at the point `p` in the direction `v`. -/
theorem planeConnection_apply (a b c : F →L[ℂ] F) (σ : (p : ℝ × ℝ) → Trivial (ℝ × ℝ) F p)
    (p v : ℝ × ℝ) :
    (planeConnection a b c).toCovariantDerivative σ p v =
      fderiv ℝ (σ : ℝ × ℝ → F) p v + (v.1 • a (σ p) + v.2 • (b (σ p) + p.1 • c (σ p))) := by
  show connectionOfForm (planeForm a b c) σ p v = _
  rw [connectionOfForm_apply, planeForm_apply]

/-- The derivative of the one-form `a dx + (b + x c) dy`, evaluated. -/
theorem fderiv_planeForm_apply (a b c : F →L[ℂ] F) (p v w : ℝ × ℝ) (z : F) :
    fderiv ℝ (fun y => planeForm a b c y w z) p v = (v.1 * w.2) • c z := by
  have h : HasFDerivAt (fun y : ℝ × ℝ => planeForm a b c y w z)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w.2 • c z)) p := by
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => w.1 • a z + w.2 • b z
        + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w.2 • c z) y)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w.2 • c z)) p := by
      have h0 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w.2 • c z)).hasFDerivAt (x := p)
      exact h0.const_add _
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [planeForm_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst']
    module
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', mul_smul]

/-- The two-form `(c + [a, b + x c]) dx ∧ dy` on the plane with values in the complex
endomorphisms of `F`. -/
def planeCurvature (a b c : F →L[ℂ] F) (p : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] (F →L[ℂ] F) :=
  wedgeSMul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (c + (a.comp (b + p.1 • c) - (b + p.1 • c).comp a))

/-- On the vectors `v, w` at the point `p`, the two-form `planeCurvature a b c` takes the value
`(v.1 * w.2 - v.2 * w.1) • (c + [a, b + p.1 • c])`, a commutator of endomorphisms of `F`. -/
theorem planeCurvature_apply (a b c : F →L[ℂ] F) (p v w : ℝ × ℝ) (z : F) :
    planeCurvature a b c p ![v, w] z =
      (v.1 * w.2 - v.2 * w.1) • (c z + (a (b z + p.1 • c z) - (b (a z) + p.1 • c (a z)))) := by
  rw [planeCurvature, wedgeSMul_apply]
  simp [mul_comm]

/-- The value of `dA + A ∧ A` for the one-form `A = a dx + (b + x c) dy`. -/
theorem planeForm_curvature (a b c : F →L[ℂ] F) (p v w : ℝ × ℝ) (z : F) :
    fderiv ℝ (fun y => planeForm a b c y w z) p v - fderiv ℝ (fun y => planeForm a b c y v z) p w
        + planeForm a b c p v (planeForm a b c p w z)
        - planeForm a b c p w (planeForm a b c p v z) =
      planeCurvature a b c p ![v, w] z := by
  rw [fderiv_planeForm_apply, fderiv_planeForm_apply, planeCurvature_apply]
  simp only [planeForm_apply, map_add, map_smul]
  have h1 : ∀ (t : ℝ) (T : F →L[ℂ] F) (y : F), T (t • y) = t • T y := fun t T y =>
    (T.restrictScalars ℝ).map_smul t y
  simp only [h1, smul_add, smul_smul]
  module

/-- **The curvature of `d + a dx + (b + x c) dy`.**  For vector fields `X`, `Y` differentiable
at `p` and a section `s` twice continuously differentiable at `p`,
`∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s` is the value of `(c + [a, b + x c]) dx ∧ dy` on `X`, `Y`
and `s` at `p`. -/
theorem planeConnection_curvature (a b c : F →L[ℂ] F)
    {X Y : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p} {σ : (p : ℝ × ℝ) → Trivial (ℝ × ℝ) F p}
    {p : ℝ × ℝ} (hX : DifferentiableAt ℝ (X : ℝ × ℝ → ℝ × ℝ) p)
    (hY : DifferentiableAt ℝ (Y : ℝ × ℝ → ℝ × ℝ) p)
    (hσ : ContDiffAt ℝ 2 (σ : ℝ × ℝ → F) p) :
    (planeConnection a b c).toCovariantDerivative
          (fun y => (planeConnection a b c).toCovariantDerivative σ y (Y y)) p (X p)
        - (planeConnection a b c).toCovariantDerivative
          (fun y => (planeConnection a b c).toCovariantDerivative σ y (X y)) p (Y p)
        - (planeConnection a b c).toCovariantDerivative σ p
          (VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) X Y p) =
      planeCurvature a b c p ![X p, Y p] (σ p) := by
  refine Eq.trans ?_ (planeForm_curvature a b c p (X p) (Y p) (σ p))
  exact connectionOfForm_curvature
    (((contDiff_planeForm a b c).differentiable (by simp)).differentiableAt) hX hY hσ

end Plane

end Bundle.Trivial
