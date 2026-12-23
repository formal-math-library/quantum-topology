/-
Explicit frames of vector fields on the space of triples of real numbers.
-/
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.StdBasis

/-!
# Frames of multiples of the coordinate fields on `Fin 3 → ℝ`

The file starts with two general facts on the coefficient functionals `IsLocalFrameOn.coeff` of a
local frame: they return the coefficients of any combination of the frame.

On the vector space `Fin 3 → ℝ`, with coordinates `x 0, x 1, x 2`, the fields
`s i • ∂/∂(x i)` for nowhere vanishing smooth functions `s i` form a frame,
`Manifold.diagFrame s`.  Two cases serve as examples for the calculus in a frame: the constant
frame `Manifold.stdFrame` of the coordinate fields, orthonormal for the flat metric, and the frame
`Manifold.expFrame` with the fields `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)`, orthonormal for the
product of the hyperbolic plane with a line, whose only nonzero bracket is `[e 0, e 1] = e 1`.
The frame `Manifold.expFrame'` is the same with the first two coordinates exchanged.
-/

open scoped Manifold ContDiff
open Set Bundle

namespace IsLocalFrameOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V]
  {ι : Type*} {s : ι → (x : M) → V x} {u : Set M} {x : M}

/-- The coefficient functionals of a frame form the dual basis: the `i`-th coefficient of `s k x`
is `1` for `i = k` and `0` otherwise. -/
theorem coeff_self [DecidableEq ι] (hs : IsLocalFrameOn I F n s u) (hx : x ∈ u) (i k : ι) :
    hs.coeff i x (s k x) = if k = i then 1 else 0 := by
  rw [coeff, dif_pos hx, ← hs.toBasisAt_coe hx k, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

/-- The `i`-th coefficient of a combination of the frame at a point of `u`. -/
theorem coeff_sum_smul [Fintype ι] (hs : IsLocalFrameOn I F n s u) (hx : x ∈ u) (a : ι → 𝕜)
    (i : ι) : hs.coeff i x (∑ k, a k • s k x) = a i := by
  classical
  simp [map_sum, hs.coeff_self hx]

end IsLocalFrameOn

noncomputable section

namespace Manifold

/-- The family of vector fields `s i • ∂/∂(x i)` on `Fin 3 → ℝ`. -/
def diagFrame (s : Fin 3 → (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  (s i x • Pi.single i 1 : Fin 3 → ℝ)

/-- The constant frame of the coordinate vector fields on `Fin 3 → ℝ`. -/
def stdFrame : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  diagFrame fun _ _ => 1

/-- The frame `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` on `Fin 3 → ℝ`. -/
def expFrame : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  diagFrame fun i x => if i = 1 then Real.exp (x 0) else 1

/-- The value of a field of `Manifold.diagFrame` as a vector of `Fin 3 → ℝ`. -/
theorem diagFrame_apply (s : Fin 3 → (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    diagFrame s i x = (s i x • Pi.single i 1 : Fin 3 → ℝ) := rfl

/-- Nowhere vanishing smooth multiples of the coordinate fields form a smooth frame. -/
theorem isLocalFrameOn_diagFrame (s : Fin 3 → (Fin 3 → ℝ) → ℝ) (hs : ∀ i x, s i x ≠ 0)
    (hs' : ∀ i, ContDiff ℝ ∞ (s i)) :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ (diagFrame s) univ where
  linearIndependent {x} _ := by
    have h := ((Pi.basisFun ℝ (Fin 3)).unitsSMul
      fun i => Units.mk0 (s i x) (hs i x)).linearIndependent
    have h2 : (fun i => diagFrame s i x) =
        ⇑((Pi.basisFun ℝ (Fin 3)).unitsSMul fun i => Units.mk0 (s i x) (hs i x)) := by
      funext i
      rw [Module.Basis.unitsSMul_apply, diagFrame_apply, Units.smul_def, Pi.basisFun_apply]
      rfl
    rw [h2]
    exact h
  generating {x} _ := by
    have h := ((Pi.basisFun ℝ (Fin 3)).unitsSMul fun i => Units.mk0 (s i x) (hs i x)).span_eq
    have h2 : (fun i => diagFrame s i x) =
        ⇑((Pi.basisFun ℝ (Fin 3)).unitsSMul fun i => Units.mk0 (s i x) (hs i x)) := by
      funext i
      rw [Module.Basis.unitsSMul_apply, diagFrame_apply, Units.smul_def, Pi.basisFun_apply]
      rfl
    rw [h2]
    exact h.ge
  contMDiffOn i := by
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact ((hs' i).smul contDiff_const).contDiffOn

/-- The coordinate fields form a smooth frame. -/
theorem isLocalFrameOn_stdFrame :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ stdFrame univ :=
  isLocalFrameOn_diagFrame _ (fun _ _ => one_ne_zero) fun _ => contDiff_const

/-- The coefficients of a vector in the coordinate frame are its coordinates. -/
theorem coeff_stdFrame (j : Fin 3) (x v : Fin 3 → ℝ) :
    isLocalFrameOn_stdFrame.coeff j x v = v j := by
  have h : v = ∑ k, v k • stdFrame k x := by
    change v = ∑ k, v k • ((1 : ℝ) • Pi.single k 1 : Fin 3 → ℝ)
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 := IsLocalFrameOn.coeff_sum_smul isLocalFrameOn_stdFrame (mem_univ x) v j
  rwa [← h] at h2

/-- The coefficient functions of `Manifold.expFrame` are smooth. -/
theorem contDiff_expFrame_coeff (i : Fin 3) :
    ContDiff ℝ ∞ fun x : Fin 3 → ℝ => if i = 1 then Real.exp (x 0) else 1 := by
  split_ifs
  · exact Real.contDiff_exp.comp (contDiff_apply ℝ ℝ 0)
  · exact contDiff_const

/-- The fields `∂/∂(x 0), exp (x 0) ∂/∂(x 1), ∂/∂(x 2)` form a smooth frame. -/
theorem isLocalFrameOn_expFrame :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ expFrame univ := by
  refine isLocalFrameOn_diagFrame _ ?_ contDiff_expFrame_coeff
  intro i x
  split_ifs
  · exact (Real.exp_pos _).ne'
  · exact one_ne_zero

/-- The bracket of two multiples of coordinate fields. -/
theorem mlieBracket_diagFrame (s : Fin 3 → (Fin 3 → ℝ) → ℝ) (hs' : ∀ i, ContDiff ℝ ∞ (s i))
    (i j : Fin 3) (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (diagFrame s i) (diagFrame s j) x =
      ((s i x * fderiv ℝ (s j) x (Pi.single i 1)) • Pi.single j 1 -
        (s j x * fderiv ℝ (s i) x (Pi.single j 1)) • Pi.single i 1 : Fin 3 → ℝ) := by
  have hd : ∀ k, DifferentiableAt ℝ (s k) x := fun k =>
    ((hs' k).differentiable (by simp)).differentiableAt
  have h1 : ∀ k, fderiv ℝ (fun y => (s k y • Pi.single k 1 : Fin 3 → ℝ)) x =
      (fderiv ℝ (s k) x).smulRight (Pi.single k 1 : Fin 3 → ℝ) := fun k =>
    ((hd k).hasFDerivAt.smul_const (Pi.single k 1 : Fin 3 → ℝ)).fderiv
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun y => (s i y • Pi.single i 1 : Fin 3 → ℝ))
    (fun y => (s j y • Pi.single j 1 : Fin 3 → ℝ)) univ x = _
  rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
  beta_reduce
  rw [h1, h1]
  simp [mul_smul]

/-- The coordinate fields commute. -/
theorem mlieBracket_stdFrame (i j : Fin 3) (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (stdFrame i) (stdFrame j) x = 0 := by
  rw [stdFrame, mlieBracket_diagFrame _ (fun _ => contDiff_const)]
  simp
  rfl

/-- The bracket of the first two fields of `Manifold.expFrame` is the second field. -/
theorem mlieBracket_expFrame_zero_one (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expFrame 0) (expFrame 1) x = expFrame 1 x := by
  rw [expFrame, mlieBracket_diagFrame _ contDiff_expFrame_coeff, diagFrame_apply]
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (y 0))
      (Real.exp (x 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_apply 0 x).exp
  simp [h.fderiv]
  rfl

/-- The first and the third field of `Manifold.expFrame` commute. -/
theorem mlieBracket_expFrame_zero_two (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expFrame 0) (expFrame 2) x = 0 := by
  rw [expFrame, mlieBracket_diagFrame _ contDiff_expFrame_coeff]
  simp
  rfl

/-- The second and the third field of `Manifold.expFrame` commute. -/
theorem mlieBracket_expFrame_one_two (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expFrame 1) (expFrame 2) x = 0 := by
  rw [expFrame, mlieBracket_diagFrame _ contDiff_expFrame_coeff]
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (y 0))
      (Real.exp (x 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_apply 0 x).exp
  simp [h.fderiv]
  rfl

/-- The frame `exp (x 1) ∂/∂(x 0), ∂/∂(x 1), ∂/∂(x 2)` on `Fin 3 → ℝ`, whose only nonzero
bracket is `[e 1, e 0] = e 0`. -/
def expFrame' : Fin 3 → (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  diagFrame fun i x => if i = 0 then Real.exp (x 1) else 1

/-- The coefficient functions of `Manifold.expFrame'` are smooth. -/
theorem contDiff_expFrame'_coeff (i : Fin 3) :
    ContDiff ℝ ∞ fun x : Fin 3 → ℝ => if i = 0 then Real.exp (x 1) else 1 := by
  split_ifs
  · exact Real.contDiff_exp.comp (contDiff_apply ℝ ℝ 1)
  · exact contDiff_const

/-- The fields `exp (x 1) ∂/∂(x 0), ∂/∂(x 1), ∂/∂(x 2)` form a smooth frame. -/
theorem isLocalFrameOn_expFrame' :
    IsLocalFrameOn 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) ∞ expFrame' univ := by
  refine isLocalFrameOn_diagFrame _ ?_ contDiff_expFrame'_coeff
  intro i x
  split_ifs
  · exact (Real.exp_pos _).ne'
  · exact one_ne_zero

/-- The bracket of the second field of `Manifold.expFrame'` with the first is the first. -/
theorem mlieBracket_expFrame'_one_zero (x : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (expFrame' 1) (expFrame' 0) x = expFrame' 0 x := by
  rw [expFrame', mlieBracket_diagFrame _ contDiff_expFrame'_coeff, diagFrame_apply]
  have h : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (y 1))
      (Real.exp (x 1) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_apply 1 x).exp
  simp [h.fderiv]
  rfl

end Manifold
