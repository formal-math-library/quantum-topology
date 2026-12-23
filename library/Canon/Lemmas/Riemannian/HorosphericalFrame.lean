import Canon.Lemmas.Riemannian.ChristoffelConnection
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coordinate frames of three-space and the horospherical frame of hyperbolic space

Frames of Euclidean three-space `ℝ³` along the coordinate directions, and the orthonormal frame
`∂_t, e^{-t} ∂_{x₁}, e^{-t} ∂_{x₂}` of hyperbolic three-space `dt² + e^{2t} (dx₁² + dx₂²)` with
its Levi-Civita connection.

* `Riemannian.scaledFrame c`: the vector fields `c₀ ∂₀, c₁ ∂₁, c₂ ∂₂`; they are smooth when the
  `cᵢ` are (`contMDiff_scaledFrame`) and positively oriented when the `cᵢ` are positive
  (`scaledFrame_positive`), while `∂₀, ∂₂, ∂₁` is not positive (`swap_not_positive`).
* `Riemannian.horoGamma`, `Riemannian.horoConn`: the Christoffel symbols of the hyperbolic metric
  in horospherical coordinates and the connection they give; it has no torsion
  (`horoConn_torsion`) and is compatible with the metric (`horoConn_metric`).
* `Riemannian.horoFrame`: the horospherical frame; it is smooth, orthonormal and positive, and
  `horoConn_horoFrame` lists its nine covariant derivatives.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

/-! ### Frames along the coordinate directions -/

/-- The vector fields `c₀ ∂₀, c₁ ∂₁, c₂ ∂₂` on `ℝ³`. -/
def scaledFrame (c : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) :
    Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
  fun x ↦ c i x • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The vector fields `cᵢ ∂ᵢ` are smooth when the functions `cᵢ` are smooth. -/
theorem contMDiff_scaledFrame {c : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (i : Fin 3) :
    CMDiff ∞ (T% (scaledFrame c i)) :=
  contMDiff_section_of_contDiff ((hc i).smul contDiff_const)

/-- A basis of a tangent space of `ℝ³` is positive for the standard orientation exactly when its
determinant in the standard basis is positive. -/
theorem reindex_orientation_eq_euclidean_iff (x : EuclideanSpace ℝ (Fin 3))
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) :
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        (Manifold.Orientation.euclidean 3).toFun x ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun i ↦ (b i : EuclideanSpace ℝ (Fin 3))) := by
  have key : ∀ b' : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
          (Manifold.Orientation.euclidean 3).toFun x ↔
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i ↦ b' i) := by
    intro b'
    rw [Manifold.orientation_eq_euclidean_iff, Module.Basis.det_apply]
    have h : (Matrix.of fun a c : Fin 3 =>
        (b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm c) a) =
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix (fun i ↦ b' i) := by
      ext a c
      simp [Module.Basis.toMatrix_apply]
    rw [h]
  exact key b

/-- Positive multiples of the coordinate vectors form a positively oriented basis. -/
theorem scaledFrame_positive {c : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hc : ∀ i x, 0 < c i x) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x), (∀ i, b i = scaledFrame c i x) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        (Manifold.Orientation.euclidean 3).toFun x := by
  let w : Fin 3 → ℝˣ := fun i ↦ Units.mk0 (c i x) (hc i x).ne'
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.unitsSMul w
  have hb : ∀ i, b i = c i x • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ by
      simp [b, w, Module.Basis.unitsSMul_apply, Units.smul_def]
  refine ⟨b, hb, (reindex_orientation_eq_euclidean_iff x b).2 ?_⟩
  have h := Module.Basis.det_unitsSMul_self (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis w
  change 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det b
  rw [h]
  exact Finset.prod_pos fun i _ ↦ hc i x

/-- The coordinate vectors in the order `∂₀, ∂₂, ∂₁` are not positively oriented. -/
theorem swap_not_positive (x : EuclideanSpace ℝ (Fin 3))
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (h0 : b 0 = (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    (h1 : b 1 = (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    (h2 : b 2 = (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) :
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation ≠
      (Manifold.Orientation.euclidean 3).toFun x := by
  intro h
  have hd := (reindex_orientation_eq_euclidean_iff x b).1 h
  have key : ∀ b' : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      b' 0 = EuclideanSpace.single 0 (1 : ℝ) → b' 1 = EuclideanSpace.single 2 (1 : ℝ) →
      b' 2 = EuclideanSpace.single 1 (1 : ℝ) →
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun i ↦ b' i) = -1 := by
    intro b' h0 h1 h2
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, h0, h1, h2]
  exact absurd (hd.trans_eq (key b h0 h1 h2)) (by norm_num)

/-- The standard frame is orthonormal for the flat metric. -/
theorem scaledFrame_one_orthonormal (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x (scaledFrame (fun _ _ ↦ 1) i x)
        (scaledFrame (fun _ _ ↦ 1) j x) =
      if i = j then 1 else 0 := by
  rw [flatMetric_inner_apply]
  have key : inner ℝ ((1 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
      ((1 : ℝ) • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
      if i = j then (1 : ℝ) else 0 := by
    rw [one_smul, one_smul, EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply]
  exact key

/-! ### Hyperbolic space in horospherical coordinates -/

/-- The Christoffel symbols of `dt² + e^{2t} (dx₁² + dx₂²)`:
`Γ(u, v) = (-e^{2t} (u₁ v₁ + u₂ v₂), u₀ v₁ + u₁ v₀, u₀ v₂ + u₂ v₀)`. -/
def horoGamma (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).flip
      (EuclideanSpace.single 0 1)).comp (-(Real.exp (y 0) ^ 2 • (coordForm 1 1 + coordForm 2 2)))
    + ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).flip (EuclideanSpace.single 1 1)).comp
        (coordForm 0 1 + coordForm 1 0)
    + ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).flip (EuclideanSpace.single 2 1)).comp
        (coordForm 0 2 + coordForm 2 0)

/-- The Christoffel symbols of horospherical coordinates on two vectors, in coordinates. -/
theorem horoGamma_apply (y u v : EuclideanSpace ℝ (Fin 3)) :
    horoGamma y u v = !₂[-(Real.exp (y 0) ^ 2 * (u 1 * v 1 + u 2 * v 2)),
      u 0 * v 1 + u 1 * v 0, u 0 * v 2 + u 2 * v 0] := by
  have h : horoGamma y u v =
      (-(Real.exp (y 0) ^ 2 * (u 1 * v 1 + u 2 * v 2))) •
          (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
        + (u 0 * v 1 + u 1 * v 0) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))
        + (u 0 * v 2 + u 2 * v 0) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
    simp only [horoGamma, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, coordForm_apply, smul_eq_mul]
  rw [h]
  ext i
  fin_cases i <;> simp

/-- The Christoffel symbols of horospherical coordinates are symmetric. -/
theorem horoGamma_symm (y u v : EuclideanSpace ℝ (Fin 3)) :
    horoGamma y u v = horoGamma y v u := by
  rw [horoGamma_apply, horoGamma_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The Christoffel symbols of horospherical coordinates are compatible with the hyperbolic
metric: `∂_u g(v, w) = g(Γ(u, v), w) + g(v, Γ(u, w))`. -/
theorem horoGamma_compatible (x u v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (warpedMetric Real.exp Real.exp) x u v w =
      warpedMetric Real.exp Real.exp x (horoGamma x u v) w
        + warpedMetric Real.exp Real.exp x v (horoGamma x u w) := by
  rw [fderiv_warpedMetric_apply Real.differentiableAt_exp Real.differentiableAt_exp,
    warpedMetric_apply, warpedMetric_apply, horoGamma_apply, horoGamma_apply, Real.deriv_exp]
  simp
  ring

/-- The Levi-Civita connection of hyperbolic space in horospherical coordinates. -/
def horoConn : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
    (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) :=
  christoffelConn horoGamma

/-- The connection of horospherical coordinates has no torsion. -/
theorem horoConn_torsion : horoConn.torsion = 0 := christoffelConn_torsion horoGamma_symm

/-- The connection of horospherical coordinates is compatible with the hyperbolic metric. -/
theorem horoConn_metric (Y Z : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x)
    (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv (𝓡 3) (fun y ↦ hyperbolicMetric.inner y (Y y) (Z y)) x v =
      hyperbolicMetric.inner x (horoConn Y x v) (Z x)
        + hyperbolicMetric.inner x (Y x) (horoConn Z x v) :=
  christoffelConn_metric (G := warpedMetric Real.exp Real.exp)
    (contDiff_warpedMetric_exp.differentiable (by simp)) horoGamma_compatible Y Z x v hY hZ

/-- The unit vector fields `∂_t, e^{-t} ∂_{x₁}, e^{-t} ∂_{x₂}` along the horospherical
coordinates. -/
def horoFrame : Fin 3 → Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
  scaledFrame ![fun _ ↦ 1, fun x ↦ Real.exp (-(x 0)), fun x ↦ Real.exp (-(x 0))]

/-- The fields of the horospherical frame are smooth. -/
theorem contMDiff_horoFrame (i : Fin 3) : CMDiff ∞ (T% (horoFrame i)) := by
  refine contMDiff_scaledFrame (fun j ↦ ?_) i
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(x 0)) :=
    ((coord 0).contDiff.neg).exp
  fin_cases j
  · exact contDiff_const
  · exact h
  · exact h

/-- The horospherical frame is orthonormal for the hyperbolic metric. -/
theorem horoFrame_orthonormal (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    hyperbolicMetric.inner x (horoFrame i x) (horoFrame j x) = if i = j then 1 else 0 := by
  have key : ∀ u v : EuclideanSpace ℝ (Fin 3), hyperbolicMetric.inner x u v =
      u 0 * v 0 + Real.exp (x 0) ^ 2 * (u 1 * v 1) + Real.exp (x 0) ^ 2 * (u 2 * v 2) :=
    fun u v ↦ warpedMetric_apply Real.exp Real.exp x u v
  have he : Real.exp (x 0) ^ 2 * (Real.exp (-(x 0)) * Real.exp (-(x 0))) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    simp
  refine (key _ _).trans ?_
  fin_cases i <;> fin_cases j <;> simp [horoFrame, scaledFrame, he]

/-- The horospherical frame is a positively oriented basis at every point. -/
theorem horoFrame_positive (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x), (∀ i, b i = horoFrame i x) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        (Manifold.Orientation.euclidean 3).toFun x := by
  refine scaledFrame_positive (fun i y ↦ ?_) x
  fin_cases i
  · exact one_pos
  · exact Real.exp_pos _
  · exact Real.exp_pos _

/-- The covariant derivatives of the frame fields: `∇_{e₀} e_j = 0`; `∇_{e₁} e₀ = e₁`,
`∇_{e₁} e₁ = -e₀`, `∇_{e₁} e₂ = 0`; `∇_{e₂} e₀ = e₂`, `∇_{e₂} e₁ = 0`, `∇_{e₂} e₂ = -e₀`. -/
theorem horoConn_horoFrame (x : EuclideanSpace ℝ (Fin 3)) :
    (horoConn (horoFrame 0) x (horoFrame 0 x) = 0 ∧ horoConn (horoFrame 1) x (horoFrame 0 x) = 0 ∧
      horoConn (horoFrame 2) x (horoFrame 0 x) = 0) ∧
    (horoConn (horoFrame 0) x (horoFrame 1 x) = horoFrame 1 x ∧
      horoConn (horoFrame 1) x (horoFrame 1 x) = -horoFrame 0 x ∧
      horoConn (horoFrame 2) x (horoFrame 1 x) = 0) ∧
    (horoConn (horoFrame 0) x (horoFrame 2 x) = horoFrame 2 x ∧
      horoConn (horoFrame 1) x (horoFrame 2 x) = 0 ∧
      horoConn (horoFrame 2) x (horoFrame 2 x) = -horoFrame 0 x) := by
  have d : ∀ w v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(y 0)) • w) x v =
        (Real.exp (-(x 0)) * -(v 0)) • w := fun w v ↦ by
    have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(y 0)) • w) _ x :=
      (((coord 0).hasFDerivAt (x := x)).neg.exp).smul_const w
    rw [h.fderiv]
    rfl
  -- `∇_v e₀ = (0, v₁, v₂)`
  have c0 : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦
          (1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) x v
        + horoGamma x v ((1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) =
      !₂[0, v 1, v 2] := fun v ↦ by
    rw [(hasFDerivAt_const _ x).fderiv, horoGamma_apply]
    ext k
    fin_cases k <;> simp
  -- `∇_v e₁ = (-e^{2t} v₁ e^{-t}, 0, 0)`
  have c1 : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(y 0)) •
          (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) x v
        + horoGamma x v
          (Real.exp (-(x 0)) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))) =
      !₂[-(Real.exp (x 0) ^ 2 * (v 1 * Real.exp (-(x 0)))), 0, 0] := fun v ↦ by
    rw [d, horoGamma_apply]
    ext k
    fin_cases k <;> simp
    ring
  -- `∇_v e₂ = (-e^{2t} v₂ e^{-t}, 0, 0)`
  have c2 : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(y 0)) •
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) x v
        + horoGamma x v
          (Real.exp (-(x 0)) • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) =
      !₂[-(Real.exp (x 0) ^ 2 * (v 2 * Real.exp (-(x 0)))), 0, 0] := fun v ↦ by
    rw [d, horoGamma_apply]
    ext k
    fin_cases k <;> simp
    ring
  have he : Real.exp (x 0) ^ 2 * (Real.exp (-(x 0)) * Real.exp (-(x 0))) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    simp
  refine ⟨⟨(c0 (horoFrame 0 x)).trans ?z₁, (c1 (horoFrame 0 x)).trans ?z₂,
      (c2 (horoFrame 0 x)).trans ?z₃⟩,
    ⟨(c0 (horoFrame 1 x)).trans ?f₁, (c1 (horoFrame 1 x)).trans ?n₁,
      (c2 (horoFrame 1 x)).trans ?z₄⟩,
    ⟨(c0 (horoFrame 2 x)).trans ?f₂, (c1 (horoFrame 2 x)).trans ?z₅,
      (c2 (horoFrame 2 x)).trans ?n₂⟩⟩
  case z₁ | z₂ | z₃ | z₄ | z₅ =>
    change (_ : EuclideanSpace ℝ (Fin 3)) = (0 : EuclideanSpace ℝ (Fin 3))
    ext k
    fin_cases k <;> simp [horoFrame, scaledFrame]
  case f₁ | f₂ =>
    ext k
    fin_cases k <;> simp [horoFrame, scaledFrame]
  case n₁ | n₂ =>
    change (_ : EuclideanSpace ℝ (Fin 3)) =
      -((1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    ext k
    fin_cases k <;> simp [horoFrame, scaledFrame, he]

end Riemannian
