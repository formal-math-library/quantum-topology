import Canon.Lemmas.Riemannian.ChristoffelConnection
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# A metric connection with torsion, a reversed frame and a field that is not differentiable

Examples on Euclidean three-space `ℝ³` for the connections of
`Canon.Lemmas.Riemannian.ChristoffelConnection`:

* `Riemannian.twistGamma`: the Christoffel symbols `Γ(u, v) = u₀ (v₁ ∂₂ - v₂ ∂₁)`; the
  connection they give is compatible with the flat metric
  (`christoffelConn_twistGamma_metric`) and has torsion (`christoffelConn_twistGamma_torsion`).
* `Riemannian.swapFrame`: the frame `∂₀, ∂₂, ∂₁`, which is smooth, orthonormal and positively
  oriented for the orientation opposite to the standard one.
* `Riemannian.absField`: the field `|y₀| ∂₀`, which is not differentiable at the origin.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

/-! ### A connection with torsion that is compatible with the flat metric -/

/-- The Christoffel symbols `Γ(u, v) = u₀ (v₁ ∂₂ - v₂ ∂₁)` on `ℝ³`: parallel transport along the
first coordinate turns the plane of the other two. -/
def twistGamma (_ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight
    ((EuclideanSpace.proj (1 : Fin 3)).smulRight
        (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) -
      (EuclideanSpace.proj (2 : Fin 3)).smulRight
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))

/-- The value of the Christoffel symbols `twistGamma`: `Γ(u, v) = u₀ (v₁ ∂₂ - v₂ ∂₁)`. -/
theorem twistGamma_apply (x u v : EuclideanSpace ℝ (Fin 3)) :
    twistGamma x u v = u 0 • (v 1 • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      - v 2 • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
  simp [twistGamma]

/-- The connection with symbols `twistGamma` has torsion. -/
theorem christoffelConn_twistGamma_torsion : (christoffelConn twistGamma).torsion ≠ 0 := by
  refine christoffelConn_torsion_ne_zero (x := 0)
    (u := (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    (v := (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) ?_
  rw [twistGamma_apply, twistGamma_apply]
  intro h
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  simp at h2

/-- The connection with symbols `twistGamma` is compatible with the flat metric. -/
theorem christoffelConn_twistGamma_metric
    (Y Z : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv (𝓡 3) (fun y ↦ (flatMetric (EuclideanSpace ℝ (Fin 3))).inner y (Y y) (Z y)) x v =
      (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x (christoffelConn twistGamma Y x v) (Z x)
        + (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x (Y x)
          (christoffelConn twistGamma Z x v) := by
  refine christoffelConn_metric (Γ := twistGamma) (G := fun _ ↦ innerSL ℝ)
    (differentiable_const _) (fun x u v w ↦ ?_) Y Z x v hY hZ
  rw [show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) =>
      (innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x = 0 from
    (hasFDerivAt_const _ x).fderiv]
  change (0 : ℝ) = inner ℝ (twistGamma x u v) w + inner ℝ v (twistGamma x u w)
  rw [twistGamma_apply, twistGamma_apply]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul,
    conj_trivial]
  ring

/-! ### The standard frame in the order `∂₀, ∂₂, ∂₁` -/

/-- The constant vector fields `∂₀, ∂₂, ∂₁` on `ℝ³`: the standard frame with its last two fields
exchanged. -/
def swapFrame (i : Fin 3) : Π x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x :=
  fun _ ↦ (EuclideanSpace.single (Equiv.swap (1 : Fin 3) 2 i) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The fields of the frame `∂₀, ∂₂, ∂₁` are smooth. -/
theorem contMDiff_swapFrame (i : Fin 3) : CMDiff ∞ (T% (swapFrame i)) :=
  contMDiff_section_of_contDiff contDiff_const

/-- The frame `∂₀, ∂₂, ∂₁` is orthonormal for the flat metric. -/
theorem swapFrame_orthonormal (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (flatMetric (EuclideanSpace ℝ (Fin 3))).inner x (swapFrame i x) (swapFrame j x) =
      if i = j then 1 else 0 := by
  rw [flatMetric_inner_apply]
  change inner ℝ (EuclideanSpace.single (Equiv.swap (1 : Fin 3) 2 i) (1 : ℝ))
    (EuclideanSpace.single (Equiv.swap (1 : Fin 3) 2 j) (1 : ℝ)) = _
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  simp only [(Equiv.swap (1 : Fin 3) 2).injective.eq_iff]

/-- The standard basis of `ℝ³` in the order `e₀, e₂, e₁` is positive for the orientation opposite
to the standard one. -/
theorem exists_basis_swap_orientation (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ i, b i = EuclideanSpace.single (Equiv.swap (1 : Fin 3) 2 i) (1 : ℝ)) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        -(Manifold.Orientation.euclidean 3).toFun x := by
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (Equiv.swap (1 : Fin 3) 2),
    fun i => ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Equiv.symm_swap]
    exact EuclideanSpace.basisFun_apply (Fin 3) ℝ _
  · have h := (Manifold.Orientation.basisFun_reindex_perm_orientation_eq_euclidean_iff
      (Equiv.swap (1 : Fin 3) 2) x).not.mpr (by
        rw [Equiv.Perm.sign_swap (by decide)]
        decide)
    exact (Orientation.ne_iff_eq_neg _ _ (Fintype.card_fin _)).mp h

/-- The frame `∂₀, ∂₂, ∂₁` is positively oriented for the orientation opposite to the standard
one. -/
theorem swapFrame_negative (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x), (∀ i, b i = swapFrame i x) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).orientation =
        (-Manifold.Orientation.euclidean 3).toFun x :=
  exists_basis_swap_orientation x

/-! ### A field that is not differentiable -/

/-- The vector field `|y₀| ∂₀` on `ℝ³`. -/
def absField : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) y :=
  fun y ↦ |y 0| • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The field `|y₀| ∂₀` on `ℝ³` is not differentiable at the origin. -/
theorem not_mdifferentiableAt_absField :
    ¬ MDiffAt (T% absField) (0 : EuclideanSpace ℝ (Fin 3)) := by
  rw [mdifferentiableAt_section_iff]
  intro h
  have hl : DifferentiableAt ℝ
      (fun t : ℝ => t • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 0 :=
    differentiableAt_id.smul_const _
  have hg : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) =>
        EuclideanSpace.proj (0 : Fin 3) (absField y : EuclideanSpace ℝ (Fin 3)))
      ((fun t : ℝ => t • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 0) := by
    rw [show (fun t : ℝ => t • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 0 =
      0 from zero_smul _ _]
    exact (EuclideanSpace.proj (0 : Fin 3)).differentiableAt.comp _ h
  have hc := DifferentiableAt.comp (0 : ℝ) hg hl
  have he : ((fun y : EuclideanSpace ℝ (Fin 3) =>
      EuclideanSpace.proj (0 : Fin 3) (absField y : EuclideanSpace ℝ (Fin 3))) ∘
      fun t : ℝ => t • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) =
      (abs : ℝ → ℝ) := by
    funext t
    simp [absField]
  rw [he] at hc
  exact not_differentiableAt_abs_zero hc

end Riemannian
