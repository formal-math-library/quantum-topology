/-
The differential of a closed curve on a surface and its velocity; transversality of two curves at
a common point as a determinant; unit circles in the plane.
-/
import Canon.Lemmas.Manifold.CircleTangent
import Canon.Topology.Surface.Curve.GoldmanBracket

/-!
# Velocities of closed curves and unit circles in the plane

For a smooth closed curve `α : S¹ → S` on a surface, `ClosedCurve.velocity α s` is the derivative
at `0` of `u ↦ α (s e^{iu})`, read in the model plane.

* `ClosedCurve.range_mfderiv_eq_span_velocity`: the image of the differential of `α` at `s` is
  spanned by the velocity of `α` at `s`.
* `ClosedCurve.span_sup_span_eq_top_iff`: two vectors of the plane span it exactly when their
  determinant is not zero.
* `ClosedCurve.range_sup_range_eq_top_iff`: the images of the differentials of `α` at `s` and of
  `β` at `t` span the plane exactly when the determinant of the two velocities is not zero.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ClosedCurve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The velocity of a closed curve at `e^{iθ}` is the image under its differential of the velocity
of `u ↦ e^{iu}` at time `θ`. -/
theorem velocity_exp (α : ClosedCurve S) (θ : ℝ) :
    α.velocity (Circle.exp θ) =
      (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) α (Circle.exp θ)) (Manifold.circleExpVelocity θ) := by
  have hc : MDifferentiableAt 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp θ * Circle.exp u) 0 :=
    (contMDiff_const.mul (contMDiff_circleExp (m := ∞))).mdifferentiableAt (by simp)
  have hα : MDifferentiableAt (𝓡 1) (𝓡 2) α (Circle.exp θ) :=
    α.contMDiff.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply_of_eq (x := (0 : ℝ)) (hg := hα) (hf := hc)
    (hy := by simp) (v := (1 : ℝ))
  have h2 : (mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp θ * Circle.exp u) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1)) = Manifold.circleExpVelocity θ := by
    have h3 := Manifold.mfderiv_circleExp_mul_circleExp θ 1
    have hfun : (fun t : ℝ => Circle.exp θ * Circle.exp (1 * t)) =
        fun u : ℝ => Circle.exp θ * Circle.exp u := by
      funext t
      rw [one_mul]
    rw [hfun, one_smul] at h3
    exact h3
  rw [h2] at h1
  exact h1

/-- The image of the differential of a closed curve at a point of the circle is spanned by the
velocity of the curve at that point. -/
theorem range_mfderiv_eq_span_velocity (α : ClosedCurve S) (s : Circle) :
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 1) (𝓡 2) α s).toLinearMap = Submodule.span ℝ {α.velocity s} := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  rw [velocity_exp]
  apply le_antisymm
  · rintro x ⟨v, rfl⟩
    obtain ⟨c, rfl⟩ := Manifold.exists_eq_smul_circleExpVelocity θ v
    rw [ContinuousLinearMap.coe_coe, map_smul]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨Manifold.circleExpVelocity θ, rfl⟩

/-- Two vectors of the plane span it exactly when their determinant is not zero. -/
theorem span_sup_span_eq_top_iff (v w : EuclideanSpace ℝ (Fin 2)) :
    Submodule.span ℝ {v} ⊔ Submodule.span ℝ {w} = ⊤ ↔ v 0 * w 1 - v 1 * w 0 ≠ 0 := by
  constructor
  · intro h hdet
    have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        Submodule.span ℝ {v} ⊔ Submodule.span ℝ {w} := h ▸ Submodule.mem_top
    have h1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
        Submodule.span ℝ {v} ⊔ Submodule.span ℝ {w} := h ▸ Submodule.mem_top
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := by
      simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using h0
    obtain ⟨_, ⟨c, rfl⟩, _, ⟨d, rfl⟩, hcd⟩ := by
      simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using h1
    have e00 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ)) hab) 0
    have e01 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ)) hab) 1
    have e10 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ)) hcd) 0
    have e11 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ)) hcd) 1
    simp at e00 e01 e10 e11
    have : (1 : ℝ) = 0 := by
      linear_combination (-(c * v 1 + d * w 1)) * e00 - e11 + (c * v 0 + d * w 0) * e01 +
        (a * d - b * c) * hdet
    exact one_ne_zero this
  · intro hdet
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨((x 0 * w 1 - x 1 * w 0) / (v 0 * w 1 - v 1 * w 0)) • v,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      ((v 0 * x 1 - v 1 * x 0) / (v 0 * w 1 - v 1 * w 0)) • w,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring

/-- The images of the differentials of two closed curves at two points of the circle together
span the plane exactly when the determinant of the two velocities is not zero. -/
theorem range_sup_range_eq_top_iff (α β : ClosedCurve S) (s t : Circle) :
    LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) α s).toLinearMap ⊔
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) β t).toLinearMap = ⊤ ↔ α.velocityDet β s t ≠ 0 := by
  rw [range_mfderiv_eq_span_velocity, range_mfderiv_eq_span_velocity, span_sup_span_eq_top_iff]
  rfl

end ClosedCurve
