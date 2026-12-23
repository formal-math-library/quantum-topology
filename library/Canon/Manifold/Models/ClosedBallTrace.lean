/-
The ball as a cylinder over the sphere with a handle.
-/
import Canon.Manifold.SurgeryTrace
import Canon.Manifold.Models.SphereInclusion
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.SphereProdBall

/-!
# The ball as a cylinder over the sphere with a handle

The closed unit ball `Dᵏ⁺¹` of `ℝᵏ⁺¹` is cut along the sphere of radius `1/2`.  The outer shell
is a cylinder `Sᵏ × [0, 1]` over the unit sphere: the point `(x, t)` is `(1 - t/2) x`.  The inner
ball is a handle `Dᵏ⁺¹ × D⁰`: for a linear isometry `A` of `ℝᵏ⁺¹`, the point `(u, 0)` is
`A u / √(3 + ‖u‖²)`, so that the boundary `‖u‖ = 1` of the handle is glued to the top of the
cylinder by `u ↦ (A u, 1)`.  This file proves the facts that make the ball the trace of the
surgery on `Sᵏ` along the framed sphere `(u, 0) ↦ A u`, for an isometry `A` of negative
determinant, and assembles them in `Manifold.BallTrace.isTrace_closedBall`.
-/

open scoped Manifold ContDiff
open Module Metric Set

noncomputable section

namespace Manifold.BallTrace

variable {k : ℕ}

/-! ### The cylinder -/

/-- The point `(1 - t/2) x` of `ℝᵏ⁺¹`, for a point `x` of the unit sphere and `t` in
`[0, 1]`. -/
def cylVec (z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (1 - (z.2 : ℝ) / 2) • (z.1 : EuclideanSpace ℝ (Fin (k + 1)))

/-- The point `(1 - t/2) x` has norm `1 - t/2`. -/
theorem norm_cylVec (z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval) :
    ‖cylVec z‖ = 1 - (z.2 : ℝ) / 2 := by
  rw [cylVec, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg]
  linarith [z.2.2.2]

/-- The cylinder `Sᵏ × [0, 1] → Dᵏ⁺¹`, `(x, t) ↦ (1 - t/2) x`, onto the shell between the
spheres of radius `1/2` and `1`. -/
def cyl (z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval) : ClosedBall (k + 1) :=
  ClosedBall.mk (cylVec z) (by rw [norm_cylVec]; linarith [z.2.2.1])

/-- The cylinder is injective. -/
theorem injective_cyl : Function.Injective (cyl (k := k)) := by
  intro z z' h
  have hv : cylVec z = cylVec z' := congrArg ClosedBall.val h
  have hn : 1 - (z.2 : ℝ) / 2 = 1 - (z'.2 : ℝ) / 2 := by
    rw [← norm_cylVec, ← norm_cylVec, hv]
  have ht : z.2 = z'.2 := Subtype.ext (by linarith)
  have hpos : (1 - (z.2 : ℝ) / 2) ≠ 0 := by linarith [z.2.2.2]
  have hx : (z.1 : EuclideanSpace ℝ (Fin (k + 1))) = z'.1 := by
    unfold cylVec at hv
    rw [← hn] at hv
    exact smul_right_injective _ hpos hv
  exact Prod.ext (Subtype.ext hx) ht

/-- The bottom of the cylinder is the inclusion of the sphere. -/
theorem cyl_zero (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    cyl (x, 0) = ClosedBall.sphereInclusion k x :=
  ClosedBall.ext (by simp [cyl, cylVec, ClosedBall.val_mk])

/-- The point `(1 - t/2) x` depends smoothly on `(x, t)`. -/
theorem contMDiff_cylVec :
    ContMDiff ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ (cylVec (k := k)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  have h1 : ContMDiff ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval =>
        (z.1 : EuclideanSpace ℝ (Fin (k + 1)))) :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (k + 1))) (n := k)).comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval => (z.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hg : ContDiff ℝ ∞ (fun s : ℝ => 1 - s / 2) := by fun_prop
  exact (hg.comp_contMDiff h2).smul h1

/-- The cylinder is smooth. -/
theorem contMDiff_cyl : ContMDiff ((𝓡 k).prod (𝓡∂ 1)) (𝓡∂ (k + 1)) ∞ (cyl (k := k)) :=
  ClosedBall.contMDiff_mk (m := ⊤) contMDiff_cylVec _

/-- The cylinder is a closed embedding. -/
theorem isClosedEmbedding_cyl : Topology.IsClosedEmbedding (cyl (k := k)) :=
  contMDiff_cyl.continuous.isClosedEmbedding injective_cyl

/-- The differential of `(x, t) ↦ (1 - t/2) x` is injective at every point: the direction
`y / ‖y‖` and the height `2 (1 - ‖y‖)` of a vector `y ≠ 0` recover `x` and `t`. -/
theorem injective_mfderiv_cylVec
    (z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval) :
    Function.Injective (mfderiv ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (cylVec (k := k)) z) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  have hpos : 0 < ‖cylVec z‖ := by
    rw [norm_cylVec]
    linarith [z.2.2.2]
  have hne : cylVec z ≠ 0 := norm_pos_iff.1 hpos
  have hc : MDifferentiableAt ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (cylVec (k := k)) z := (contMDiff_cylVec z).mdifferentiableAt (by simp)
  have hnorm : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖) (cylVec z) :=
    (contDiffAt_norm ℝ hne (n := 1)).differentiableAt one_ne_zero
  have hP₁ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖⁻¹ • y)
      (cylVec z) := (hnorm.inv hpos.ne').smul differentiableAt_id
  have hP₂ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => 2 * (1 - ‖y‖))
      (cylVec z) := ((differentiableAt_const _).sub hnorm).const_mul 2
  have h1 : (fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖⁻¹ • y) ∘ cylVec (k := k) =
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
        EuclideanSpace ℝ (Fin (k + 1))) ∘ Prod.fst := by
    funext w
    have hw : (1 - (w.2 : ℝ) / 2) ≠ 0 := by linarith [w.2.2.2]
    simp only [Function.comp_apply]
    rw [norm_cylVec, cylVec, smul_smul, inv_mul_cancel₀ hw, one_smul]
  have h2 : (fun y : EuclideanSpace ℝ (Fin (k + 1)) => 2 * (1 - ‖y‖)) ∘ cylVec (k := k) =
      (Subtype.val : unitInterval → ℝ) ∘ Prod.snd := by
    funext w
    simp only [Function.comp_apply]
    rw [norm_cylVec]
    ring
  have c1 := mfderiv_comp z hP₁.mdifferentiableAt hc
  rw [h1, mfderiv_comp z (mdifferentiableAt_coe_sphere (n := k) z.1) mdifferentiableAt_fst,
    mfderiv_fst] at c1
  have c2 := mfderiv_comp z hP₂.mdifferentiableAt hc
  rw [h2, mfderiv_comp z ((contMDiff_subtypeVal_Icc (n := 1) z.2).mdifferentiableAt one_ne_zero)
    mdifferentiableAt_snd, mfderiv_snd] at c2
  intro v v' hvv'
  have e1 := (congrArg (fun L => L v) c1).trans
    ((congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖⁻¹ • y) (cylVec z)) hvv').trans
        (congrArg (fun L => L v') c1).symm)
  have e2 := (congrArg (fun L => L v) c2).trans
    ((congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) 𝓘(ℝ)
      (fun y : EuclideanSpace ℝ (Fin (k + 1)) => 2 * (1 - ‖y‖)) (cylVec z)) hvv').trans
        (congrArg (fun L => L v') c2).symm)
  exact Prod.ext (injective_mfderiv_coe_sphere (m := k) z.1 e1)
    (injective_mfderiv_subtypeVal_Icc z.2 e2)

/-- The differential of the cylinder is injective at every point. -/
theorem injective_mfderiv_cyl
    (z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval) :
    Function.Injective (mfderiv ((𝓡 k).prod (𝓡∂ 1)) (𝓡∂ (k + 1)) (cyl (k := k)) z) := by
  have hcomp : mfderiv ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ cyl) z =
      (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) (cyl z)).comp
        (mfderiv ((𝓡 k).prod (𝓡∂ 1)) (𝓡∂ (k + 1)) cyl z) :=
    mfderiv_comp z ((ClosedBall.contMDiff_val (cyl z)).mdifferentiableAt (by simp))
      ((contMDiff_cyl z).mdifferentiableAt (by simp))
  intro v v' hvv'
  refine injective_mfderiv_cylVec z ?_
  change mfderiv ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ cyl) z v =
    mfderiv ((𝓡 k).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ cyl) z v'
  rw [hcomp]
  exact congrArg (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    (ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) (cyl z)) hvv'

/-! ### The handle -/

variable (A : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)))

/-- The point `A u / √(3 + ‖u‖²)` of `ℝᵏ⁺¹`, for a point `(u, v)` of `ℝᵏ⁺¹ × ℝ⁰`. -/
def handleVec (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (Real.sqrt (3 + ‖q.1‖ ^ 2))⁻¹ • A q.1

/-- The number `√(3 + ‖u‖²)` is positive. -/
theorem sqrt_three_add_pos (u : EuclideanSpace ℝ (Fin (k + 1))) :
    0 < Real.sqrt (3 + ‖u‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The point `A u / √(3 + ‖u‖²)` has norm `‖u‖ / √(3 + ‖u‖²)`. -/
theorem norm_handleVec (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) :
    ‖handleVec A q‖ = ‖q.1‖ / Real.sqrt (3 + ‖q.1‖ ^ 2) := by
  rw [handleVec, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    LinearIsometryEquiv.norm_map, inv_mul_eq_div]

/-- The point `A u / √(3 + ‖u‖²)` lies in the open unit ball. -/
theorem norm_handleVec_lt_one (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) :
    ‖handleVec A q‖ < 1 := by
  rw [norm_handleVec, div_lt_one (sqrt_three_add_pos q.1)]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The handle `Dᵏ⁺¹ × D⁰ → Dᵏ⁺¹`, `(u, v) ↦ A u / √(3 + ‖u‖²)`, onto the ball of radius `1/2`;
the formula makes sense, and is smooth, on all of `ℝᵏ⁺¹ × ℝ⁰`. -/
def handle (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) : ClosedBall (k + 1) :=
  ClosedBall.mk (handleVec A q) (norm_handleVec_lt_one A q).le

/-- The inverse `y ↦ √(3 / (1 - ‖y‖²)) A⁻¹ y` of `u ↦ A u / √(3 + ‖u‖²)`, on the open unit
ball. -/
def handleInv (y : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  Real.sqrt (3 / (1 - ‖y‖ ^ 2)) • A.symm y

/-- The map `y ↦ √(3 / (1 - ‖y‖²)) A⁻¹ y` is a left inverse of `u ↦ A u / √(3 + ‖u‖²)`. -/
theorem handleInv_handleVec (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) :
    handleInv A (handleVec A q) = q.1 := by
  have hs := sqrt_three_add_pos q.1
  have hsq : Real.sqrt (3 + ‖q.1‖ ^ 2) ^ 2 = 3 + ‖q.1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : (3 + ‖q.1‖ ^ 2) ≠ 0 := by positivity
  have h1 : 3 / (1 - ‖handleVec A q‖ ^ 2) = Real.sqrt (3 + ‖q.1‖ ^ 2) ^ 2 := by
    have h2 : 1 - ‖q.1‖ ^ 2 / (3 + ‖q.1‖ ^ 2) = 3 / (3 + ‖q.1‖ ^ 2) := by
      field_simp
      ring
    rw [norm_handleVec, div_pow, hsq, h2]
    field_simp
  rw [handleInv, h1, Real.sqrt_sq hs.le, handleVec, map_smul,
    LinearIsometryEquiv.symm_apply_apply, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- The map `u ↦ A u / √(3 + ‖u‖²)` is a left inverse of `y ↦ √(3 / (1 - ‖y‖²)) A⁻¹ y` on the
open unit ball. -/
theorem handleVec_handleInv {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : ‖y‖ < 1) :
    handleVec A (handleInv A y, 0) = y := by
  have h1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hc : 0 < Real.sqrt (3 / (1 - ‖y‖ ^ 2)) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖handleInv A y‖ ^ 2 = 3 / (1 - ‖y‖ ^ 2) * ‖y‖ ^ 2 := by
    rw [handleInv, norm_smul, Real.norm_of_nonneg hc.le, LinearIsometryEquiv.norm_map, mul_pow,
      Real.sq_sqrt (by positivity)]
  have h2 : 3 + ‖handleInv A y‖ ^ 2 = Real.sqrt (3 / (1 - ‖y‖ ^ 2)) ^ 2 := by
    rw [hn, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  change (Real.sqrt (3 + ‖handleInv A y‖ ^ 2))⁻¹ • A (handleInv A y) = y
  rw [h2, Real.sqrt_sq hc.le, handleInv, map_smul, LinearIsometryEquiv.apply_symm_apply,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The map `y ↦ √(3 / (1 - ‖y‖²)) A⁻¹ y` carries the ball of radius `1/2` into the unit
ball. -/
theorem norm_handleInv_le {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : ‖y‖ ≤ 1 / 2) :
    ‖handleInv A y‖ ≤ 1 := by
  have h0 := norm_nonneg y
  have h1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith
  have h2 : Real.sqrt (3 / (1 - ‖y‖ ^ 2)) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ h1]
    nlinarith
  rw [handleInv, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    LinearIsometryEquiv.norm_map]
  calc Real.sqrt (3 / (1 - ‖y‖ ^ 2)) * ‖y‖ ≤ 2 * (1 / 2) :=
        mul_le_mul h2 hy h0 (by norm_num)
    _ = 1 := by norm_num

/-- The handle is injective. -/
theorem injective_handle : Function.Injective (handle A) := by
  intro q q' h
  have hv : handleVec A q = handleVec A q' := congrArg ClosedBall.val h
  have h1 := congrArg (handleInv A) hv
  rw [handleInv_handleVec, handleInv_handleVec] at h1
  exact Prod.ext h1 (Subsingleton.elim _ _)

/-- The map `(u, v) ↦ A u / √(3 + ‖u‖²)` is smooth. -/
theorem contDiff_handleVec : ContDiff ℝ ∞ (handleVec A) := by
  have h1 : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0) => 3 + ‖q.1‖ ^ 2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have h2 : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0) =>
        Real.sqrt (3 + ‖q.1‖ ^ 2)) :=
    h1.sqrt fun q => by positivity
  exact (h2.inv fun q => (sqrt_three_add_pos q.1).ne').smul (A.contDiff.comp contDiff_fst)

/-- The handle is smooth. -/
theorem contMDiff_handle :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ (k + 1)) ∞
      (handle A) :=
  ClosedBall.contMDiff_mk (m := ⊤) (contDiff_handleVec A).contMDiff _

/-- The differential of `(u, v) ↦ A u / √(3 + ‖u‖²)` is injective at every point. -/
theorem injective_fderiv_handleVec
    (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) :
    Function.Injective (fderiv ℝ (handleVec A) q) := by
  have hlt := norm_handleVec_lt_one A q
  have h1 : 0 < 1 - ‖handleVec A q‖ ^ 2 := by nlinarith [norm_nonneg (handleVec A q)]
  have hG : DifferentiableAt ℝ (handleInv A) (handleVec A q) := by
    have hsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖ ^ 2)
        (handleVec A q) := (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero _
    have hden : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => 1 - ‖y‖ ^ 2)
        (handleVec A q) := (differentiableAt_const (1 : ℝ)).fun_sub hsq
    have hn : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => 3 / (1 - ‖y‖ ^ 2))
        (handleVec A q) := by
      simp only [div_eq_mul_inv]
      exact (hden.inv h1.ne').const_mul 3
    exact (hn.sqrt (by positivity)).smul A.symm.differentiableAt
  have hH : DifferentiableAt ℝ (handleVec A) q :=
    (contDiff_handleVec A).differentiable (by simp) q
  have hcomp := fderiv_comp q hG hH
  have hid : handleInv A ∘ handleVec A = Prod.fst := funext (handleInv_handleVec A)
  rw [hid, fderiv_fst] at hcomp
  intro v v' hvv'
  have h2 := (congrArg (fun L => L v) hcomp).trans
    ((congrArg (fderiv ℝ (handleInv A) (handleVec A q)) hvv').trans
      (congrArg (fun L => L v') hcomp).symm)
  exact Prod.ext h2 (Subsingleton.elim _ _)

/-- The handle `Dᵏ⁺¹ × D⁰` has the unique differential property. -/
theorem uniqueDiffOn_handle : UniqueDiffOn ℝ
    (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  (uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)).prod
    (uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩))

/-- The differential of the handle within `Dᵏ⁺¹ × D⁰` is injective at every point of it. -/
theorem injective_mfderivWithin_handle
    {q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ (k + 1))
        (handle A) (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) q) := by
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0))
      (𝓡∂ (k + 1)) (handle A) q := (contMDiff_handle A q).mdifferentiableAt (by simp)
  rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_handle q hq).uniqueMDiffWithinAt hd]
  have hcomp : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ handle A) q =
      (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        (ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) (handle A q)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)) (𝓡∂ (k + 1))
          (handle A) q) :=
    mfderiv_comp q ((ClosedBall.contMDiff_val (handle A q)).mdifferentiableAt (by simp)) hd
  intro v v' hvv'
  refine injective_fderiv_handleVec A q ?_
  rw [← mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ handle A) q v =
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) ∘ handle A) q v'
  rw [hcomp]
  exact congrArg (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    (ClosedBall.val : ClosedBall (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) (handle A q)) hvv'

/-! ### The gluing -/

/-- The boundary of the handle is the top of the cylinder: `handle (u, v) = cyl (A u, 1)` for
`u` in `Sᵏ`. -/
theorem handle_eq_cyl (p : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
    closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :
    handle A ((p.1 : EuclideanSpace ℝ (Fin (k + 1))), (p.2 : EuclideanSpace ℝ (Fin 0))) =
      cyl (sphereEquiv A p.1, 1) := by
  refine ClosedBall.ext ?_
  change (Real.sqrt (3 + ‖(p.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2))⁻¹ • A p.1 =
    (1 - ((1 : unitInterval) : ℝ) / 2) • (sphereEquiv A p.1 : EuclideanSpace ℝ (Fin (k + 1)))
  have h4 : Real.sqrt (3 + 1 ^ 2) = 2 := by
    rw [show (3 : ℝ) + 1 ^ 2 = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h1 : (((1 : unitInterval) : ℝ)) = 1 := rfl
  rw [norm_eq_of_mem_sphere, h4, coe_sphereEquiv, h1]
  norm_num

/-- The cylinder and the handle meet only along the boundary of the handle. -/
theorem norm_eq_one_of_cyl_eq_handle
    (z : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × unitInterval)
    {q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin 0)}
    (hq : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) (h : cyl z = handle A q) : ‖q.1‖ = 1 := by
  have hv : cylVec z = handleVec A q := congrArg ClosedBall.val h
  have hn : 1 - (z.2 : ℝ) / 2 = ‖q.1‖ / Real.sqrt (3 + ‖q.1‖ ^ 2) := by
    rw [← norm_cylVec, ← norm_handleVec A, hv]
  have hr : ‖q.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.1
  have h0 := norm_nonneg q.1
  have hs := sqrt_three_add_pos q.1
  have hsq : Real.sqrt (3 + ‖q.1‖ ^ 2) ^ 2 = 3 + ‖q.1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (1 : ℝ) / 2 ≤ ‖q.1‖ / Real.sqrt (3 + ‖q.1‖ ^ 2) := by
    rw [← hn]
    linarith [z.2.2.2]
  rw [div_le_div_iff₀ (by norm_num) hs] at h1
  have h2 : Real.sqrt (3 + ‖q.1‖ ^ 2) ^ 2 ≤ (2 * ‖q.1‖) ^ 2 :=
    pow_le_pow_left₀ hs.le (by linarith) 2
  rw [hsq] at h2
  exact le_antisymm hr (le_of_not_gt fun hlt => by nlinarith)

/-- The cylinder and the handle cover the ball. -/
theorem range_cyl_union_image_handle :
    range (cyl (k := k)) ∪ handle A '' (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) = univ := by
  refine eq_univ_of_forall fun y => ?_
  have hy1 : ‖y.val‖ ≤ 1 := y.norm_val_le
  by_cases h : 1 / 2 ≤ ‖y.val‖
  · have hpos : 0 < ‖y.val‖ := by linarith
    refine Or.inl ⟨(⟨‖y.val‖⁻¹ • y.val, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩,
      ⟨2 * (1 - ‖y.val‖), by constructor <;> linarith⟩), ClosedBall.ext ?_⟩
    change (1 - (2 * (1 - ‖y.val‖)) / 2) • (‖y.val‖⁻¹ • y.val) = y.val
    rw [smul_smul, show 1 - 2 * (1 - ‖y.val‖) / 2 = ‖y.val‖ by ring, mul_inv_cancel₀ hpos.ne',
      one_smul]
  · push Not at h
    exact Or.inr ⟨(handleInv A y.val, 0),
      ⟨mem_closedBall_zero_iff.2 (norm_handleInv_le A h.le), by simp⟩,
      ClosedBall.ext (handleVec_handleInv A (by linarith))⟩

/-! ### The framed sphere -/

/-- For a linear isometry `A` of `ℝᵏ⁺¹` of negative determinant, the map `Sᵏ × D⁰ → Sᵏ`,
`(u, v) ↦ A u`, is a framed `k`-sphere in the sphere `Sᵏ` with its standard orientation. -/
theorem exists_embedding_sphereEquiv
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) < 0) :
    ∃ S : FramedSphere.Embedding (sphereOrientation k) k 0,
      ∀ p, S.toFun p = sphereEquiv A p.1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (k + 1))
  refine ⟨{ toFun := fun p => sphereEquiv A p.1
            injective' := fun p q h => Prod.ext ((sphereEquiv A).injective h)
              (Subtype.ext (Subsingleton.elim _ _))
            exists_extension' := ⟨fun p => sphereEquiv A p.1,
              ((contMDiff_sphereEquiv (n := k) _).of_le le_top).comp contMDiff_fst,
              fun _ => rfl, fun p => ?_⟩ },
    fun p => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin 0),
      q = (p.1, (p.2 : EuclideanSpace ℝ (Fin 0))) := ⟨_, rfl⟩
  rw [← hq]
  have h1 := Orientation.preservesAt_fst_sphere_prod_zero k (sphereOrientation k) q
  have h2 : (sphereOrientation k).PreservesAt (-sphereOrientation k) (sphereEquiv A) q.1 :=
    (reverses_sphereEquiv_iff k _).2 hA q.1
  exact h2.comp h1 ((contMDiff_sphereEquiv (n := k) _).mdifferentiable (by simp) q.1)
    mdifferentiableAt_fst

/-- A framed sphere `(u, v) ↦ A u` fills the sphere `Sᵏ`. -/
theorem surjective_of_eq_sphereEquiv {S : FramedSphere.Embedding (sphereOrientation k) k 0}
    (hS : ∀ p, S.toFun p = sphereEquiv A p.1) : Function.Surjective S.toFun := fun x =>
  ⟨((sphereEquiv A).symm x, ⟨0, by simp⟩), by
    rw [hS]
    exact (sphereEquiv A).apply_symm_apply x⟩

/-! ### The trace -/

section Trace

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N]

/-- The ball `Dᵏ⁺¹`, cut into the cylinder and the handle of this file, is the trace of the
surgery on the sphere `Sᵏ` along the framed sphere `S : (u, v) ↦ A u`, with incoming end the
sphere, by the inclusion, as soon as it is a cobordism from `Sᵏ` to the result `N` of the
surgery: the boundary of the ball, for the orientation `oW`, is `-Sᵏ ⊔ N` by the map
`Sum.elim (ClosedBall.sphereInclusion k) f`, and `N` is a result of the surgery along `S`. -/
theorem isTrace_closedBall (oN : Orientation (𝓡 k) N)
    (oW : Orientation (𝓡∂ (k + 1)) (ClosedBall (k + 1))) {f : N → ClosedBall (k + 1)}
    (hf : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ f)
    {S : FramedSphere.Embedding (sphereOrientation k) k 0}
    (hS : ∀ p, S.toFun p = sphereEquiv A p.1)
    (hbd : ((-sphereOrientation k).sum oN).IsBoundary
      (Sum.elim (ClosedBall.sphereInclusion k) f) oW)
    (hsurg : ∃ hkm : k + 0 = finrank ℝ (EuclideanSpace ℝ (Fin k)),
      (FramedSphere.sphere k 0 hkm S).IsSurgery oN) :
    S.IsTrace oN oW (Sum.elim (ClosedBall.sphereInclusion k) f) := by
  refine ⟨cyl, handle A, isClosedEmbedding_cyl, (contMDiff_handle A).continuous.continuousOn,
    (injective_handle A).injOn, range_cyl_union_image_handle A, fun p => ?_,
    fun z q hq h => norm_eq_one_of_cyl_eq_handle A z hq h,
    fun z _ => ⟨contMDiff_cyl z, injective_mfderiv_cyl z⟩,
    fun q hq _ => ⟨(contMDiff_handle A q).contMDiffWithinAt, injective_mfderivWithin_handle A hq⟩,
    fun x => (cyl_zero x).symm, ContMDiff.sumElim (ClosedBall.contMDiff_sphereInclusion k) hf,
    hbd, ?_⟩
  · rw [hS]
    exact handle_eq_cyl A p
  · obtain ⟨hkm, i, B, hB, hi, hinj, hpres, himg⟩ := hsurg
    have hB' : B = ∅ := hB
    have hsurj := surjective_of_eq_sphereEquiv A hS
    have hN : IsEmpty N := ⟨fun y => by
      obtain ⟨p, hp⟩ := hsurj (i y)
      have hy : i y ∈ S.coreᶜ := himg ▸ mem_image_of_mem i (by simp [hB'])
      refine hy ⟨p.1, ?_⟩
      rw [← hp]
      exact congrArg S.toFun (Prod.ext rfl (Subsingleton.elim _ _))⟩
    exact ⟨hkm, i, B, hB, IsLocalDiffeomorphOn.contMDiffOn hi, hinj, hpres, himg,
      fun y => isEmptyElim y, fun y => isEmptyElim y⟩

end Trace

end Manifold.BallTrace
