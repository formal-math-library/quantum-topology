/-
The metric of constant curvature in central coordinates and its sectional curvatures.
-/
import Canon.Riemannian.Curvature
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-!
# The metric of constant curvature in central coordinates

For a real number `κ` the central projection from the origin sends the quadric
`⟨x, x⟩ + κ⁻¹ t² = κ⁻¹` of `E × ℝ` (the sphere for `κ = 1`, the hyperboloid for `κ = -1`) to the
hyperplane `t = 1`; in the coordinate `y` of that hyperplane the metric of the quadric is
`g_y(u, v) = ⟨u, v⟩ / (1 + κ ‖y‖²) − κ ⟨y, u⟩ ⟨y, v⟩ / (1 + κ ‖y‖²)²`,
defined where `1 + κ ‖y‖² > 0`. This file computes its Christoffel symbols, its curvature tensor
and its sectional curvatures, which are all equal to `κ`.

## Main definitions

* `Riemannian.centralMetric κ`: the metric above, a metric in coordinates on an inner product
  space.
* `Riemannian.centralParam κ e ι`: the parametrisation `y ↦ (e + ι y) / √(1 + κ ‖y‖²)` of a
  quadric by its central projection.

## Main results

* `Riemannian.christoffel_centralMetric`: the Christoffel symbols
  `Γ(u, v) = −κ (⟨y, u⟩ v + ⟨y, v⟩ u) / (1 + κ ‖y‖²)`.
* `Riemannian.curvature_centralMetric`: the curvature tensor
  `R(u, v) w = κ (g(v, w) u − g(u, w) v)`.
* `Riemannian.sectionalCurvature_centralMetric`: the sectional curvatures are equal to `κ`.
* `Riemannian.pullback_centralParam`: the pull-back of a bilinear form `B` under the central
  parametrisation is the central metric, when `B` restricts to the inner product on the image of
  `ι`, for which `e` is orthogonal to that image, and `B(e, e) = κ = ±1`.
-/

open scoped RealInnerProductSpace Topology ContDiff

namespace Riemannian

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → F →L[ℝ] F →L[ℝ] ℝ} {y : F}

/-- The derivative of the composition of a differentiable map with a continuous linear form is
the composition of its derivative with the form. -/
theorem fderiv_linearForm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G}
    (hd : DifferentiableAt ℝ f y) (L : G →L[ℝ] ℝ) (w : F) :
    fderiv ℝ (fun z => L (f z)) y w = L (fderiv ℝ f y w) :=
  congrArg (fun M : F →L[ℝ] ℝ => M w) (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv

/-- The derivative of a coefficient `z ↦ g z a b` of a differentiable family of bilinear forms is
the coefficient of the derivative. -/
theorem fderiv_bilin_apply (hd : DifferentiableAt ℝ g y) (w a b : F) :
    fderiv ℝ (fun z => g z a b) y w = fderiv ℝ g y w a b := by
  have h := fderiv_linearForm_comp (G := F →L[ℝ] F →L[ℝ] ℝ) (f := g) hd
    ((ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) a)) w
  exact h

/-- Symmetric symbols `Γ` that are compatible with a symmetric nondegenerate metric,
`∂_w g(u, v) = g(Γ(w, u), v) + g(u, Γ(w, v))`, are its Christoffel symbols. -/
theorem christoffel_eq_of_compatible (hg : ∀ z u v, g z u v = g z v u)
    (hy : (g y).IsInvertible) {Γ : F → F → F} (hΓ : ∀ u v, Γ u v = Γ v u)
    (hc : ∀ w u v, fderiv ℝ g y w u v = g y (Γ w u) v + g y u (Γ w v)) (u v : F) :
    christoffel g y u v = Γ u v := by
  rw [christoffel, hy.inverse_apply_eq]
  refine ContinuousLinearMap.ext fun w => ?_
  have hl : christoffelLower g y u v w =
      (fderiv ℝ g y u v w + fderiv ℝ g y v u w - fderiv ℝ g y w u v) / 2 := by
    simp [christoffelLower]
    ring
  rw [hl, hc u v w, hc v u w, hc w u v, hΓ v u, hΓ w u, hΓ w v, hg y v (Γ u w), hg y u (Γ v w)]
  ring

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric of constant curvature `κ` in central coordinates:
`g_y(u, v) = ⟨u, v⟩ / (1 + κ ‖y‖²) − κ ⟨y, u⟩ ⟨y, v⟩ / (1 + κ ‖y‖²)²`. -/
noncomputable def centralMetric (κ : ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((1 + κ * ‖y‖ ^ 2)⁻¹ • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) -
    (κ * ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 2) • (innerSL ℝ y).smulRight (innerSL ℝ y)

/-- The value of the central metric on two vectors. -/
theorem centralMetric_apply (κ : ℝ) (y u v : E) :
    centralMetric κ y u v = (1 + κ * ‖y‖ ^ 2)⁻¹ * ⟪u, v⟫ -
      κ * ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 2 * (⟪y, u⟫ * ⟪y, v⟫) := by
  rfl

/-- The central metric is symmetric. -/
theorem centralMetric_symm (κ : ℝ) (y u v : E) :
    centralMetric κ y u v = centralMetric κ y v u := by
  rw [centralMetric_apply, centralMetric_apply, real_inner_comm u v]
  ring

/-- The central metric is positive definite where `1 + κ ‖y‖² > 0`. -/
theorem centralMetric_pos {κ : ℝ} {y : E} (hy : 0 < 1 + κ * ‖y‖ ^ 2) {u : E} (hu : u ≠ 0) :
    0 < centralMetric κ y u u := by
  rw [centralMetric_apply, real_inner_self_eq_norm_sq]
  have hu' : 0 < ‖u‖ ^ 2 := by positivity
  have hcs : ⟪y, u⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖u‖ ^ 2 := by
    have := abs_real_inner_le_norm y u
    calc ⟪y, u⟫ ^ 2 = |⟪y, u⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖y‖ * ‖u‖) ^ 2 := by gcongr
      _ = ‖y‖ ^ 2 * ‖u‖ ^ 2 := by ring
  have hr : 0 < (1 + κ * ‖y‖ ^ 2)⁻¹ := inv_pos.2 hy
  have key : (1 + κ * ‖y‖ ^ 2)⁻¹ * ‖u‖ ^ 2 - κ * ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 2 * (⟪y, u⟫ * ⟪y, u⟫) =
      ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 2 * ((1 + κ * ‖y‖ ^ 2) * ‖u‖ ^ 2 - κ * ⟪y, u⟫ ^ 2) := by
    field_simp
  rw [key]
  refine mul_pos (by positivity) ?_
  by_cases hκ : 0 ≤ κ
  · nlinarith [mul_le_mul_of_nonneg_left hcs hκ]
  · push Not at hκ
    nlinarith [sq_nonneg ⟪y, u⟫, mul_pos hy hu']

/-- A smooth function times a smooth map into a normed space is smooth. -/
theorem contDiffAt_smul_aux {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {c : V → ℝ} {B : V → G} {y : V}
    (hc : ContDiffAt ℝ ∞ c y) (hB : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (fun z => c z • B z) y :=
  hc.smul hB

/-- The central metric is smooth where `1 + κ ‖y‖² ≠ 0`. -/
theorem contDiffAt_centralMetric {κ : ℝ} {y : E} (hy : 1 + κ * ‖y‖ ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (centralMetric κ) y := by
  have hs : ContDiff ℝ ∞ fun z : E => 1 + κ * ‖z‖ ^ 2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hr : ContDiffAt ℝ ∞ (fun z : E => (1 + κ * ‖z‖ ^ 2)⁻¹) y := hs.contDiffAt.inv hy
  have hI : ContDiff ℝ ∞ fun z : E => (innerSL ℝ z : E →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
  have hS : ContDiff ℝ ∞ fun z : E => (innerSL ℝ z : E →L[ℝ] ℝ).smulRight
      (innerSL ℝ z : E →L[ℝ] ℝ) :=
    hI.smulRight hI
  have h1 : ContDiffAt ℝ ∞ (fun z : E => ((1 + κ * ‖z‖ ^ 2)⁻¹ • innerSL ℝ :
      E →L[ℝ] E →L[ℝ] ℝ)) y :=
    contDiffAt_smul_aux (G := E →L[ℝ] E →L[ℝ] ℝ) hr contDiffAt_const
  exact h1.sub (contDiffAt_smul_aux (contDiffAt_const.mul (hr.pow 2)) hS.contDiffAt)

/-- The derivative of the central metric. -/
theorem fderiv_centralMetric_apply {κ : ℝ} {y : E} (hy : 1 + κ * ‖y‖ ^ 2 ≠ 0) (w a b : E) :
    fderiv ℝ (centralMetric κ) y w a b =
      -(2 * κ * ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 2 * ⟪y, w⟫ * ⟪a, b⟫) +
        4 * κ ^ 2 * ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 3 * ⟪y, w⟫ * ⟪y, a⟫ * ⟪y, b⟫ -
        κ * ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 2 * (⟪w, a⟫ * ⟪y, b⟫ + ⟪y, a⟫ * ⟪w, b⟫) := by
  have hd : DifferentiableAt ℝ (centralMetric κ) y :=
    (contDiffAt_centralMetric hy).differentiableAt (by simp)
  rw [← fderiv_bilin_apply hd]
  have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hs : HasFDerivAt (fun z : E => 1 + κ * ‖z‖ ^ 2) (κ • 2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
    (hn.const_mul κ).const_add 1
  have hr := (hasDerivAt_inv hy).comp_hasFDerivAt y hs
  have hp : HasFDerivAt (fun z : E => ⟪z, a⟫) (innerSL ℝ a : E →L[ℝ] ℝ) y := by
    have := (innerSL ℝ a : E →L[ℝ] ℝ).hasFDerivAt (x := y)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    exact real_inner_comm _ _
  have hq : HasFDerivAt (fun z : E => ⟪z, b⟫) (innerSL ℝ b : E →L[ℝ] ℝ) y := by
    have := (innerSL ℝ b : E →L[ℝ] ℝ).hasFDerivAt (x := y)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    exact real_inner_comm _ _
  have hF := (hr.mul_const ⟪a, b⟫).sub (((hr.pow 2).const_mul κ).mul (hp.mul hq))
  have hF' : HasFDerivAt (fun z => centralMetric κ z a b) _ y := hF
  rw [hF'.fderiv]
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply,
    Pi.mul_apply]
  rw [real_inner_comm b w, real_inner_comm a w, ← inv_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  generalize (1 + κ * ‖y‖ ^ 2)⁻¹ = r
  ring

/-- A positive definite bilinear form on a finite-dimensional space is invertible, as a map to
the dual. -/
theorem isInvertible_of_pos [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ u, u ≠ 0 → 0 < B u u) : B.IsInvertible := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra h
    have h1 := hB u h
    have h2 : B u u = 0 := by
      have : B u = 0 := hu
      rw [this]
      rfl
    exact h1.ne' h2
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    have e : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
  let e := LinearEquiv.ofBijective (B : E →ₗ[ℝ] E →L[ℝ] ℝ) ⟨hinj, hsurj⟩
  exact ⟨e.toContinuousLinearEquiv, by ext u v; rfl⟩

/-- For a positive definite symmetric bilinear form the Gram determinant of two linearly
independent vectors is positive. -/
theorem gram_pos (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u)
    (hB : ∀ u, u ≠ 0 → 0 < B u u) {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    0 < B u u * B v v - B u v ^ 2 := by
  have hv : v ≠ 0 := by
    have := huv.ne_zero 1
    simpa using this
  have hvv := hB v hv
  have hw : B v v • u - B u v • v ≠ 0 := by
    intro h0
    have := LinearIndependent.pair_iff.1 huv (B v v) (-(B u v))
      (by rw [neg_smul, ← sub_eq_add_neg]; exact h0)
    exact hvv.ne' this.1
  have h1 := hB _ hw
  have h2 : B (B v v • u - B u v • v) (B v v • u - B u v • v) =
      B v v * (B u u * B v v - B u v ^ 2) := by
    simp only [map_sub, map_smul, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hs v u]
    ring
  rw [h2] at h1
  exact (mul_pos_iff_of_pos_left hvv).1 h1

variable [FiniteDimensional ℝ E]

/-- The Christoffel symbols of the metric of constant curvature in central coordinates. -/
theorem christoffel_centralMetric {κ : ℝ} {y : E} (hy : 0 < 1 + κ * ‖y‖ ^ 2) (u v : E) :
    christoffel (centralMetric κ) y u v =
      -(κ * (1 + κ * ‖y‖ ^ 2)⁻¹) • (⟪y, u⟫ • v + ⟪y, v⟫ • u) := by
  refine christoffel_eq_of_compatible (g := centralMetric κ) (centralMetric_symm κ)
    (isInvertible_of_pos _ fun u hu => centralMetric_pos hy hu)
    (Γ := fun u v => -(κ * (1 + κ * ‖y‖ ^ 2)⁻¹) • (⟪y, u⟫ • v + ⟪y, v⟫ • u))
    (fun u v => congrArg _ (add_comm _ _)) ?_ u v
  intro w u v
  rw [fderiv_centralMetric_apply hy.ne', centralMetric_apply, centralMetric_apply]
  simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, RCLike.conj_to_real, neg_smul]
  rw [real_inner_comm w u, real_inner_comm v u]
  generalize (1 + κ * ‖y‖ ^ 2)⁻¹ = r
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The domain of the central coordinates is open. -/
theorem isOpen_centralDomain (κ : ℝ) : IsOpen {y : E | 0 < 1 + κ * ‖y‖ ^ 2} :=
  isOpen_lt continuous_const (by fun_prop)

omit [FiniteDimensional ℝ E] in
/-- The derivative of the Christoffel symbols of the metric of constant curvature. -/
theorem fderiv_centralChristoffel {κ : ℝ} {y : E} (hy : 1 + κ * ‖y‖ ^ 2 ≠ 0) (a b c : E) :
    fderiv ℝ (fun z : E => -(κ * (1 + κ * ‖z‖ ^ 2)⁻¹) • (⟪z, a⟫ • b + ⟪z, b⟫ • a)) y c =
      (2 * κ ^ 2 * ((1 + κ * ‖y‖ ^ 2)⁻¹) ^ 2 * ⟪y, c⟫) • (⟪y, a⟫ • b + ⟪y, b⟫ • a) -
        (κ * (1 + κ * ‖y‖ ^ 2)⁻¹) • (⟪c, a⟫ • b + ⟪c, b⟫ • a) := by
  have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hs : HasFDerivAt (fun z : E => 1 + κ * ‖z‖ ^ 2) (κ • 2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
    (hn.const_mul κ).const_add 1
  have hr := (hasDerivAt_inv hy).comp_hasFDerivAt y hs
  have hp : ∀ a : E, HasFDerivAt (fun z : E => ⟪z, a⟫) (innerSL ℝ a : E →L[ℝ] ℝ) y := fun a => by
    have := (innerSL ℝ a : E →L[ℝ] ℝ).hasFDerivAt (x := y)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    exact real_inner_comm _ _
  have h1 := ((hr.const_mul κ).neg).smul (((hp a).smul_const b).add ((hp b).smul_const a))
  have h1' : HasFDerivAt (fun z : E => -(κ * (1 + κ * ‖z‖ ^ 2)⁻¹) • (⟪z, a⟫ • b + ⟪z, b⟫ • a))
      _ y := h1
  rw [h1'.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    innerSL_apply_apply, smul_eq_mul, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_neg, Pi.neg_apply]
  rw [real_inner_comm a c, real_inner_comm b c, ← inv_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  generalize (1 + κ * ‖y‖ ^ 2)⁻¹ = r
  module

/-- The curvature tensor of the metric of constant curvature `κ` in central coordinates:
`R(u, v) w = κ (g(v, w) u − g(u, w) v)`. -/
theorem curvature_centralMetric {κ : ℝ} {y : E} (hy : 0 < 1 + κ * ‖y‖ ^ 2) (u v w : E) :
    curvature (centralMetric κ) y u v w =
      κ • (centralMetric κ y v w • u - centralMetric κ y u w • v) := by
  have hev : ∀ a b : E, (fun z => christoffel (centralMetric κ) z a b) =ᶠ[𝓝 y]
      fun z => -(κ * (1 + κ * ‖z‖ ^ 2)⁻¹) • (⟪z, a⟫ • b + ⟪z, b⟫ • a) := fun a b => by
    filter_upwards [(isOpen_centralDomain κ).mem_nhds hy] with z hz
    exact christoffel_centralMetric hz a b
  unfold curvature
  rw [(hev v w).fderiv_eq, (hev u w).fderiv_eq, fderiv_centralChristoffel hy.ne',
    fderiv_centralChristoffel hy.ne']
  simp only [christoffel_centralMetric hy, centralMetric_apply]
  simp only [inner_neg_right, inner_smul_right, inner_add_right, neg_smul]
  rw [real_inner_comm u v, real_inner_comm w v, real_inner_comm w u]
  generalize (1 + κ * ‖y‖ ^ 2)⁻¹ = r
  module

/-- The sectional curvatures of the metric of constant curvature `κ` in central coordinates are
all equal to `κ`. -/
theorem sectionalCurvature_centralMetric {κ : ℝ} {y : E} (hy : 0 < 1 + κ * ‖y‖ ^ 2) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) : sectionalCurvature (centralMetric κ) y u v = κ := by
  have hg := gram_pos (centralMetric κ y) (centralMetric_symm κ y)
    (fun u hu => centralMetric_pos hy hu) huv
  unfold sectionalCurvature
  rw [curvature_centralMetric hy, map_smul, map_sub, map_smul, map_smul]
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [centralMetric_symm κ y v u]
  rw [div_eq_iff hg.ne']
  ring

section CentralParam

omit [FiniteDimensional ℝ E]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- The central parametrisation `y ↦ (e + ι y) / √(1 + κ ‖y‖²)` of a quadric: the point of the
quadric on the line through the origin and the point `e + ι y` of an affine hyperplane. -/
noncomputable def centralParam (κ : ℝ) (e : V) (ι : E →L[ℝ] V) (y : E) : V :=
  (√(1 + κ * ‖y‖ ^ 2))⁻¹ • (e + ι y)

/-- The derivative of the central parametrisation. -/
theorem hasFDerivAt_centralParam {κ : ℝ} (e : V) (ι : E →L[ℝ] V) {y : E}
    (hy : 0 < 1 + κ * ‖y‖ ^ 2) :
    HasFDerivAt (centralParam κ e ι)
      ((√(1 + κ * ‖y‖ ^ 2))⁻¹ • ι +
        ((-(κ * (√(1 + κ * ‖y‖ ^ 2))⁻¹ ^ 3)) • (innerSL ℝ y : E →L[ℝ] ℝ)).smulRight
          (e + ι y)) y := by
  have hn : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hs : HasFDerivAt (fun z : E => 1 + κ * ‖z‖ ^ 2) (κ • 2 • (innerSL ℝ y : E →L[ℝ] ℝ)) y :=
    (hn.const_mul κ).const_add 1
  have hsq := (Real.hasDerivAt_sqrt hy.ne').comp_hasFDerivAt y hs
  have hsq0 : √(1 + κ * ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hr := (hasDerivAt_inv hsq0).comp_hasFDerivAt y hsq
  have hA : HasFDerivAt (fun z : E => e + ι z) ι y := ι.hasFDerivAt.const_add e
  have h := hr.smul hA
  refine h.congr_fderiv ?_
  ext u
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, Function.comp_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : √(1 + κ * ‖y‖ ^ 2) ^ 2 = 1 + κ * ‖y‖ ^ 2 := Real.sq_sqrt hy.le
  congr 2
  have h3 : (2 * ⇑((innerSL ℝ) y : E →L[ℝ] ℝ)) u = 2 * ⟪y, u⟫ := rfl
  rw [h3]
  generalize √(1 + κ * ‖y‖ ^ 2) = s at hsq0
  field_simp

/-- The pull-back under the central parametrisation `y ↦ (e + ι y) / √(1 + κ ‖y‖²)` of a bilinear
form `B` is the central metric of curvature `κ`, when `B` is the inner product on the image of
`ι`, the vector `e` is orthogonal to that image for `B`, and `B(e, e) = κ` with `κ² = 1`. -/
theorem pullback_centralParam {κ : ℝ} (B : V →L[ℝ] V →L[ℝ] ℝ) (e : V) (ι : E →L[ℝ] V)
    (hι : ∀ u v, B (ι u) (ι v) = ⟪u, v⟫) (h1 : ∀ u, B (ι u) e = 0) (h2 : ∀ u, B e (ι u) = 0)
    (he : B e e = κ) (hκ : κ * κ = 1) {y : E} (hy : 0 < 1 + κ * ‖y‖ ^ 2) (u v : E) :
    B (fderiv ℝ (centralParam κ e ι) y u) (fderiv ℝ (centralParam κ e ι) y v) =
      centralMetric κ y u v := by
  rw [(hasFDerivAt_centralParam e ι hy).fderiv, centralMetric_apply]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, map_add, map_smul,
    hι, h1, h2, he, mul_zero, add_zero, zero_add]
  have hs : (√(1 + κ * ‖y‖ ^ 2))⁻¹ ^ 2 = (1 + κ * ‖y‖ ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hy.le]
  have hsN : (√(1 + κ * ‖y‖ ^ 2))⁻¹ ^ 2 * (1 + κ * ‖y‖ ^ 2) = 1 := by
    rw [hs]
    exact inv_mul_cancel₀ hy.ne'
  rw [real_inner_comm y u, real_inner_self_eq_norm_sq, ← hs]
  generalize (√(1 + κ * ‖y‖ ^ 2))⁻¹ = s at hsN
  generalize ‖y‖ ^ 2 = N at hsN
  linear_combination (s ^ 4 * ⟪y, u⟫ * ⟪y, v⟫ * κ ^ 3) * hsN +
    (s ^ 4 * ⟪y, u⟫ * ⟪y, v⟫ * (κ - κ ^ 2 * s ^ 2 * N)) * hκ


end CentralParam

end Riemannian
