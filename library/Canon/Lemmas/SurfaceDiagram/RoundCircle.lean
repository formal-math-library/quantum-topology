/-
Round circles of the half-plane and of its open subsets: parametrisations, plane coordinates,
the slide isotopy and the circle about a missing point, stated without the notions of smooth
multicurves.
-/
import Canon.Lemmas.SurfaceDiagram.PuncturedPlane
import Canon.Lemmas.SurfaceDiagram.Circle
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Lemmas.Surface.Curve
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Round circles of the half-plane

The round circles `Skein.SurfaceDiagram.Circle.circle a` of radius `1` about `(2, a)` in the
closed half-plane `EuclideanHalfSpace 2`, in its open subsets and in the half-plane without the
point `(2, 0)`, and the round circles of any radius about that point.  Every statement is spelled
out with parametrisations, plane coordinates and diffeomorphisms of `ℝ × EuclideanHalfSpace 2`:
the file does not import the notions of `Canon.Surface.SmoothMulticurve`, whose examples and
non-examples are these statements.

## Main results

* `Skein.SurfaceDiagram.exists_param_round`: the round circle of radius `r` about `(p, a)`, for
  `0 < r < p`, is the image of a smooth closed curve of period `1` with nowhere vanishing
  velocity, injective modulo the integers, in the interior of the half-plane.
* `Skein.SurfaceDiagram.exists_param_circle`, `Skein.SurfaceDiagram.exists_param_preimage`,
  `Skein.SurfaceDiagram.exists_param_preimage_circle`: so is a round circle of radius `1`, in
  the half-plane and in each open subset that contains the circle.
* `Skein.SurfaceDiagram.exists_param_tangent_circle`: so is the circle that touches the
  boundary, but for the interior.
* `Skein.SurfaceDiagram.exists_chart_circle`,
  `Skein.SurfaceDiagram.PuncturedPlane.exists_chart_preimage_circle_three`: a round circle is the
  unit circle of smooth plane coordinates whose image contains the closed unit disc.
* `Skein.SurfaceDiagram.exists_isotopy_circle`: the translations along the boundary carry one
  round circle onto another.
* `Skein.SurfaceDiagram.boundsDisk_symm_image_sphere`,
  `Skein.SurfaceDiagram.not_exists_chart_preimage_circle`: the unit circle of plane coordinates
  whose image contains the closed unit disc bounds a disc, so the circle about a missing point is
  not of this form.
* `Skein.SurfaceDiagram.PuncturedPlane.exists_chart_core`: the circle about the puncture is the
  unit circle of smooth plane coordinates whose image contains the unit circle only.
* `Skein.SurfaceDiagram.PuncturedPlane.exists_param_round`,
  `Skein.SurfaceDiagram.PuncturedPlane.not_exists_chart_round`: each round circle about the
  puncture, of radius less than `2`, is the image of such a smooth closed curve of the punctured
  half-plane, and it is not the unit circle of plane coordinates whose image contains the closed
  unit disc.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram

/-! ### Smooth curves of the half-plane -/

/-- A curve of the half-plane that is smooth as a curve of the plane is a smooth curve of the
half-plane. -/
theorem contMDiff_curve_halfSpace {γ : ℝ → EuclideanHalfSpace 2}
    (h : ContDiff ℝ ∞ fun t => (γ t).1) : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := by
  refine ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp_contMDiff h.contMDiff
    fun t => ?_).congr fun t => ?_
  · exact ⟨γ t, rfl⟩
  · exact ((𝓡∂ 2).left_inv (γ t)).symm

/-- A real function on a surface whose derivative along a curve is known compares the values of
the derivative of the curve: two tangent vectors of the line with the same image have the same
product with the derivative of the function along the curve. -/
theorem mul_eq_mul_of_mfderiv_curve_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) {g : M → ℝ}
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) g (γ t)) {c : ℝ → ℝ} {c' : ℝ}
    (hc : ∀ s, g (γ s) = c s) (hd : HasDerivAt c c' t) {v w : ℝ}
    (hvw : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t v = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t w) :
    v * c' = w * c' := by
  have hgc : g ∘ γ = c := funext hc
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ γ) t
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c') := by
    rw [hgc]
    exact hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ γ) t
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) :=
    hg.hasMFDerivAt.comp t hγ.hasMFDerivAt
  have h3 := hasMFDerivAt_unique h1 h2
  have hv : v * c' = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t v) :=
    DFunLike.congr_fun h3 v
  have hw : w * c' = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t w) :=
    DFunLike.congr_fun h3 w
  rw [hv, hw, hvw]

/-! ### The parametrisation of a round circle -/

/-- The point of parameter `t` of the round circle of radius `r` about the point `(p, a)` of the
half-plane, for `0 < r ≤ p`: the point `(p + r cos 2πt, a + r sin 2πt)`. -/
def roundParam (p a r : ℝ) (hr : 0 < r) (hp : r ≤ p) (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[p + r * Real.cos (2 * Real.pi * t), a + r * Real.sin (2 * Real.pi * t)], by
    have h := Real.neg_one_le_cos (2 * Real.pi * t)
    simp only [Matrix.cons_val_zero]
    nlinarith⟩

variable (p a r : ℝ) (hr : 0 < r) (hp : r ≤ p)

/-- The point of the plane under the point of parameter `t` of the round circle. -/
theorem roundParam_val (t : ℝ) :
    (roundParam p a r hr hp t).1 =
      !₂[p + r * Real.cos (2 * Real.pi * t), a + r * Real.sin (2 * Real.pi * t)] :=
  rfl

/-- The parametrisation of the round circle is a smooth curve of the half-plane. -/
theorem contMDiff_roundParam : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (roundParam p a r hr hp) := by
  refine contMDiff_curve_halfSpace ?_
  simp only [roundParam_val]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  · exact contDiff_const.add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- The parametrisation of the round circle has period `1`. -/
theorem roundParam_add_one (t : ℝ) :
    roundParam p a r hr hp (t + 1) = roundParam p a r hr hp t := by
  apply Subtype.ext
  rw [roundParam_val, roundParam_val, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- The velocity of the parametrisation of the round circle vanishes nowhere: its derivative as
a curve of the half-plane is injective. -/
theorem injective_mfderiv_roundParam (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (roundParam p a r hr hp) t) := by
  intro (v : ℝ) (w : ℝ) hvw
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (roundParam p a r hr hp) t :=
    (contMDiff_roundParam p a r hr hp).mdifferentiableAt (by simp)
  have hg : ∀ i : Fin 2, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => x.1 i :=
    fun i => (EuclideanSpace.proj i).contDiff.contMDiff.comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 2))
  have h : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h0 := mul_eq_mul_of_mfderiv_curve_eq hγ ((hg 0).mdifferentiableAt (by simp))
    (c := fun s => p + r * Real.cos (2 * Real.pi * s)) (fun s => rfl)
    ((((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h).const_mul r).const_add p) hvw
  have h1 := mul_eq_mul_of_mfderiv_curve_eq hγ ((hg 1).mdifferentiableAt (by simp))
    (c := fun s => a + r * Real.sin (2 * Real.pi * s)) (fun s => rfl)
    ((((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t h).const_mul r).const_add a) hvw
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hpos : 2 * Real.pi * r ≠ 0 := (mul_pos Real.two_pi_pos hr).ne'
  have e0 : (v - w) * Real.sin (2 * Real.pi * t) = 0 := by
    have : 2 * Real.pi * r * ((v - w) * Real.sin (2 * Real.pi * t)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpos
  have e1 : (v - w) * Real.cos (2 * Real.pi * t) = 0 := by
    have : 2 * Real.pi * r * ((v - w) * Real.cos (2 * Real.pi * t)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hpos
  have e2 : (v - w) ^ 2 = 0 := by
    have : (v - w) ^ 2 = ((v - w) * Real.sin (2 * Real.pi * t)) ^ 2 +
        ((v - w) * Real.cos (2 * Real.pi * t)) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hsc, mul_one]
    rw [this, e0, e1]
    ring
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 e2)

/-- Two parameters with the same point of the round circle differ by an integer. -/
theorem exists_int_of_roundParam_eq {t t' : ℝ}
    (h : roundParam p a r hr hp t = roundParam p a r hr hp t') : ∃ k : ℤ, t' = t + k := by
  have h' := congrArg Subtype.val h
  rw [roundParam_val, roundParam_val] at h'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
      exact mul_left_cancel₀ hr.ne' (add_left_cancel h0)
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
      exact mul_left_cancel₀ hr.ne' (add_left_cancel h1)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  refine ⟨-m, ?_⟩
  have hpi := Real.pi_pos
  have h2 : 2 * Real.pi * (t' - (t + ((-m : ℤ) : ℝ))) = 0 := by
    push_cast
    linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
  linarith

/-- The parametrisation covers exactly the round circle of radius `r` about `(p, a)`. -/
theorem range_roundParam :
    Set.range (roundParam p a r hr hp) =
      {x : EuclideanHalfSpace 2 | (x.1 0 - p) ^ 2 + (x.1 1 - a) ^ 2 = r ^ 2} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    show (p + r * Real.cos (2 * Real.pi * t) - p) ^ 2 +
      (a + r * Real.sin (2 * Real.pi * t) - a) ^ 2 = r ^ 2
    rw [add_sub_cancel_left, add_sub_cancel_left, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one]
  · intro hx
    have hx' : (x.1 0 - p) ^ 2 + (x.1 1 - a) ^ 2 = r ^ 2 := hx
    have hz : ‖(⟨(x.1 0 - p) / r, (x.1 1 - a) / r⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only
      rw [div_pow, div_pow, ← add_div, hx', div_self (pow_ne_zero 2 hr.ne'), Real.sqrt_one]
    have hre := Complex.norm_mul_cos_arg (⟨(x.1 0 - p) / r, (x.1 1 - a) / r⟩ : ℂ)
    have him := Complex.norm_mul_sin_arg (⟨(x.1 0 - p) / r, (x.1 1 - a) / r⟩ : ℂ)
    rw [hz, one_mul] at hre him
    refine ⟨Complex.arg ⟨(x.1 0 - p) / r, (x.1 1 - a) / r⟩ / (2 * Real.pi), Subtype.ext ?_⟩
    rw [roundParam_val, mul_div_cancel₀ _ Real.two_pi_pos.ne', hre, him,
      mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
    show (!₂[p + (x.1 0 - p), a + (x.1 1 - a)] : EuclideanSpace ℝ (Fin 2)) = x.1
    ext i
    fin_cases i <;> simp

variable {p a r}

/-- The round circle of radius `r` about the point `(p, a)` of the half-plane, for `0 < r < p`,
is the image of a smooth closed curve of period `1` with nowhere vanishing velocity, injective
modulo the integers, in the interior of the half-plane. -/
theorem exists_param_round (hr : 0 < r) (hp : r < p) (a : ℝ) :
    ∃ γ : ℝ → EuclideanHalfSpace 2, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧
      Set.range γ =
        {x : EuclideanHalfSpace 2 | (x.1 0 - p) ^ 2 + (x.1 1 - a) ^ 2 = r ^ 2} := by
  refine ⟨roundParam p a r hr hp.le, contMDiff_roundParam p a r hr hp.le,
    roundParam_add_one p a r hr hp.le, injective_mfderiv_roundParam p a r hr hp.le,
    fun t t' h => exists_int_of_roundParam_eq p a r hr hp.le h, fun t => ?_,
    range_roundParam p a r hr hp.le⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfSpace_iff,
    roundParam_val]
  have h := Real.neg_one_le_cos (2 * Real.pi * t)
  simp only [Matrix.cons_val_zero]
  intro h0
  nlinarith

/-- Each round circle `Circle.circle a` of the half-plane is the image of a smooth
closed curve of period `1` with nowhere vanishing velocity, injective modulo the integers, in the
interior of the half-plane. -/
theorem exists_param_circle (a : ℝ) :
    ∃ γ : ℝ → EuclideanHalfSpace 2, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧ Set.range γ = Circle.circle a := by
  have h := exists_param_round one_pos one_lt_two a
  rw [one_pow] at h
  exact h

/-- The round circle of radius `1` about `(1, 0)`, which touches the boundary at the
origin, has such a parametrisation too; only the interior clause fails. -/
theorem exists_param_tangent_circle :
    ∃ γ : ℝ → EuclideanHalfSpace 2, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      Set.range γ = {x : EuclideanHalfSpace 2 | (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1} := by
  refine ⟨roundParam 1 0 1 one_pos le_rfl, contMDiff_roundParam 1 0 1 one_pos le_rfl,
    roundParam_add_one 1 0 1 one_pos le_rfl, injective_mfderiv_roundParam 1 0 1 one_pos le_rfl,
    fun t t' h => exists_int_of_roundParam_eq 1 0 1 one_pos le_rfl h, ?_⟩
  rw [range_roundParam]
  ext x
  show (x.1 0 - 1) ^ 2 + (x.1 1 - 0) ^ 2 = 1 ^ 2 ↔ (x.1 0 - 1) ^ 2 + x.1 1 ^ 2 = 1
  rw [sub_zero, one_pow]

/-- The image of a smooth closed curve of the half-plane of period `1` with nowhere vanishing
velocity, injective modulo the integers and in the interior, is the image of such a curve of each
open subset of the half-plane that contains it. -/
theorem exists_param_preimage {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)}
    {C : Set (EuclideanHalfSpace 2)}
    (hC : ∃ γ : ℝ → EuclideanHalfSpace 2, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧
      (∀ t, γ (t + 1) = γ t) ∧ (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧ Set.range γ = C)
    (hU : C ⊆ (U : Set (EuclideanHalfSpace 2))) :
    ∃ γ : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧ Set.range γ = Subtype.val ⁻¹' C := by
  obtain ⟨γ, hsm, hper, himm, hinj, hint, hr⟩ := hC
  have hmem : ∀ t, γ t ∈ U := fun t => hU (hr ▸ Set.mem_range_self t)
  have hsmU : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => (⟨γ t, hmem t⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff U _).1 hsm
  refine ⟨fun t => ⟨γ t, hmem t⟩, hsmU, fun t => Subtype.ext (hper t), fun t => ?_,
    fun t t' h => hinj t t' (congrArg Subtype.val h), fun t => hint t, ?_⟩
  · intro v w hvw
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (⟨γ t, hmem t⟩ : U)) t :=
      hsmU.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → EuclideanHalfSpace 2)
        ⟨γ t, hmem t⟩ := (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Subtype.val ∘ fun t => (⟨γ t, hmem t⟩ : U)) t =
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → EuclideanHalfSpace 2) ⟨γ t, hmem t⟩).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (⟨γ t, hmem t⟩ : U)) t) :=
      mfderiv_comp t h2 h1
    apply himm t
    change mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Subtype.val ∘ fun t => (⟨γ t, hmem t⟩ : U)) t v =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (Subtype.val ∘ fun t => (⟨γ t, hmem t⟩ : U)) t w
    rw [h3]
    exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : U → EuclideanHalfSpace 2)
      ⟨γ t, hmem t⟩) hvw
  · ext x
    rw [Set.mem_preimage, ← hr]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, Subtype.ext ht⟩

/-- A round circle is the image of a smooth closed curve of period `1` with nowhere
vanishing velocity, injective modulo the integers, in the interior of each open subset of the
half-plane that contains it. -/
theorem exists_param_preimage_circle {U : TopologicalSpace.Opens (EuclideanHalfSpace 2)} {a : ℝ}
    (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2))) :
    ∃ γ : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧ Set.range γ = Subtype.val ⁻¹' Circle.circle a :=
  exists_param_preimage (exists_param_circle a) hU

/-! ### Plane coordinates about a round circle of the half-plane -/

/-- Each round circle of the half-plane is the unit circle of smooth plane coordinates
whose image contains the closed unit disc. -/
theorem exists_chart_circle (a : ℝ) :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
      Metric.closedBall 0 1 ⊆ e.target ∧ Circle.circle a = e.symm '' Metric.sphere 0 1 := by
  set ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    (swapSub 2 a).toOpenPartialHomeomorphOfImageEq _ isOpen_setOf_zero_lt_apply_zero _ rfl with hψ
  have hpos : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < y 1 + 2 := by
    intro y hy
    have h1 : ‖y 1‖ ≤ ‖y‖ := PiLp.norm_apply_le y 1
    have h2 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    have h3 := (abs_le.1 (h1.trans h2)).1
    linarith
  have hsymm : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((halfPlaneChart ψ fun _ hx => hx).symm y).1 = !₂[y 1 + 2, y 0 + a] := fun y hy =>
    coe_symm_of_nonneg (y := (swapSub 2 a).symm y) (hpos y hy).le
  refine ⟨halfPlaneChart ψ fun _ hx => hx,
    contMDiffOn_halfPlaneChart _ _ (contDiff_swapSub 2 a).contDiffOn,
    contMDiffOn_halfPlaneChart_symm _ _ (contDiff_swapSub_symm 2 a).contDiffOn, ?_, ?_⟩
  · intro y hy
    exact ⟨(swapSub 2 a).symm y, hpos y hy, (swapSub 2 a).apply_symm_apply y⟩
  · ext x
    constructor
    · intro hx
      have hx' := Circle.mem_circle_iff.1 hx
      have hxs : x ∈ (halfPlaneChart ψ fun _ hx => hx).source := by
        have := Circle.one_le_of_mem_circle hx
        change 0 < x.1 0
        linarith
      refine ⟨halfPlaneChart ψ (fun _ hx => hx) x, ?_,
        (halfPlaneChart ψ fun _ hx => hx).left_inv hxs⟩
      rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
      change ∑ i, (!₂[x.1 1 - a, x.1 0 - 2] : EuclideanSpace ℝ (Fin 2)) i ^ 2 = 1 ^ 2
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · rintro ⟨y, hy, rfl⟩
      have hy' : ∑ i, y i ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hy
        exact hy
      rw [Fin.sum_univ_two] at hy'
      rw [Circle.mem_circle_iff, hsymm y (Metric.sphere_subset_closedBall hy)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith

/-! ### The slide isotopy -/

/-- The translations along the boundary are an isotopy of the half-plane that carries
one round circle onto another. -/
theorem exists_isotopy_circle (a a' : ℝ) :
    ∃ Φ : (ℝ × EuclideanHalfSpace 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯
        (ℝ × EuclideanHalfSpace 2),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ p, Φ (0, p) = (0, p)) ∧
        (fun p => (Φ (1, p)).2) '' Circle.circle a = Circle.circle a' := by
  have hv : (!₂[0, a' - a] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by simp
  refine ⟨slide _ hv, fun x => rfl, fun p => ?_, ?_⟩
  · rw [slide_apply]
    exact Prod.ext rfl (Subtype.ext (by simp [slideMap]))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Circle.mem_circle_iff] at hx ⊢
      simp only [slide_apply, slideMap]
      simp
      linarith
    · intro hy
      rw [Circle.mem_circle_iff] at hy
      refine ⟨⟨y.1 - !₂[0, a' - a], by simpa using y.2⟩, ?_, ?_⟩
      · rw [Circle.mem_circle_iff]
        simp
        linarith
      · simp only [slide_apply, slideMap]
        exact Subtype.ext (by simp)

/-! ### The unit circle of plane coordinates bounds a disc -/

/-- The unit circle of plane coordinates whose image contains the closed unit disc
bounds a disc: the inverse of the coordinates embeds the closed unit disc.  No smoothness is
needed. -/
theorem boundsDisk_symm_image_sphere {F : Type*} [TopologicalSpace F]
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (hball : Metric.closedBall 0 1 ⊆ e.target) :
    Surface.BoundsDisk (e.symm '' Metric.sphere 0 1) := by
  set ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr with hι
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, ι z ∈ e.target := fun z => hball (by
    rw [mem_closedBall_zero_iff, ι.norm_map]
    exact mem_closedBall_zero_iff.1 z.2)
  have hg : Topology.IsEmbedding fun z : Metric.closedBall (0 : ℂ) 1 =>
      (⟨ι z, hmem z⟩ : e.target) :=
    (ι.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ hmem
  have hf : Topology.IsEmbedding fun z : Metric.closedBall (0 : ℂ) 1 => e.symm (ι z) :=
    e.symm.isOpenEmbedding_restrict.isEmbedding.comp hg
  refine ⟨fun z => e.symm (ι z), hf, ?_⟩
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨ι z, by rw [mem_sphere_zero_iff_norm, ι.norm_map]; exact hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx1 : ‖ι.symm x‖ = 1 := by rw [ι.symm.norm_map]; exact mem_sphere_zero_iff_norm.1 hx
    exact ⟨⟨ι.symm x, by rw [mem_closedBall_zero_iff, hx1]⟩, hx1, by simp⟩

/-! ### Round circles in an open subset of the half-plane -/

section OpenSubset

variable (U : TopologicalSpace.Opens (EuclideanHalfSpace 2)) (a : ℝ)

/-- The round circle about `(2, a)`, parametrised by the unit complex numbers, as a loop of an
open subset of the half-plane that contains it. -/
def circleLoop (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2))) : C(Circle, U) where
  toFun z := ⟨Circle.loop a z, hU (by
    rw [← Circle.range_loop]
    exact Set.mem_range_self z)⟩
  continuous_toFun := (Circle.loop a).continuous.subtype_mk _

variable {U a}

/-- The loop along the circle is an embedding of the circle into the open subset. -/
theorem isEmbedding_circleLoop (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2))) :
    Topology.IsEmbedding (circleLoop U a hU) := by
  have := PuncturedPlane.t2Space_halfSpace
  exact ((circleLoop U a hU).continuous.isClosedEmbedding fun _ _ h =>
    Circle.loop_injective a (congrArg Subtype.val h)).isEmbedding

/-- The loop along the circle covers exactly the circle. -/
theorem range_circleLoop (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2))) :
    Set.range (circleLoop U a hU) = Subtype.val ⁻¹' Circle.circle a := by
  ext x
  rw [Set.mem_preimage, ← Circle.range_loop]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩

variable (U a) in
/-- The complex number that points from the point `(2, a)` to a point of an open subset of the
half-plane that misses `(2, a)`. -/
def circleDirection (hU : ∀ x : U, x.1.1 0 = 2 → x.1.1 1 ≠ a) : C(U, {w : ℂ // w ≠ 0}) where
  toFun x := ⟨⟨x.1.1 0 - 2, x.1.1 1 - a⟩, fun h => by
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h0 h1
    exact hU x (by linarith) (by linarith)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h0 : Continuous fun x : U => x.1.1 0 - 2 := by fun_prop
    have h1 : Continuous fun x : U => x.1.1 1 - a := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1) :)

/-- The radial projection from the point `(2, a)` sends the loop along the circle about that
point to the identity of the circle. -/
theorem ofNonzero_circleDirection_circleLoop
    (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2)))
    (hU' : ∀ x : U, x.1.1 0 = 2 → x.1.1 1 ≠ a) (z : Circle) :
    Circle.ofNonzero (circleDirection U a hU' (circleLoop U a hU z)) = z := by
  have h : circleDirection U a hU' (circleLoop U a hU z) = Circle.toNonzero z := by
    apply Subtype.ext
    apply Complex.ext
    · show (Circle.loop a z).1 0 - 2 = (z : ℂ).re
      rw [Circle.loop_apply_val]
      simp
    · show (Circle.loop a z).1 1 - a = (z : ℂ).im
      rw [Circle.loop_apply_val]
      simp
  rw [h, Circle.ofNonzero_toNonzero]

/-- A round circle about a point that an open subset of the half-plane misses is not the
unit circle of plane coordinates of the open subset whose image contains the closed unit disc:
the circle is not contractible in the open subset. -/
theorem not_exists_chart_preimage_circle
    (hU : Circle.circle a ⊆ (U : Set (EuclideanHalfSpace 2)))
    (hU' : ∀ x : U, x.1.1 0 = 2 → x.1.1 1 ≠ a) :
    ¬ ∃ e : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin 2)),
      Metric.closedBall 0 1 ⊆ e.target ∧
        (Subtype.val ⁻¹' Circle.circle a : Set U) = e.symm '' Metric.sphere 0 1 := by
  rintro ⟨e, hball, hC⟩
  have hc := Surface.BoundsDisk.isContractibleCurve (boundsDisk_symm_image_sphere e hball)
  rw [← hC, ← range_circleLoop hU] at hc
  exact Surface.not_isContractibleCurve_of_retraction (circleLoop U a hU)
    (isEmbedding_circleLoop hU) (Circle.ofNonzero.comp (circleDirection U a hU'))
    (ofNonzero_circleDirection_circleLoop hU hU') hc

end OpenSubset

/-- A loop of the punctured plane `ℂ ∖ {0}` that stays in the open upper half-plane is
null-homotopic: the upper half-plane is convex. -/
theorem nullhomotopic_of_forall_im_pos (f : C(Circle, {w : ℂ // w ≠ 0}))
    (h : ∀ z, 0 < (f z).1.im) : f.Nullhomotopic := by
  have hY : ContractibleSpace {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
  set f' : C(Circle, {w : ℂ | 0 < w.im}) :=
    ⟨fun z => ⟨(f z).1, h z⟩, (continuous_subtype_val.comp f.continuous).subtype_mk _⟩ with hf'
  set ι : C({w : ℂ | 0 < w.im}, {w : ℂ // w ≠ 0}) :=
    ⟨fun w => ⟨w.1, fun h0 => by
      have hw : 0 < (w.1).im := w.2
      rw [h0, Complex.zero_im] at hw
      exact lt_irrefl 0 hw⟩, continuous_subtype_val.subtype_mk _⟩ with hι
  have hn := (Circle.nullhomotopic_of_contractibleSpace f').comp_right ι
  have e : ι.comp f' = f := by
    ext z
    rfl
  rwa [e] at hn

/-! ### The punctured half-plane -/

/-- A point of the plane is on the unit circle about the origin when the squares of its
coordinates add up to one. -/
theorem plane_mem_sphere_iff_sq_add_sq (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ y 0 ^ 2 + y 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg y) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow]

/-- The squares of the coordinates of a point of the closed unit disc of the plane add up to at
most one. -/
theorem plane_sq_add_sq_le_one_of_mem_closedBall {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff] at hy
  have h := pow_le_one₀ (n := 2) (norm_nonneg y) hy
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h

namespace PuncturedPlane

/-- A point of the punctured half-plane above `2` on the first axis is not at height `0`. -/
theorem apply_one_ne_zero (x : surface) (h0 : x.1.1 0 = 2) : x.1.1 1 ≠ 0 := fun h1 => x.2 (by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1)

/-- The smooth plane coordinates `(x, y) ↦ (y - b, x - 2)` of the punctured half-plane, defined
off the boundary: their image contains the points `(u, v)` with `0 < v + 2` other than the image
`(-b, 0)` of the puncture, and if it contains the unit circle then the unit circle is the round
circle `Circle.circle b`. -/
theorem exists_chart_swapSub (b : ℝ) :
    ∃ e : OpenPartialHomeomorph surface (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), 0 < y 1 + 2 → (y 1 = 0 → y 0 + b ≠ 0) → y ∈ e.target) ∧
      (Metric.sphere 0 1 ⊆ e.target →
        (Subtype.val ⁻¹' Circle.circle b : Set surface) = e.symm '' Metric.sphere 0 1) := by
  set ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    (swapSub 2 b).toOpenPartialHomeomorphOfImageEq _ isOpen_setOf_zero_lt_apply_zero _ rfl
  have hsrc : ψ.source ⊆ {x | 0 < x 0} := fun _ hx => hx
  have hEs : IsSmoothChart (𝓡 2) (halfPlaneChart ψ hsrc) :=
    isSmoothChart_halfPlaneChart ψ hsrc (contDiff_swapSub 2 b).contDiffOn
      (contDiff_swapSub_symm 2 b).contDiffOn
  have hne : Nonempty surface := ⟨loop 1⟩
  have hsm : IsSmoothChart (𝓡 2) ((halfPlaneChart ψ hsrc).subtypeRestr hne) :=
    hEs.subtypeRestr hne
  have hval : ∀ z : surface,
      ((halfPlaneChart ψ hsrc).subtypeRestr hne) z = swapSub 2 b z.1.1 := fun z => rfl
  have htar : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < y 1 + 2 → (y 1 = 0 → y 0 + b ≠ 0) →
      y ∈ ((halfPlaneChart ψ hsrc).subtypeRestr hne).target := by
    intro y hy0 hyc
    have hxs : (⟨!₂[y 1 + 2, y 0 + b], by simpa using hy0.le⟩ : EuclideanHalfSpace 2) ∈
        surface := by
      rw [mem_surface_iff]
      intro hc
      have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) hc
      have h1 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) hc
      simp only [centre, Matrix.cons_val_one, Matrix.cons_val_zero] at h0 h1
      exact hyc (by linarith) h1
    have hxE : (⟨!₂[y 1 + 2, y 0 + b], by simpa using hy0.le⟩ : EuclideanHalfSpace 2) ∈
        (halfPlaneChart ψ hsrc).source := by
      show (0 : ℝ) < (!₂[y 1 + 2, y 0 + b] : EuclideanSpace ℝ (Fin 2)) 0
      simp only [Matrix.cons_val_zero]
      exact hy0
    have hEx : halfPlaneChart ψ hsrc
        (⟨!₂[y 1 + 2, y 0 + b], by simpa using hy0.le⟩ : EuclideanHalfSpace 2) = y := by
      show swapSub 2 b (!₂[y 1 + 2, y 0 + b] : EuclideanSpace ℝ (Fin 2)) = y
      ext i
      fin_cases i <;> simp [swapSub]
    have h := (halfPlaneChart ψ hsrc).map_subtype_source hne (x := ⟨_, hxs⟩) hxE
    rwa [hEx] at h
  refine ⟨(halfPlaneChart ψ hsrc).subtypeRestr hne, hsm.1, hsm.2, htar, fun hsph => ?_⟩
  ext x
  constructor
  · intro hx
    have hx' : (x.1.1 0 - 2) ^ 2 + (x.1.1 1 - b) ^ 2 = 1 := hx
    have hxs : x ∈ ((halfPlaneChart ψ hsrc).subtypeRestr hne).source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      show (0 : ℝ) < x.1.1 0
      have h1 : x.1 ∈ Circle.circle b := hx
      have := Circle.one_le_of_mem_circle h1
      linarith
    refine ⟨((halfPlaneChart ψ hsrc).subtypeRestr hne) x, ?_,
      ((halfPlaneChart ψ hsrc).subtypeRestr hne).left_inv hxs⟩
    rw [hval, plane_mem_sphere_iff_sq_add_sq]
    show (x.1.1 1 - b) ^ 2 + (x.1.1 0 - 2) ^ 2 = 1
    linarith
  · rintro ⟨y, hy, rfl⟩
    have hr := ((halfPlaneChart ψ hsrc).subtypeRestr hne).right_inv (hsph hy)
    rw [hval] at hr
    have hy' := (plane_mem_sphere_iff_sq_add_sq y).1 hy
    have h0 : (((halfPlaneChart ψ hsrc).subtypeRestr hne).symm y).1.1 1 - b = y 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hr
    have h1 : (((halfPlaneChart ψ hsrc).subtypeRestr hne).symm y).1.1 0 - 2 = y 1 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hr
    show ((((halfPlaneChart ψ hsrc).subtypeRestr hne).symm y).1.1 0 - 2) ^ 2 +
      ((((halfPlaneChart ψ hsrc).subtypeRestr hne).symm y).1.1 1 - b) ^ 2 = 1
    rw [h0, h1]
    linarith

/-- The round circle `Circle.circle 3` of the punctured half-plane is the unit circle of
smooth plane coordinates whose image contains the closed unit disc. -/
theorem exists_chart_preimage_circle_three :
    ∃ e : OpenPartialHomeomorph surface (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
      Metric.closedBall 0 1 ⊆ e.target ∧
      (Subtype.val ⁻¹' Circle.circle 3 : Set surface) = e.symm '' Metric.sphere 0 1 := by
  obtain ⟨e, he, hes, htar, hC⟩ := exists_chart_swapSub 3
  have hball : Metric.closedBall 0 1 ⊆ e.target := by
    intro y hy
    have hy2 := plane_sq_add_sq_le_one_of_mem_closedBall hy
    refine htar y (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 + 1)]) fun _ => ne_of_gt ?_
    nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 + 1)]
  exact ⟨e, he, hes, hball, hC (Metric.sphere_subset_closedBall.trans hball)⟩

/-- The circle about the puncture is the unit circle of smooth plane coordinates of the
punctured half-plane whose image contains the unit circle, though not the unit disc. -/
theorem exists_chart_core :
    ∃ e : OpenPartialHomeomorph surface (EuclideanSpace ℝ (Fin 2)),
      ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source ∧ ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target ∧
      Metric.sphere 0 1 ⊆ e.target ∧
      (Subtype.val ⁻¹' Circle.circle 0 : Set surface) = e.symm '' Metric.sphere 0 1 := by
  obtain ⟨e, he, hes, htar, hC⟩ := exists_chart_swapSub 0
  have hsph : Metric.sphere 0 1 ⊆ e.target := by
    intro y hy
    have hy2 := (plane_mem_sphere_iff_sq_add_sq y).1 hy
    refine htar y (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 + 1)]) fun h1 h0 => ?_
    have h3 : y 0 = 0 := by linarith
    rw [h3, h1] at hy2
    norm_num at hy2
  exact ⟨e, he, hes, hsph, hC hsph⟩

/-! ### Round circles about the puncture -/

section RoundLoop

variable (r : ℝ) (hr : 0 < r) (hr2 : r ≤ 2)

/-- The parametrisation by the unit complex numbers of the round circle of radius `r` about the
puncture, for `0 < r ≤ 2`, as a loop of the punctured half-plane: the unit complex number `z`
goes to the point `(2, 0) + r z`. -/
def roundLoop : C(Circle, surface) where
  toFun z := ⟨⟨!₂[2 + r * (z : ℂ).re, r * (z : ℂ).im], by
      have h1 := Complex.abs_re_le_norm (z : ℂ)
      rw [Circle.norm_coe] at h1
      have h2 := (abs_le.1 h1).1
      simp only [Matrix.cons_val_zero]
      nlinarith⟩, by
    rw [mem_surface_iff]
    intro hc
    have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) hc
    have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) hc
    simp only [centre, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hre : (z : ℂ).re = 0 :=
      (mul_eq_zero.1 (by linarith : r * (z : ℂ).re = 0)).resolve_left hr.ne'
    have him : (z : ℂ).im = 0 := (mul_eq_zero.1 h1).resolve_left hr.ne'
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply, hre, him] at hn
    norm_num at hn⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

/-- The point of the round circle of radius `r` about the puncture with parameter `z`. -/
theorem roundLoop_apply_val (z : Circle) :
    (roundLoop r hr hr2 z).1.1 = !₂[2 + r * (z : ℂ).re, r * (z : ℂ).im] :=
  rfl

/-- The loop along the round circle of radius `r` about the puncture is an embedding of the
circle. -/
theorem isEmbedding_roundLoop : Topology.IsEmbedding (roundLoop r hr hr2) := by
  refine ((roundLoop r hr hr2).continuous.isClosedEmbedding fun z w hzw => ?_).isEmbedding
  have h := congrArg (fun x : surface => x.1.1) hzw
  simp only [roundLoop_apply_val] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hr.ne' (add_left_cancel h0))
    (mul_left_cancel₀ hr.ne' h1))

/-- The loop covers exactly the round circle of radius `r` about the puncture. -/
theorem range_roundLoop :
    Set.range (roundLoop r hr hr2) =
      {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = r ^ 2} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    show (2 + r * (z : ℂ).re - 2) ^ 2 + (r * (z : ℂ).im) ^ 2 = r ^ 2
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    have h' : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [sq, sq]
      exact h
    rw [add_sub_cancel_left, mul_pow, mul_pow, ← mul_add, h', mul_one]
  · intro hx
    have hx' : (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = r ^ 2 := hx
    have hz : ‖(⟨(x.1.1 0 - 2) / r, x.1.1 1 / r⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only
      rw [div_pow, div_pow, ← add_div, hx', div_self (pow_ne_zero 2 hr.ne'), Real.sqrt_one]
    refine ⟨⟨⟨(x.1.1 0 - 2) / r, x.1.1 1 / r⟩, mem_sphere_zero_iff_norm.2 hz⟩,
      Subtype.ext (Subtype.ext ?_)⟩
    show (!₂[2 + r * ((x.1.1 0 - 2) / r), r * (x.1.1 1 / r)] : EuclideanSpace ℝ (Fin 2)) =
      x.1.1
    rw [mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
    ext i
    fin_cases i <;> simp

/-- The radial projection from the puncture sends the loop along the round circle of radius `r`
about the puncture to the identity of the circle. -/
theorem ofNonzero_direction_roundLoop (z : Circle) :
    Circle.ofNonzero (direction (roundLoop r hr hr2 z)) = z := by
  have h : (direction (roundLoop r hr hr2 z) : ℂ) = (r : ℂ) * z := by
    apply Complex.ext
    · show (roundLoop r hr hr2 z).1.1 0 - 2 = ((r : ℂ) * z).re
      rw [roundLoop_apply_val]
      simp
    · show (roundLoop r hr hr2 z).1.1 1 = ((r : ℂ) * z).im
      rw [roundLoop_apply_val]
      simp
  apply Circle.ext
  show (direction (roundLoop r hr hr2 z) : ℂ) / ‖(direction (roundLoop r hr hr2 z) : ℂ)‖ = z
  rw [h, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')

variable {r}

/-- A round circle about the puncture, of radius less than `2`, is the image of a smooth closed
curve of the punctured half-plane of period `1` with nowhere vanishing velocity, injective modulo
the integers, in the interior. -/
theorem exists_param_round (hr : 0 < r) (hr2 : r < 2) :
    ∃ γ : ℝ → surface, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧
      Set.range γ = {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = r ^ 2} := by
  have h := Skein.SurfaceDiagram.exists_param_round hr hr2 0
  simp only [sub_zero] at h
  refine exists_param_preimage h ?_
  rintro x hx rfl
  have hx' : (centre.1 0 - 2) ^ 2 + centre.1 1 ^ 2 = r ^ 2 := hx
  simp only [centre, Matrix.cons_val_zero, Matrix.cons_val_one] at hx'
  nlinarith

/-- A round circle about the puncture is not the unit circle of plane coordinates of the
punctured half-plane whose image contains the closed unit disc: the circle is not contractible
in the punctured half-plane. -/
theorem not_exists_chart_round (hr : 0 < r) (hr2 : r ≤ 2) :
    ¬ ∃ e : OpenPartialHomeomorph surface (EuclideanSpace ℝ (Fin 2)),
      Metric.closedBall 0 1 ⊆ e.target ∧
        {x : surface | (x.1.1 0 - 2) ^ 2 + x.1.1 1 ^ 2 = r ^ 2} =
          e.symm '' Metric.sphere 0 1 := by
  rintro ⟨e, hball, hC⟩
  have hc := Surface.BoundsDisk.isContractibleCurve (boundsDisk_symm_image_sphere e hball)
  rw [← hC, ← range_roundLoop r hr hr2] at hc
  exact Surface.not_isContractibleCurve_of_retraction (roundLoop r hr hr2)
    (isEmbedding_roundLoop r hr hr2) (Circle.ofNonzero.comp direction)
    (ofNonzero_direction_roundLoop r hr hr2) hc

end RoundLoop

end PuncturedPlane

end Skein.SurfaceDiagram
