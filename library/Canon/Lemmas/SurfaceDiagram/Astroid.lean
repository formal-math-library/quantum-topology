/-
The astroid of the half-plane: a smooth closed curve, injective modulo its period, in the
interior of the half-plane, whose image has four cusps and is not a smooth arc near them.
-/
import Canon.Lemmas.SurfaceDiagram.RoundCircle
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The astroid of the half-plane

The curve `t ↦ (2 + cos³ 2πt, sin³ 2πt)` of the closed half-plane `EuclideanHalfSpace 2` is
smooth, has period `1`, is injective modulo the integers and lies in the interior of the
half-plane, but its velocity vanishes at four parameters in each period.  Its image, the
astroid, has a cusp at each of the four points, and it is not a smooth arc there: near the cusp
`(3, 0)` it lies in a cone with apex at the cusp, and a smooth curve through the apex of a cone
which stays inside the cone has velocity zero at the apex.  The file does not import the notions
of `Canon.Surface.SmoothMulticurve`: the astroid shows that the clause of a smooth simple closed
curve by which the velocity vanishes nowhere cannot be left out.

## Main results

* `Skein.SurfaceDiagram.not_isArcAt_of_forall_abs_le`: a subset of the half-plane in a cone with
  apex at an interior point `p` is not a smooth arc near `p`.
* `Skein.SurfaceDiagram.exists_param_astroid`: the astroid is the image of a smooth closed curve
  of period `1`, injective modulo the integers, in the interior of the half-plane.
* `Skein.SurfaceDiagram.astroid_eq`: it is the set of the points `(2 + cos³ t, sin³ t)`.
* `Skein.SurfaceDiagram.not_isArcAt_astroid`: it is not a smooth arc near its cusp `(3, 0)`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.SurfaceDiagram

/-! ### A subset in a cone is not a smooth arc at the apex -/

/-- A subset `K` of the half-plane which lies in a cone with apex at the point `p` of the
interior, on the left of `p` and between two lines through `p`, is not a smooth arc near `p`: a
smooth curve through `p` inside the cone has velocity zero at `p`. -/
theorem not_isArcAt_of_forall_abs_le {K : Set (EuclideanHalfSpace 2)} {p : EuclideanHalfSpace 2}
    (hp : 0 < p.1 0) {M : ℝ}
    (hK : ∀ x ∈ K, x.1 0 ≤ p.1 0 ∧ |x.1 1 - p.1 1| ≤ M * (p.1 0 - x.1 0)) :
    ¬ IsArcAt K p := by
  rintro ⟨e, ⟨hes, het⟩, hps, hp0, hKe⟩
  have h0t : (0 : EuclideanSpace ℝ (Fin 2)) ∈ e.target := hp0 ▸ e.map_source hps
  set ι : ℝ → EuclideanSpace ℝ (Fin 2) := fun s => !₂[s, 0] with hι
  have hι0 : ι 0 = 0 := by
    ext i
    fin_cases i <;> simp [hι]
  have hιsm : ContDiff ℝ ∞ ι := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  set σ : ℝ → EuclideanHalfSpace 2 := fun s => e.symm (ι s) with hσ
  have hσ0 : σ 0 = p := by
    show e.symm (ι 0) = p
    rw [hι0, ← hp0, e.left_inv hps]
  have hevt : ∀ᶠ s in 𝓝 (0 : ℝ), ι s ∈ e.target :=
    hιsm.continuous.continuousAt.preimage_mem_nhds
      (by rw [hι0]; exact e.open_target.mem_nhds h0t)
  have hσK : ∀ᶠ s in 𝓝 (0 : ℝ), σ s ∈ K ∧ e (σ s) = ι s := by
    filter_upwards [hevt] with s hs
    have hmem : ι s ∈ {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} ∩ e.target :=
      ⟨by simp [hι], hs⟩
    rw [← hKe] at hmem
    obtain ⟨q, ⟨hqK, hqs⟩, hq⟩ := hmem
    have hσq : σ s = q := by
      show e.symm (ι s) = q
      rw [← hq, e.left_inv hqs]
    exact ⟨hσq ▸ hqK, e.right_inv hs⟩
  have hσsm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ σ 0 := by
    have h1 : ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ e.symm (ι 0) := by
      rw [hι0]
      exact het.contMDiffAt (e.open_target.mem_nhds h0t)
    exact h1.comp 0 hιsm.contMDiff.contMDiffAt
  have hg : ∀ i : Fin 2, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => x.1 i :=
    fun i => (EuclideanSpace.proj i).contDiff.contMDiff.comp
      (ModelWithCorners.contMDiff (I := 𝓡∂ 2))
  have hcoord : ∀ i : Fin 2, DifferentiableAt ℝ (fun s => (σ s).1 i) 0 := fun i =>
    (((hg i).contMDiffAt.comp 0 hσsm).contDiffAt).differentiableAt (by simp)
  have ha : deriv (fun s => (σ s).1 0) 0 = 0 := by
    apply IsLocalMax.deriv_eq_zero
    filter_upwards [hσK] with s hs
    rw [hσ0]
    exact (hK _ hs.1).1
  have hb : deriv (fun s => (σ s).1 1) 0 = 0 := by
    have hmin : IsLocalMin (fun s => M * (p.1 0 - (σ s).1 0) + ((σ s).1 1 - p.1 1)) 0 := by
      filter_upwards [hσK] with s hs
      have h1 := (hK _ hs.1).2
      have h2 := neg_abs_le ((σ s).1 1 - p.1 1)
      simp only [hσ0, sub_self, mul_zero, add_zero]
      linarith
    have hc : HasDerivAt (fun s => M * (p.1 0 - (σ s).1 0) + ((σ s).1 1 - p.1 1))
        (M * -deriv (fun s => (σ s).1 0) 0 + deriv (fun s => (σ s).1 1) 0) 0 :=
      (((hcoord 0).hasDerivAt.const_sub (p.1 0)).const_mul M).add
        ((hcoord 1).hasDerivAt.sub_const (p.1 1))
    have hd := hmin.deriv_eq_zero
    rw [hc.deriv, ha] at hd
    linarith
  have hσ' : HasFDerivAt (fun s => (σ s).1) (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ, ContinuousLinearMap.comp_zero]
    have h1 := (hcoord i).hasDerivAt
    have h2 : deriv (fun s => (σ s).1 i) 0 = 0 := by
      fin_cases i
      · exact ha
      · exact hb
    rw [h2] at h1
    simpa using h1.hasFDerivAt
  set G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => e ((𝓡∂ 2).symm x) 0 with hG
  have hGd : DifferentiableAt ℝ G p.1 := by
    have h2 : ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ e ((𝓡∂ 2).symm p.1) := by
      rw [show (𝓡∂ 2).symm p.1 = p from (𝓡∂ 2).left_inv p]
      exact hes.contMDiffAt (e.open_source.mem_nhds hps)
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
        (fun x => e ((𝓡∂ 2).symm x)) (Set.range (𝓡∂ 2)) p.1 :=
      h2.comp_contMDiffWithinAt p.1
        ((ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)) p.1 ⟨p, rfl⟩)
    have h3 : ContDiffWithinAt ℝ ∞ (fun x => e ((𝓡∂ 2).symm x)) (Set.range (𝓡∂ 2)) p.1 :=
      contMDiffWithinAt_iff_contDiffWithinAt.1 h1
    have hnhds : Set.range (𝓡∂ 2) ∈ 𝓝 p.1 := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
      exact Filter.mem_of_superset (hopen.mem_nhds hp) fun y (hy : 0 < y 0) => hy.le
    exact ((EuclideanSpace.proj (0 : Fin 2)).differentiableAt).comp p.1
      ((h3.contDiffAt hnhds).differentiableAt (by simp))
  have hcomp : HasFDerivAt (fun s => G (σ s).1) ((fderiv ℝ G p.1).comp
      (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 := by
    have h1 : HasFDerivAt G (fderiv ℝ G p.1) ((fun s => (σ s).1) 0) := by
      show HasFDerivAt G (fderiv ℝ G p.1) (σ 0).1
      rw [hσ0]
      exact hGd.hasFDerivAt
    exact h1.comp 0 hσ'
  have heq : (fun s => G (σ s).1) =ᶠ[𝓝 0] fun s => s := by
    filter_upwards [hσK] with s hs
    show e ((𝓡∂ 2).symm (σ s).1) 0 = s
    rw [show (𝓡∂ 2).symm (σ s).1 = σ s from (𝓡∂ 2).left_inv (σ s), hs.2]
    simp [hι]
  have hid : HasFDerivAt (fun s : ℝ => s) (ContinuousLinearMap.id ℝ ℝ) 0 := hasFDerivAt_id 0
  have huniq := (hcomp.congr_of_eventuallyEq heq.symm).unique hid
  have h1 := DFunLike.congr_fun huniq 1
  simp at h1

/-! ### The astroid -/

/-- The cube of a cosine is at least `-1`. -/
theorem neg_one_le_cos_pow_three (θ : ℝ) : -1 ≤ Real.cos θ ^ 3 := by
  have h : (-1 : ℝ) ^ 3 ≤ Real.cos θ ^ 3 :=
    (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone (Real.neg_one_le_cos θ)
  linarith [show (-1 : ℝ) ^ 3 = -1 by norm_num]

/-- The cube of a cosine is at most `1`. -/
theorem cos_pow_three_le_one (θ : ℝ) : Real.cos θ ^ 3 ≤ 1 := by
  have h := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone (Real.cos_le_one θ)
  simpa using h

/-- The point of parameter `t` of the astroid of the half-plane: the point
`(2 + cos³ 2πt, sin³ 2πt)`. -/
def astroidParam (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[2 + Real.cos (2 * Real.pi * t) ^ 3, Real.sin (2 * Real.pi * t) ^ 3], by
    have h := neg_one_le_cos_pow_three (2 * Real.pi * t)
    simp only [Matrix.cons_val_zero]
    linarith⟩

/-- The astroid of the half-plane: the closed curve with four cusps, at the points `(3, 0)`,
`(2, 1)`, `(1, 0)` and `(2, -1)`, which is the image of the curve
`t ↦ (2 + cos³ 2πt, sin³ 2πt)`. -/
def astroid : Set (EuclideanHalfSpace 2) :=
  Set.range astroidParam

/-- The point of the plane under the point of parameter `t` of the astroid. -/
theorem astroidParam_val (t : ℝ) :
    (astroidParam t).1 =
      !₂[2 + Real.cos (2 * Real.pi * t) ^ 3, Real.sin (2 * Real.pi * t) ^ 3] :=
  rfl

/-- The first coordinate of the point of parameter `t` of the astroid. -/
theorem astroidParam_apply_zero (t : ℝ) :
    (astroidParam t).1 0 = 2 + Real.cos (2 * Real.pi * t) ^ 3 :=
  rfl

/-- The second coordinate of the point of parameter `t` of the astroid. -/
theorem astroidParam_apply_one (t : ℝ) :
    (astroidParam t).1 1 = Real.sin (2 * Real.pi * t) ^ 3 :=
  rfl

/-- The astroid is the set of the points `(2 + cos³ t, sin³ t)` of the half-plane. -/
theorem astroid_eq :
    astroid = {x : EuclideanHalfSpace 2 |
      ∃ t : ℝ, x.1 0 = 2 + Real.cos t ^ 3 ∧ x.1 1 = Real.sin t ^ 3} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨2 * Real.pi * s, rfl, rfl⟩
  · rintro ⟨t, h0, h1⟩
    refine ⟨t / (2 * Real.pi), Subtype.ext ?_⟩
    rw [astroidParam_val, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    ext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm

/-- The parametrisation of the astroid is a smooth curve of the half-plane. -/
theorem contMDiff_astroidParam : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ astroidParam := by
  refine contMDiff_curve_halfSpace ?_
  simp only [astroidParam_val]
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).pow 3)
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 3

/-- The parametrisation of the astroid has period `1`. -/
theorem astroidParam_add_one (t : ℝ) : astroidParam (t + 1) = astroidParam t := by
  apply Subtype.ext
  rw [astroidParam_val, astroidParam_val, mul_add, mul_one, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- Two parameters with the same point of the astroid differ by an integer. -/
theorem exists_int_of_astroidParam_eq {t t' : ℝ} (h : astroidParam t = astroidParam t') :
    ∃ k : ℤ, t' = t + k := by
  have h0 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h
  have h1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
  simp only [astroidParam_apply_zero, astroidParam_apply_one] at h0 h1
  have hinj := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective
  have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t') :=
    hinj (add_left_cancel h0)
  have hs : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := hinj h1
  have hexp : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
      exact hc
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
      exact hs
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp
  refine ⟨-m, ?_⟩
  have hpi := Real.pi_pos
  have h2 : 2 * Real.pi * (t' - (t + ((-m : ℤ) : ℝ))) = 0 := by
    push_cast
    linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
  linarith

/-- The astroid lies in the interior of the half-plane. -/
theorem isInteriorPoint_astroidParam (t : ℝ) : (𝓡∂ 2).IsInteriorPoint (astroidParam t) := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_halfSpace_iff,
    astroidParam_apply_zero]
  have h := neg_one_le_cos_pow_three (2 * Real.pi * t)
  intro h0
  linarith

/-- The astroid is the image of a smooth closed curve of period `1`, injective modulo the
integers, in the interior of the half-plane.  Its velocity vanishes at the four cusps. -/
theorem exists_param_astroid :
    ∃ γ : ℝ → EuclideanHalfSpace 2, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ (∀ t, γ (t + 1) = γ t) ∧
      (∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) ∧
      (∀ t, (𝓡∂ 2).IsInteriorPoint (γ t)) ∧ Set.range γ = astroid :=
  ⟨astroidParam, contMDiff_astroidParam, astroidParam_add_one,
    fun _ _ h => exists_int_of_astroidParam_eq h, isInteriorPoint_astroidParam, rfl⟩

/-- The cusp `(3, 0)` of the astroid, its point of parameter `0`. -/
theorem astroidParam_zero_val : (astroidParam 0).1 = !₂[3, 0] := by
  rw [astroidParam_val, mul_zero, Real.cos_zero, Real.sin_zero]
  norm_num

/-- The astroid is not a smooth arc near its cusp `(3, 0)`: it lies on the left of the cusp,
between the two lines of slopes `2` and `-2` through it. -/
theorem not_isArcAt_astroid : ¬ IsArcAt astroid (astroidParam 0) := by
  have hp0 : (astroidParam 0).1 0 = 3 := by rw [astroidParam_zero_val]; rfl
  have hp1 : (astroidParam 0).1 1 = 0 := by rw [astroidParam_zero_val]; rfl
  refine not_isArcAt_of_forall_abs_le (M := 2) (by rw [hp0]; norm_num) ?_
  rintro _ ⟨t, rfl⟩
  rw [hp0, hp1, astroidParam_apply_zero, astroidParam_apply_one, sub_zero]
  set c := Real.cos (2 * Real.pi * t) with hc
  set s := Real.sin (2 * Real.pi * t) with hs
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hc3 : c ^ 3 ≤ 1 := cos_pow_three_le_one _
  have hs1 : |s| ≤ 1 := Real.abs_sin_le_one _
  refine ⟨by linarith, ?_⟩
  have habs : |s ^ 3| ≤ s ^ 2 := by
    rw [abs_pow, ← sq_abs s]
    have h0 : 0 ≤ |s| := abs_nonneg s
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hs1)]
  have h2 : s ^ 2 ≤ 2 * (1 - c ^ 3) := by
    have h3 : 0 ≤ (1 - c) * (1 + c + 2 * c ^ 2) :=
      mul_nonneg (sub_nonneg.2 hc1) (by nlinarith [sq_nonneg (c + 1 / 4)])
    nlinarith
  linarith

end Skein.SurfaceDiagram
