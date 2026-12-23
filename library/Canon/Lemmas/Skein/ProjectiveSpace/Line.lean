/-
The projective line of the projective plane: a smooth simple closed curve that bounds no disc.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Point
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Surface.SmoothMulticurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# The projective line of the projective plane

The line `x₂ = 0` of the real projective plane `Skein.RP3.Plane` is a smooth multicurve: it is
the image of the closed curve `t ↦ [cos πt, sin πt, 0]`, and it bounds no disc, because a disc
lifts to the sphere while the preimage of the line in the sphere is connected.  The section of
the projection of the punctured projective space carries it onto the circle `w = 0`.

## Main statements

* `Skein.RP3.line`: the projective line `x₂ = 0`.
* `Skein.RP3.isSmoothSimpleClosedCurve_line`, `Skein.RP3.not_boundsSmoothDisk_line`,
  `Skein.RP3.isSmoothMulticurve_line`.
* `Skein.RP3.image_sect_line`: the section carries the line onto `Skein.RP3.coreA`.
-/

open Metric Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RP3

/-- A curve of a manifold is immersed at a parameter at which some differentiable function has
a nonzero derivative along it. -/
theorem injective_mfderiv_of_deriv_ne_zero {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {γ : ℝ → M} {G : M → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hG : MDifferentiableAt I 𝓘(ℝ, ℝ) G (γ t))
    (hd : deriv (G ∘ γ) t ≠ 0) : Injective (mfderiv 𝓘(ℝ, ℝ) I γ t) := by
  have key : ∀ x : ℝ, fderiv ℝ (G ∘ γ) t x = 0 → x = 0 := fun x hx => by
    rw [fderiv_eq_smul_deriv] at hx
    exact (smul_eq_zero.1 hx).resolve_right hd
  refine (injective_iff_map_eq_zero _).2 fun v hv => key v ?_
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (G ∘ γ) t v = 0 := by
    rw [mfderiv_comp t hG hγ]
    change mfderiv I 𝓘(ℝ, ℝ) G (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t v) = 0
    rw [hv, map_zero]
  rwa [mfderiv_eq_fderiv] at h

/-- The point `[c]` of real projective space depends smoothly on a vector `c` that does not
vanish. -/
theorem contMDiff_mk_comp {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → EuclideanSpace ℝ (Fin (n + 1))} (hc : ContDiff ℝ ∞ c) (h0 : ∀ t, c t ≠ 0) :
    ContMDiff (M' := FinRealProjectiveSpace n) 𝓘(ℝ, E) (𝓡 n) ∞
      fun t => Projectivization.mk ℝ (c t) (h0 t) := by
  intro t₀
  obtain ⟨j, hj⟩ := FinRealProjectiveSpace.exists_mem_affineDomain
    (Projectivization.mk ℝ (c t₀) (h0 t₀) : FinRealProjectiveSpace n)
  have hmem : FinRealProjectiveSpace.affineChart (n := n) j ∈
      IsManifold.maximalAtlas (𝓡 n) ∞ (FinRealProjectiveSpace n) :=
    IsManifold.subset_maximalAtlas (mem_range_self j)
  have hU : {t | c t j ≠ 0} ∈ 𝓝 t₀ :=
    (isOpen_ne_fun ((PiLp.continuous_apply 2 _ j).comp hc.continuous)
      continuous_const).mem_nhds hj
  have hy : ContDiffOn ℝ ∞ (fun t => (WithLp.toLp 2 fun i => c t (j.succAbove i) / c t j :
      EuclideanSpace ℝ (Fin n))) {t | c t j ≠ 0} :=
    (FinRealProjectiveSpace.contDiffOn_affineCoord_mk j).comp hc.contDiffOn fun t ht => ht
  have h1 : ContMDiffOn 𝓘(ℝ, E) (𝓡 n) ∞
      ((FinRealProjectiveSpace.affineChart (n := n) j).symm ∘ fun t =>
        (WithLp.toLp 2 fun i => c t (j.succAbove i) / c t j : EuclideanSpace ℝ (Fin n)))
      {t | c t j ≠ 0} :=
    (contMDiffOn_symm_of_mem_maximalAtlas hmem).comp (contMDiffOn_iff_contDiffOn.2 hy)
      fun t _ => mem_univ _
  refine (h1.contMDiffAt hU).congr_of_eventuallyEq ?_
  filter_upwards [hU] with t ht
  exact (FinRealProjectiveSpace.affineInv_affineCoord j
    (p := (Projectivization.mk ℝ (c t) (h0 t) : FinRealProjectiveSpace n)) ht).symm

/-! ### The line and its parametrisation -/

/-- The projective line `x₂ = 0` of the projective plane. -/
def line : Set Plane :=
  {l | planeRep l 2 = 0}

/-- The unit vector `(cos πt, sin πt, 0)` of `ℝ³`. -/
def lineVec (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0]

/-- The vector `(cos πt, sin πt, 0)` is not zero. -/
theorem lineVec_ne_zero (t : ℝ) : lineVec t ≠ 0 := by
  intro h
  have h0 : Real.cos (Real.pi * t) = 0 := by
    simpa [lineVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : Real.sin (Real.pi * t) = 0 := by
    simpa [lineVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := Real.cos_sq_add_sin_sq (Real.pi * t)
  rw [h0, h1] at h2
  norm_num at h2

/-- The vector `(cos πt, sin πt, 0)` depends smoothly on `t`. -/
theorem contDiff_lineVec : ContDiff ℝ ∞ lineVec := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.mul contDiff_id).cos
  · exact (contDiff_const.mul contDiff_id).sin
  · exact contDiff_const

/-- The parametrisation `t ↦ [cos πt, sin πt, 0]` of the projective line. -/
def lineCurve (t : ℝ) : Plane :=
  Projectivization.mk ℝ (lineVec t) (lineVec_ne_zero t)

/-- The parametrisation of the projective line is smooth. -/
theorem contMDiff_lineCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ lineCurve :=
  (Manifold.OverHalfSpace.diffeomorph 2 (FinRealProjectiveSpace 2) ∞).contMDiff.comp
    (contMDiff_mk_comp contDiff_lineVec lineVec_ne_zero)

/-! ### The line is immersed -/

/-- A nonzero vector of `ℝ³` has a nonzero sum of squares of coordinates. -/
theorem sq_add_sq_add_sq_ne_zero {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := by
  intro h
  refine hv ?_
  ext i
  fin_cases i
  · change v 0 = 0
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · change v 1 = 0
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · change v 2 = 0
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The function `[v] ↦ v_a v_b / (v₀² + v₁² + v₂²)` on the projective plane. -/
def planeQuad (a b : Fin 3) : Plane → ℝ :=
  Projectivization.lift
    (fun v : {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0} =>
      v.1 a * v.1 b / (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ t (h : x = t • y)
      have ht : t ≠ 0 := by rintro rfl; exact hx (by rw [h, zero_smul])
      simp only [h, PiLp.smul_apply, smul_eq_mul]
      rw [show t * y a * (t * y b) = t ^ 2 * (y a * y b) by ring,
        show (t * y 0) ^ 2 + (t * y 1) ^ 2 + (t * y 2) ^ 2 =
          t ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 ht)])

/-- The value of `planeQuad` at the point `[v]`. -/
theorem planeQuad_mk (a b : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) (hv : v ≠ 0) :
    planeQuad a b (Projectivization.mk ℝ v hv) = v a * v b / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :=
  rfl

/-- The functions `planeQuad` are smooth on the projective plane. -/
theorem contMDiff_planeQuad (a b : Fin 3) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (planeQuad a b) := by
  have h : ContMDiff (M := FinRealProjectiveSpace 2) (𝓡 2) 𝓘(ℝ, ℝ) ∞ (planeQuad a b) := by
    refine FinRealProjectiveSpace.contMDiff_iff_contDiffOn_comp_mk.2 ?_
    have h1 : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
        v a * v b / (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) {v | v ≠ 0} := by
      have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i :=
        fun i => contDiff_piLp_apply 2
      exact ((hc a).mul (hc b)).contDiffOn.div
        ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).contDiffOn
        fun v hv => sq_add_sq_add_sq_ne_zero hv
    refine h1.congr fun v hv => ?_
    rw [dif_neg hv]
    rfl
  exact h.comp (Manifold.OverHalfSpace.diffeomorph 2 (FinRealProjectiveSpace 2) ∞).symm.contMDiff

/-- Along the line, `planeQuad a b` is the product of two coordinates of the unit vector. -/
theorem planeQuad_lineCurve (a b : Fin 3) (t : ℝ) :
    planeQuad a b (lineCurve t) = lineVec t a * lineVec t b := by
  rw [lineCurve, planeQuad_mk]
  have h : lineVec t 0 ^ 2 + lineVec t 1 ^ 2 + lineVec t 2 ^ 2 = 1 := by
    simp [lineVec]
  rw [h, div_one]

/-- The parametrisation of the projective line is an immersion: one of the functions
`x₀ x₁ / |x|²`, `x₀² / |x|²` has a nonzero derivative along it. -/
theorem injective_mfderiv_lineCurve (t : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) lineCurve t) := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) lineCurve t :=
    contMDiff_lineCurve.mdifferentiableAt (by simp)
  have hc : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x))
      (-Real.sin (Real.pi * t) * (Real.pi * 1)) t := ((hasDerivAt_id t).const_mul Real.pi).cos
  have hs : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x))
      (Real.cos (Real.pi * t) * (Real.pi * 1)) t := ((hasDerivAt_id t).const_mul Real.pi).sin
  have h1 := Real.cos_sq_add_sin_sq (Real.pi * t)
  by_cases h : Real.cos (Real.pi * t) * Real.sin (Real.pi * t) = 0
  · refine injective_mfderiv_of_deriv_ne_zero hγ
      ((contMDiff_planeQuad 0 1).mdifferentiableAt (by simp)) ?_
    have e : planeQuad 0 1 ∘ lineCurve =
        fun x : ℝ => Real.cos (Real.pi * x) * Real.sin (Real.pi * x) := by
      funext x
      rw [comp_apply, planeQuad_lineCurve]
      simp [lineVec]
    have hd : deriv (fun x : ℝ => Real.cos (Real.pi * x) * Real.sin (Real.pi * x)) t =
        -Real.sin (Real.pi * t) * (Real.pi * 1) * Real.sin (Real.pi * t) +
          Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) * (Real.pi * 1)) := (hc.mul hs).deriv
    rw [e, hd]
    intro h2
    have h3 : Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2 = 0 := by
      have h4 : Real.pi * (Real.cos (Real.pi * t) ^ 2 - Real.sin (Real.pi * t) ^ 2) = 0 := by
        linear_combination h2
      exact (mul_eq_zero.1 h4).resolve_left Real.pi_ne_zero
    rcases mul_eq_zero.1 h with h5 | h5
    · rw [h5] at h1 h3
      nlinarith
    · rw [h5] at h1 h3
      nlinarith
  · refine injective_mfderiv_of_deriv_ne_zero hγ
      ((contMDiff_planeQuad 0 0).mdifferentiableAt (by simp)) ?_
    have e : planeQuad 0 0 ∘ lineCurve =
        fun x : ℝ => Real.cos (Real.pi * x) * Real.cos (Real.pi * x) := by
      funext x
      rw [comp_apply, planeQuad_lineCurve]
      simp [lineVec]
    have hd : deriv (fun x : ℝ => Real.cos (Real.pi * x) * Real.cos (Real.pi * x)) t =
        -Real.sin (Real.pi * t) * (Real.pi * 1) * Real.cos (Real.pi * t) +
          Real.cos (Real.pi * t) * (-Real.sin (Real.pi * t) * (Real.pi * 1)) := (hc.mul hc).deriv
    rw [e, hd]
    intro h2
    refine h ?_
    have h4 : Real.pi * (Real.cos (Real.pi * t) * Real.sin (Real.pi * t)) = 0 := by
      linear_combination (-1 / 2 : ℝ) * h2
    exact (mul_eq_zero.1 h4).resolve_left Real.pi_ne_zero

/-! ### The line is a simple closed curve -/

/-- The parametrisation of the projective line has period `1`. -/
theorem lineCurve_add_one (t : ℝ) : lineCurve (t + 1) = lineCurve t := by
  refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, ?_⟩
  ext i
  fin_cases i <;> simp [lineVec, mul_add, Real.cos_add_pi, Real.sin_add_pi]

/-- The parametrisation of the projective line takes the same value only at parameters that
differ by an integer. -/
theorem exists_eq_add_of_lineCurve_eq {t t' : ℝ} (h : lineCurve t = lineCurve t') :
    ∃ k : ℤ, t' = t + k := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have hc : a * Real.cos (Real.pi * t') = Real.cos (Real.pi * t) := by
    simpa [lineVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) ha
  have hs : a * Real.sin (Real.pi * t') = Real.sin (Real.pi * t) := by
    simpa [lineVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) ha
  have h1 := Real.cos_sq_add_sin_sq (Real.pi * t)
  have h2 := Real.cos_sq_add_sin_sq (Real.pi * t')
  have ha2 : (a - 1) * (a + 1) = 0 := by
    rw [← hc, ← hs] at h1
    linear_combination h1 - a ^ 2 * h2
  have key : ∀ x y : ℝ, Real.cos x = Real.cos y → Real.sin x = Real.sin y →
      ∃ k : ℤ, x - y = 2 * Real.pi * k := fun x y h3 h4 =>
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h3 h4)
  rcases mul_eq_zero.1 ha2 with h3 | h3
  · have ha1 : a = 1 := by linarith
    rw [ha1, one_mul] at hc hs
    obtain ⟨k, hk⟩ := key _ _ hc hs
    refine ⟨2 * k, ?_⟩
    have h4 : Real.pi * (t' - t - 2 * k) = 0 := by linear_combination hk
    have h5 := (mul_eq_zero.1 h4).resolve_left Real.pi_ne_zero
    push_cast
    linarith
  · have ha1 : a = -1 := by linarith
    rw [ha1] at hc hs
    obtain ⟨k, hk⟩ := key (Real.pi * t' + Real.pi) (Real.pi * t)
      (by rw [Real.cos_add_pi, ← hc]; ring) (by rw [Real.sin_add_pi, ← hs]; ring)
    refine ⟨2 * k - 1, ?_⟩
    have h4 : Real.pi * (t' - t - (2 * k - 1)) = 0 := by linear_combination hk
    have h5 := (mul_eq_zero.1 h4).resolve_left Real.pi_ne_zero
    push_cast
    linarith

/-- The image of the parametrisation is the projective line. -/
theorem range_lineCurve : range lineCurve = line := by
  ext l
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (lineVec t) (lineVec_ne_zero t)
    change Projectivization.rep (Projectivization.mk ℝ (lineVec t) (lineVec_ne_zero t)) 2 = 0
    rw [← ha]
    simp [lineVec]
  · intro hl
    have hl2 : Projectivization.rep (show Projectivization ℝ (EuclideanSpace ℝ (Fin 3)) from l) 2
        = 0 := hl
    set v : EuclideanSpace ℝ (Fin 3) :=
      Projectivization.rep (show Projectivization ℝ (EuclideanSpace ℝ (Fin 3)) from l) with hv
    have hv0 : v ≠ 0 :=
      Projectivization.rep_nonzero (show Projectivization ℝ (EuclideanSpace ℝ (Fin 3)) from l)
    have hz : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
      intro h0
      refine hv0 ?_
      ext i
      fin_cases i
      · exact congrArg Complex.re h0
      · exact congrArg Complex.im h0
      · exact hl2
    refine ⟨Complex.arg ⟨v 0, v 1⟩ / Real.pi, ?_⟩
    have hmk : (Projectivization.mk ℝ v hv0 : Plane) = l :=
      Projectivization.mk_rep (show Projectivization ℝ (EuclideanSpace ℝ (Fin 3)) from l)
    rw [← hmk]
    refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨‖(⟨v 0, v 1⟩ : ℂ)‖⁻¹, ?_⟩
    ext i
    fin_cases i
    · simp [lineVec, Complex.cos_arg hz, div_eq_inv_mul]
    · simp [lineVec, Complex.sin_arg, div_eq_inv_mul]
    · simp [lineVec, hl2]

/-- The projective line is a smooth simple closed curve of the projective plane. -/
theorem isSmoothSimpleClosedCurve_line : Surface.IsSmoothSimpleClosedCurve line :=
  ⟨lineCurve, contMDiff_lineCurve, lineCurve_add_one, injective_mfderiv_lineCurve,
    fun _ _ h => exists_eq_add_of_lineCurve_eq h,
    fun _ => BoundarylessManifold.isInteriorPoint, range_lineCurve⟩

/-! ### The line bounds no disc -/

/-- The projection of the unit sphere of `ℝ³` onto the projective plane. -/
def planeCover (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Plane :=
  Projectivization.mk ℝ (x : EuclideanSpace ℝ (Fin 3)) (ne_zero_of_mem_unit_sphere x)

/-- The projection of the sphere onto the projective plane is a quotient map. -/
theorem isQuotientMap_planeCover : IsQuotientMap planeCover :=
  (FinRealProjectiveSpace.continuous_proj 2).isClosedMap.isQuotientMap
    (FinRealProjectiveSpace.continuous_proj 2) (FinRealProjectiveSpace.surjective_proj 2)

/-- The fibres of the projection of the sphere onto the projective plane are the pairs of
antipodal points. -/
theorem planeCover_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    planeCover x = planeCover y ↔ y = x ∨ y = -x := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
    have hn : |a| = 1 := by
      have h1 := congrArg norm ha
      rwa [norm_smul, norm_eq_of_mem_sphere y, norm_eq_of_mem_sphere x, mul_one,
        Real.norm_eq_abs] at h1
    rcases (abs_eq zero_le_one).1 hn with rfl | rfl
    · exact Or.inl (Subtype.ext (by rw [← ha, one_smul]))
    · refine Or.inr (Subtype.ext ?_)
      rw [coe_neg_sphere, ← ha, neg_one_smul, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
        ⟨-1, by rw [coe_neg_sphere, neg_one_smul, neg_neg]⟩

/-- The unit vector `(cos πt, sin πt, 0)`, as a point of the sphere. -/
def lineLift (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨lineVec t, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three, lineVec]⟩

/-- The great circle `x₂ = 0` of the sphere lies over the projective line. -/
theorem planeCover_lineLift (t : ℝ) : planeCover (lineLift t) = lineCurve t :=
  rfl

/-- Half a turn of the great circle is the antipodal map. -/
theorem lineLift_add_one (t : ℝ) : lineLift (t + 1) = -lineLift t := by
  apply Subtype.ext
  rw [coe_neg_sphere]
  ext i
  fin_cases i <;> simp [lineLift, lineVec, mul_add, Real.cos_add_pi, Real.sin_add_pi]

/-- The parametrisation of the great circle is continuous. -/
theorem continuous_lineLift : Continuous lineLift :=
  contDiff_lineVec.continuous.subtype_mk _

/-- The projective line bounds no smooth disc: a disc lifts to the sphere, and the lift of its
boundary would be one of two disjoint closed halves of the connected preimage of the line. -/
theorem not_boundsSmoothDisk_line : ¬ Surface.BoundsSmoothDisk line := by
  rintro ⟨e, -, -, hball, hline⟩
  have cov := (Surface.isQuotientCoveringMap_of_antipodal isQuotientMap_planeCover
    planeCover_eq_iff).isCoveringMap
  have hne : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace hne
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).locallyPathConnectedSpace
  let G : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Plane) :=
    ⟨fun z => e.symm z, e.continuousOn_symm.comp_continuous continuous_subtype_val
      fun z => hball z.2⟩
  obtain ⟨x₀, hx₀⟩ := isQuotientMap_planeCover.surjective (G ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts G
    ⟨0, mem_closedBall_self zero_le_one⟩ x₀ hx₀
  have hFq : ∀ z, planeCover (F z) = e.symm z := fun z => congrFun hF z
  -- the lift of the boundary circle, and its antipode
  set K : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    F '' {z | ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1} with hK
  have hKc : IsClosed K :=
    ((isClosed_eq (continuous_norm.comp continuous_subtype_val)
      continuous_const).isCompact.image F.continuous).isClosed
  have hKn : IsClosed ((fun x => -x) ⁻¹' K) := hKc.preimage continuous_neg
  have hdisj : ∀ x, x ∈ K → -x ∈ K → False := by
    rintro x ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    have h1 : planeCover (F z) = planeCover (F z') := (planeCover_eq_iff _ _).2 (Or.inr hzz')
    rw [hFq, hFq] at h1
    have h2 : (z : EuclideanSpace ℝ (Fin 2)) = z' :=
      e.symm.injOn (hball z.2) (hball z'.2) h1
    rw [← Subtype.ext h2] at hzz'
    exact ne_neg_of_mem_unit_sphere ℝ (F z) hzz'
  have hcover : ∀ t, lineLift t ∈ K ∪ (fun x => -x) ⁻¹' K := by
    intro t
    have h1 : lineCurve t ∈ e.symm '' sphere 0 1 := by
      rw [← hline, ← range_lineCurve]
      exact mem_range_self t
    obtain ⟨z, hz, hzt⟩ := h1
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hzb : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      mem_closedBall_zero_iff.2 hz1.le
    have h2 : planeCover (F ⟨z, hzb⟩) = planeCover (lineLift t) := by
      rw [hFq, planeCover_lineLift]
      exact hzt
    rcases (planeCover_eq_iff _ _).1 h2 with h3 | h3
    · exact Or.inl ⟨⟨z, hzb⟩, hz1, h3.symm⟩
    · refine Or.inr ⟨⟨z, hzb⟩, hz1, ?_⟩
      change F ⟨z, hzb⟩ = -lineLift t
      rw [h3, neg_neg]
  have hpre : IsPreconnected (range lineLift) := isPreconnected_range continuous_lineLift
  -- both halves meet the great circle
  have hboth : (range lineLift ∩ K).Nonempty ∧ (range lineLift ∩ (fun x => -x) ⁻¹' K).Nonempty := by
    rcases hcover 0 with h | h
    · refine ⟨⟨_, mem_range_self 0, h⟩, ⟨_, mem_range_self (0 + 1), ?_⟩⟩
      rw [lineLift_add_one]
      simpa using h
    · refine ⟨⟨_, mem_range_self (0 + 1), ?_⟩, ⟨_, mem_range_self 0, h⟩⟩
      rw [lineLift_add_one]
      exact h
  obtain ⟨x, -, hxK, hxn⟩ := isPreconnected_closed_iff.1 hpre K _ hKc hKn
    (range_subset_iff.2 hcover) hboth.1 hboth.2
  exact hdisj x hxK hxn

/-- The projective line is a smooth multicurve of the projective plane. -/
theorem isSmoothMulticurve_line : Surface.IsSmoothMulticurve line :=
  ⟨1, fun _ => line, fun _ => ⟨isSmoothSimpleClosedCurve_line, not_boundsSmoothDisk_line⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, (iUnion_const line).symm⟩

/-! ### The section carries the line onto the circle `w = 0` -/

/-- The third coordinate of the unit vector on the ray of a vector with third coordinate `0`. -/
theorem unitize_apply_two {v : EuclideanSpace ℝ (Fin 4)} (hv : v 2 = 0) :
    (unitize v : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
  unfold unitize
  split_ifs with h
  · simp
  · simp [hv]

/-- The section carries the projective line onto the circle `w = 0`. -/
theorem image_sect_line : Subtype.val '' (sect '' line) = coreA := by
  ext y
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    have hl2 : planeRep l 2 = 0 := hl
    exact ⟨unitize !₂[planeRep l 0, planeRep l 1, planeRep l 2, 0],
      ⟨unitize_apply_two (by simp [hl2]), unitize_apply_three (by simp)⟩, rfl⟩
  · rintro ⟨x, ⟨hx2, hx3⟩, rfl⟩
    have hu : (!₂[(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1, 0] :
        EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h
      refine ne_zero_of_mem_unit_sphere x ?_
      ext i
      fin_cases i
      · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      · exact hx2
      · exact hx3
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ _ hu
    set l : Plane := Projectivization.mk ℝ _ hu with hl
    have hrep : planeRep l = (a : ℝ) • (!₂[(x : EuclideanSpace ℝ (Fin 4)) 0,
        (x : EuclideanSpace ℝ (Fin 4)) 1, 0] : EuclideanSpace ℝ (Fin 3)) := ha.symm
    refine ⟨sect l, ⟨l, ?_, rfl⟩, ?_⟩
    · change planeRep l 2 = 0
      rw [hrep]
      simp
    · change point !₂[planeRep l 0, planeRep l 1, planeRep l 2, 0] = Manifold3.projectiveCover x
      rw [← point_coe x, ← point_smul a.ne_zero (x : EuclideanSpace ℝ (Fin 4)), hrep]
      congr 1
      ext i
      fin_cases i <;> simp [hx2, hx3]

end Skein.RP3
