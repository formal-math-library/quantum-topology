/-
The thickened sphere as a shell of space, the Hopf link in it, and the Gauss linking integral of
links of the thickened sphere.
-/
import Canon.Lemmas.Virtual.ExampleLinks
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.Isotopy

/-!
# Links of the thickened sphere in a shell of space

The thickened sphere `S² × [0, 1]` is a shell of `ℝ³`: `Virtual.Witnesses.shellMap` sends the
point `(x, s)` to the point at the distance `8 + 4 s` from `q = (0, 10, 0)` in the direction `x`.
It is smooth and injective, and `Virtual.Witnesses.shellLift` inverts it on the open shell.

* `Virtual.Witnesses.hopfS2`: the Hopf link of `ℝ³`, which lies in the open shell, as a link of
  the thickened sphere.
* `Virtual.Witnesses.linkingIntegral_shellMap_eq_of_isotopic`: the Gauss linking integral of two
  components, computed in the shell, is an isotopy invariant of links of the thickened sphere.
* `Virtual.Witnesses.not_equivalent_hopfS2_stackedS2`: the Hopf link is not isotopic to two
  stacked equators, whose integral is `0`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] fact_finrank_three

/-! ### The thickened sphere as a shell of space -/

/-- The centre `(0, 10, 0)` of the shell. -/
def shellCentre : EuclideanSpace ℝ (Fin 3) := !₂[0, 10, 0]

/-- The thickened sphere as a shell of `ℝ³` around the point `q = (0, 10, 0)`: the point `(x, s)`
goes to the point `q + (8 + 4 s) x`, at the distance `8 + 4 s` from `q` in the direction `x`. -/
def shellMap (p : S2 × unitInterval) : EuclideanSpace ℝ (Fin 3) :=
  shellCentre + (8 + 4 * (p.2 : ℝ)) • (p.1 : EuclideanSpace ℝ (Fin 3))

/-- The shell map is smooth. -/
theorem contMDiff_shellMap : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    shellMap := by
  have h1 : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun p : S2 × unitInterval => 8 + 4 * (p.2 : ℝ) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have h2 : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : S2 × unitInterval => (p.1 : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  exact contMDiff_const.add (h1.smul h2)

/-- The vector from the centre of the shell to the image of `(x, s)` is `(8 + 4 s) x`. -/
theorem shellMap_sub (p : S2 × unitInterval) :
    shellMap p - shellCentre = (8 + 4 * (p.2 : ℝ)) • (p.1 : EuclideanSpace ℝ (Fin 3)) := by
  simp [shellMap]

/-- The image of `(x, s)` under the shell map lies at the distance `8 + 4 s` from the centre. -/
theorem norm_shellMap_sub (p : S2 × unitInterval) :
    ‖shellMap p - shellCentre‖ = 8 + 4 * (p.2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.2.1
  rw [shellMap_sub, norm_smul, norm_eq_of_mem_sphere p.1, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith)]

/-- The shell map is injective. -/
theorem shellMap_injective : Function.Injective shellMap := by
  intro p p' h
  have h1 : (p.2 : ℝ) = (p'.2 : ℝ) := by
    have := norm_shellMap_sub p
    rw [h, norm_shellMap_sub] at this
    linarith
  have h0 : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.2.1
  have h2 : (p.1 : EuclideanSpace ℝ (Fin 3)) = (p'.1 : EuclideanSpace ℝ (Fin 3)) := by
    have := shellMap_sub p
    rw [h, shellMap_sub, ← h1] at this
    exact (smul_right_injective _ (by linarith : (8 + 4 * (p.2 : ℝ)) ≠ 0) this).symm
  exact Prod.ext (Subtype.ext h2) (Subtype.ext h1)

/-- The point of the thickened sphere over a point `y` of the open shell `8 < ‖y - q‖ < 12`. -/
def shellLift (y : EuclideanSpace ℝ (Fin 3)) (hy : 8 < ‖y - shellCentre‖ ∧ ‖y - shellCentre‖ < 12) :
    S2 × unitInterval :=
  (⟨‖y - shellCentre‖⁻¹ • (y - shellCentre), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith [hy.1])]⟩,
    ⟨(‖y - shellCentre‖ - 8) / 4, by constructor <;> linarith [hy.1, hy.2]⟩)

/-- The shell map sends the point of the thickened sphere over `y` to `y`. -/
theorem shellMap_shellLift (y : EuclideanSpace ℝ (Fin 3))
    (hy : 8 < ‖y - shellCentre‖ ∧ ‖y - shellCentre‖ < 12) : shellMap (shellLift y hy) = y := by
  have h0 : ‖y - shellCentre‖ ≠ 0 := by linarith [hy.1]
  show shellCentre + (8 + 4 * ((‖y - shellCentre‖ - 8) / 4)) •
    (‖y - shellCentre‖⁻¹ • (y - shellCentre)) = y
  rw [smul_smul]
  have : (8 + 4 * ((‖y - shellCentre‖ - 8) / 4)) * ‖y - shellCentre‖⁻¹ = 1 := by
    field_simp
    ring
  rw [this, one_smul]
  abel

/-- The point over a point of the open shell lies strictly between the two boundary spheres. -/
theorem shellLift_mem_interior (y : EuclideanSpace ℝ (Fin 3))
    (hy : 8 < ‖y - shellCentre‖ ∧ ‖y - shellCentre‖ < 12) :
    0 < ((shellLift y hy).2 : ℝ) ∧ ((shellLift y hy).2 : ℝ) < 1 := by
  show 0 < (‖y - shellCentre‖ - 8) / 4 ∧ (‖y - shellCentre‖ - 8) / 4 < 1
  constructor <;> linarith [hy.1, hy.2]

/-- The lift of a smooth curve of the open shell is a smooth curve of the thickened sphere. -/
theorem contMDiff_shellLift {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (h : ∀ t, 8 < ‖c t - shellCentre‖ ∧ ‖c t - shellCentre‖ < 12) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) ∞ fun t => shellLift (c t) (h t) := by
  have hne : ∀ t, c t - shellCentre ≠ 0 := fun t h0 => by
    have := (h t).1
    rw [h0, norm_zero] at this
    linarith
  have hd : ContDiff ℝ ∞ fun t => c t - shellCentre := hc.sub contDiff_const
  have hn : ContDiff ℝ ∞ fun t => ‖c t - shellCentre‖ := hd.norm ℝ hne
  have h1 : ContDiff ℝ ∞ fun t => ‖c t - shellCentre‖⁻¹ • (c t - shellCentre) :=
    (hn.inv fun t => norm_ne_zero_iff.2 (hne t)).smul hd
  have h2 : ContDiff ℝ ∞ fun t => (‖c t - shellCentre‖ - 8) / 4 :=
    (hn.sub contDiff_const).div_const _
  exact (h1.contMDiff.codRestrict_sphere _).prodMk
    (contMDiff_unitInterval_mk h2 fun t => by constructor <;> linarith [(h t).1, (h t).2])

/-- Equal points of the open shell have the same point over them. -/
theorem shellLift_congr {y y' : EuclideanSpace ℝ (Fin 3)} (h : y = y')
    (hy : 8 < ‖y - shellCentre‖ ∧ ‖y - shellCentre‖ < 12)
    (hy' : 8 < ‖y' - shellCentre‖ ∧ ‖y' - shellCentre‖ < 12) :
    shellLift y hy = shellLift y' hy' := by
  subst h
  rfl

/-! ### The Hopf link in the thickened sphere -/

/-- The two circles of the Hopf link lie in the open shell `8 < ‖y - q‖ < 12`. -/
theorem hopfCurve_mem_shell (i : Fin 2) (t : ℝ) :
    8 < ‖Knot.hopfCurve i t - shellCentre‖ ∧ ‖Knot.hopfCurve i t - shellCentre‖ < 12 := by
  have hs := Real.sin_le_one t
  have hs' := Real.neg_one_le_sin t
  have hc := Real.cos_le_one t
  have hc' := Real.neg_one_le_cos t
  have hsc := Real.sin_sq_add_cos_sq t
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.lt_sqrt (by norm_num), Real.sqrt_lt' (by norm_num)]
  fin_cases i
  · simp [Knot.hopfCurve, shellCentre]
    constructor <;> nlinarith
  · simp [Knot.hopfCurve, shellCentre]
    constructor <;> nlinarith

/-- The Hopf link in the thickened sphere: the two circles `t ↦ (cos t, sin t, 0)` and
`t ↦ (1 + cos t, 0, sin t)` of `ℝ³`, in the polar coordinates around the point `q = (0, 10, 0)`
in which a point `y` with `8 < ‖y - q‖ < 12` is the point
`((y - q) / ‖y - q‖, (‖y - q‖ - 8) / 4)` of the thickened sphere. -/
def hopfS2 : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) 2 where
  toFun i t := shellLift (Knot.hopfCurve i t) (hopfCurve_mem_shell i t)
  contMDiff' i := contMDiff_shellLift (Knot.contDiff_hopfCurve i) _
  periodic' i t := shellLift_congr (Knot.periodic_hopfCurve i t) _ _
  mfderiv_ne_zero' i t := by
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    refine mfderiv_ne_zero_of_comp (g := shellMap) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ((contMDiff_shellMap.mdifferentiable hn) _)
      (((contMDiff_shellLift (Knot.contDiff_hopfCurve i)
        (hopfCurve_mem_shell i)).mdifferentiable hn) t) ?_
    have h1 : (shellMap ∘ fun t => shellLift (Knot.hopfCurve i t) (hopfCurve_mem_shell i t)) =
        Knot.hopfCurve i := funext fun s => shellMap_shellLift _ _
    rw [h1]
    exact mfderiv_ne_zero_of_hasDerivAt
      (((Knot.contDiff_hopfCurve i).differentiable (by simp)) t).hasDerivAt
      (Knot.deriv_hopfCurve_ne_zero i t)
  injective' i j s t h := by
    have h1 := congrArg shellMap h
    rw [shellMap_shellLift, shellMap_shellLift] at h1
    exact Knot.hopfCurve_injective h1

/-- The shell map sends the Hopf link of the thickened sphere to the Hopf link of `ℝ³`. -/
theorem shellMap_hopfS2 (i : Fin 2) (t : ℝ) : shellMap (hopfS2 i t) = Knot.hopfCurve i t :=
  shellMap_shellLift _ (hopfCurve_mem_shell i t)

/-- The Hopf link of the thickened sphere lies strictly between the two boundary spheres. -/
theorem hopfS2_mem_interior (i : Fin 2) (t : ℝ) :
    0 < ((hopfS2 i t).2 : ℝ) ∧ ((hopfS2 i t).2 : ℝ) < 1 :=
  shellLift_mem_interior _ (hopfCurve_mem_shell i t)

/-! ### The linking integral in the shell -/

/-- The Gauss linking integral of two components of a link of the thickened sphere, computed in
the shell, does not change under isotopy. -/
theorem linkingIntegral_shellMap_eq_of_isotopic {n : ℕ}
    {L L' : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S2 × unitInterval) n} (h : L.IsotopicB L')
    {i j : Fin n} (hij : i ≠ j) :
    Knot.linkingIntegral (fun t => shellMap (L i t)) (fun t => shellMap (L j t)) =
      Knot.linkingIntegral (fun t => shellMap (L' i t)) (fun t => shellMap (L' j t)) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact Knot.linkingIntegral_eq_of_contMDiff_family
    (F := fun u k t => shellMap (F u k t)) (fun k => contMDiff_shellMap.comp (hF k))
    (fun u k t => congrArg shellMap ((F u).periodic k t))
    (fun u k l s t hkl => ((F u).injective' k l s t (shellMap_injective hkl)).1) hij 0 1

/-- The two components of the Hopf link of the thickened sphere have Gauss linking integral
`-4π` in the shell, in either order. -/
theorem linkingIntegral_shellMap_hopfS2 {i j : Fin 2} (hij : i ≠ j) :
    Knot.linkingIntegral (fun t => shellMap (hopfS2 i t)) (fun t => shellMap (hopfS2 j t)) =
      -(4 * Real.pi) := by
  have h : ∀ k : Fin 2, (fun t => shellMap (hopfS2 k t)) = Knot.hopfCurve k :=
    fun k => funext fun t => shellMap_hopfS2 k t
  rw [h i, h j]
  exact Knot.linkingIntegral_hopfCurve hij

/-- Two components which are circles of latitude have Gauss linking integral `0` in the shell:
there they are coplanar. -/
theorem linkingIntegral_shellMap_stackedS2 (i j : Fin 2) :
    Knot.linkingIntegral (fun t => shellMap (stackedS2 i t))
      (fun t => shellMap (stackedS2 j t)) = 0 := by
  refine GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0) (fun s => ?_) (fun t => ?_)
  · simp [Knot.coords3_apply, shellMap, shellCentre, stackedS2, shadowLink, equator,
      latitude_coe]
  · simp [Knot.coords3_apply, shellMap, shellCentre, stackedS2, shadowLink, equator,
      latitude_coe]

/-- The Hopf link of the thickened sphere is not isotopic to two stacked equators, whatever the
labels: the linking number tells them apart. -/
theorem not_equivalent_hopfS2_stackedS2 : ¬ hopfS2.Equivalent stackedS2 := by
  rintro ⟨σ, h⟩
  have h1 := linkingIntegral_shellMap_eq_of_isotopic h (i := 0) (j := 1) (by decide)
  rw [linkingIntegral_shellMap_stackedS2] at h1
  have h2 : σ 0 ≠ σ 1 := fun e => by simpa using σ.injective e
  have h3 := linkingIntegral_shellMap_hopfS2 h2
  have h4 : Knot.linkingIntegral (fun t => shellMap (hopfS2.reindex σ 0 t))
      (fun t => shellMap (hopfS2.reindex σ 1 t)) = -(4 * Real.pi) := h3
  rw [h4] at h1
  linarith [Real.pi_pos]

end Virtual.Witnesses
