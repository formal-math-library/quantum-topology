/-
Simple closed curves of a surface parametrised by the unit circle: the circle of a coordinate
square, and the vertical band over a simple closed curve.
-/
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.CurveLink
import Canon.Skein.CurveClass
import Mathlib.Topology.Homotopy.Contractible
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The circle of a coordinate square

A coordinate square of a surface `F` is a smooth map `ψ` of the plane into `F` with invertible
differential which is injective on the square `[-3, 3]²`.  The image of the circle of radius
`3/2` is a curve of `F` bounding a disc.  This file parametrises it by the unit circle and shows
that the parametrisation is a simple closed curve, smooth and regular as a function of the
angle, and freely homotopic to a constant map; its class in the skein algebra is
`-(A² + A⁻²)`.

## Main results

* `Skein.chartCircle ψ hψ`: the closed curve `z ↦ ψ (3/2 · z)`.
* `Skein.range_chartCircle`: its image is the image under `ψ` of the circle of radius `3/2`.
* `Skein.chartCircle_injective`, `Skein.contMDiff_chartCircle_exp`,
  `Skein.mfderiv_chartCircle_exp_ne_zero`: it is a simple closed curve, smooth and regular.
* `Skein.nullhomotopic_chartCircle`: it is freely homotopic to a constant map.
* `Skein.curveClass_range_chartCircle`: its class is `-(A² + A⁻²)`.
* `Skein.aeval_curveClass_range_chartCircle`: in every representation, the Chebyshev polynomial
  `T_N` of its class is `(-1) ^ N · 2`, for `N` the order of `A ^ 2`.

The last section is about every simple closed curve `γ : C(Circle, F)`, injective, smooth and
regular as a function of the angle, with values in the interior.

* `Skein.coe_ofSet_range_prod_Icc`: the vertical band over `γ` is a framed link.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-! ### The circle of radius `3/2` of the plane -/

/-- The circle of radius `3/2` of the plane as a function of the angle. -/
noncomputable def planeCircleAngle (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 / 2 * Real.cos t, 3 / 2 * Real.sin t]

/-- The circle of radius `3/2` is a smooth function of the angle. -/
theorem contDiff_planeCircleAngle : ContDiff ℝ ∞ planeCircleAngle := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin

/-- The circle of radius `3/2` is a regular curve: its velocity does not vanish. -/
theorem fderiv_planeCircleAngle_ne_zero (t : ℝ) : fderiv ℝ planeCircleAngle t 1 ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ planeCircleAngle t :=
    contDiff_planeCircleAngle.differentiable (by simp) t
  have key : ∀ i : Fin 2, HasDerivAt (fun s : ℝ => planeCircleAngle s i) 0 t := by
    intro i
    have h := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp t
      hd.hasFDerivAt).hasDerivAt
    rw [ContinuousLinearMap.comp_apply, h0, map_zero] at h
    exact h
  have h0' : HasDerivAt (fun s : ℝ => 3 / 2 * Real.cos s) (3 / 2 * -Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_mul _
  have h1' : HasDerivAt (fun s : ℝ => 3 / 2 * Real.sin s) (3 / 2 * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul _
  have e0 : (3 / 2 * -Real.sin t : ℝ) = 0 := h0'.unique (key 0)
  have e1 : (3 / 2 * Real.cos t : ℝ) = 0 := h1'.unique (key 1)
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- The circle of radius `3/2` of the plane, run by the points of the unit circle. -/
noncomputable def planeCircle (z : Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im]

/-- The parametrisation of the circle of radius `3/2` by the unit circle is continuous. -/
theorem continuous_planeCircle : Continuous planeCircle := by
  unfold planeCircle
  fun_prop

/-- At the point of angle `t` of the unit circle, the parametrisation of the circle of radius
`3/2` takes the value of the parametrisation by the angle. -/
theorem planeCircle_exp (t : ℝ) : planeCircle (Circle.exp t) = planeCircleAngle t := by
  unfold planeCircle planeCircleAngle
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The parametrisation by the unit circle takes its values on the circle of radius `3/2`. -/
theorem planeCircle_mem_sphere (z : Circle) :
    planeCircle z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  rw [mem_sphere_three_halves_iff]
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have := Complex.normSq_apply (z : ℂ)
    rw [Circle.normSq_coe] at this
    exact this.symm
  show 3 / 2 * (z : ℂ).re * (3 / 2 * (z : ℂ).re) + 3 / 2 * (z : ℂ).im * (3 / 2 * (z : ℂ).im) =
    9 / 4
  nlinarith

/-- The parametrisation by the unit circle covers the circle of radius `3/2`. -/
theorem range_planeCircle :
    Set.range planeCircle = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact planeCircle_mem_sphere z
  · intro hx
    rw [mem_sphere_three_halves_iff] at hx
    have hn : ‖(⟨2 / 3 * x 0, 2 / 3 * x 1⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
      show 2 / 3 * x 0 * (2 / 3 * x 0) + 2 / 3 * x 1 * (2 / 3 * x 1) = 1 ^ 2
      nlinarith
    refine ⟨⟨⟨2 / 3 * x 0, 2 / 3 * x 1⟩, by simpa [Submonoid.unitSphere] using hn⟩, ?_⟩
    ext k
    fin_cases k
    · show 3 / 2 * (2 / 3 * x 0) = x 0
      ring
    · show 3 / 2 * (2 / 3 * x 1) = x 1
      ring

/-- The parametrisation of the circle of radius `3/2` by the unit circle is injective. -/
theorem planeCircle_injective : Function.Injective planeCircle := by
  intro z w h
  have h0 : 3 / 2 * (z : ℂ).re = 3 / 2 * (w : ℂ).re :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 : 3 / 2 * (z : ℂ).im = 3 / 2 * (w : ℂ).im :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  refine Circle.ext (Complex.ext ?_ ?_)
  · linarith
  · linarith

/-- The circle of radius `3/2` lies in the square `[-3, 3]²`. -/
theorem abs_planeCircle_le (z : Circle) (k : Fin 2) : |planeCircle z k| ≤ 3 := by
  have hre := Complex.abs_re_le_norm (z : ℂ)
  have him := Complex.abs_im_le_norm (z : ℂ)
  rw [Circle.norm_coe] at hre him
  fin_cases k
  · show |3 / 2 * (z : ℂ).re| ≤ 3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith
  · show |3 / 2 * (z : ℂ).im| ≤ 3
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith

/-! ### The circle of a coordinate square -/

/-- The circle of radius `3/2` of a coordinate square `ψ`, as a closed curve of the surface:
the point `z` of the unit circle goes to `ψ (3/2 · z)`. -/
noncomputable def chartCircle (ψ : EuclideanSpace ℝ (Fin 2) → F) (hψ : Continuous ψ) :
    C(Circle, F) where
  toFun z := ψ (planeCircle z)
  continuous_toFun := hψ.comp continuous_planeCircle

/-- The image of the circle of a coordinate square `ψ` is the image under `ψ` of the circle of
radius `3/2`. -/
theorem range_chartCircle (ψ : EuclideanSpace ℝ (Fin 2) → F) (hψ : Continuous ψ) :
    Set.range (chartCircle ψ hψ) =
      ψ '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  rw [← range_planeCircle, ← Set.range_comp]
  rfl

/-- The circle of a map `ψ` that is injective on the square `[-3, 3]²` is a simple curve. -/
theorem chartCircle_injective {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : Continuous ψ)
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) : Function.Injective (chartCircle ψ hψ) := by
  intro z w h
  exact planeCircle_injective (hinj (abs_planeCircle_le z) (abs_planeCircle_le w) h)

/-- The circle of a coordinate square bounds a disc: it is freely homotopic to the constant map
at the image of the origin, through the circles of smaller radius. -/
theorem nullhomotopic_chartCircle (ψ : EuclideanSpace ℝ (Fin 2) → F) (hψ : Continuous ψ) :
    (chartCircle ψ hψ).Nullhomotopic := by
  refine ⟨ψ 0, ⟨{
    toFun := fun p => ψ ((1 - (p.1 : ℝ)) • planeCircle p.2)
    continuous_toFun := hψ.comp (by
      have := continuous_planeCircle
      fun_prop)
    map_zero_left := fun z => by simp [chartCircle]
    map_one_left := fun z => by simp }⟩⟩

/-- As a function of the angle, the circle of a coordinate square `ψ` is `ψ` composed with the
circle of radius `3/2` of the plane. -/
theorem chartCircle_exp (ψ : EuclideanSpace ℝ (Fin 2) → F) (hψ : Continuous ψ) :
    (fun t : ℝ => chartCircle ψ hψ (Circle.exp t)) = ψ ∘ planeCircleAngle := by
  funext t
  show ψ (planeCircle (Circle.exp t)) = ψ (planeCircleAngle t)
  rw [planeCircle_exp]

/-- The circle of a smooth map `ψ` of the plane into the surface is a smooth function of the
angle. -/
theorem contMDiff_chartCircle_exp {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => chartCircle ψ hψ.continuous (Circle.exp t)) := by
  rw [chartCircle_exp]
  exact hψ.comp contDiff_planeCircleAngle.contMDiff

/-- The circle of a smooth map `ψ` with invertible differential is a regular curve: its
differential in the angle does not vanish. -/
theorem mfderiv_chartCircle_exp_ne_zero {ψ : EuclideanSpace ℝ (Fin 2) → F}
    (hψ : ContMDiff (𝓡 2) I ∞ ψ) (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => chartCircle ψ hψ.continuous (Circle.exp t)) t ≠ 0 := by
  intro h0
  have hcm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) planeCircleAngle t :=
    contDiff_planeCircleAngle.contMDiff.mdifferentiableAt (by simp)
  have hψm : MDifferentiableAt (𝓡 2) I ψ (planeCircleAngle t) := hψ.mdifferentiableAt (by simp)
  rw [chartCircle_exp, mfderiv_comp t hψm hcm] at h0
  have h1 : mfderiv (𝓡 2) I ψ (planeCircleAngle t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) planeCircleAngle t (1 : ℝ)) = 0 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace I _ => L (1 : ℝ)) h0
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) planeCircleAngle t (1 : ℝ) = 0 :=
    (hbij (planeCircleAngle t)).1 (h1.trans (map_zero _).symm)
  rw [mfderiv_eq_fderiv] at h2
  exact fderiv_planeCircleAngle_ne_zero t h2

/-- **A curve bounding a disc.**  The class in the skein algebra of the circle of a coordinate
square is `-(A² + A⁻²)` times the unit. -/
theorem curveClass_range_chartCircle [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    curveClass o R A (Set.range (chartCircle ψ hψ.continuous)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : SkeinModule (thickenedOrientation o) R A)) := by
  rw [range_chartCircle,
    curveClass_of_exists_bands o R A (SkeinModule.exists_isBandFamily_circle_chart hψ hbij hinj)]
  exact SkeinModule.mk_ofSet_circle_chart _ R A hψ hbij hinj

/-- **A curve bounding a disc, for every representation.**  Every representation `ρ` of the skein
algebra sends the class of the circle of a coordinate square to the scalar `-(A² + A⁻²)`, so that
`T_N (ρ [γ]) = (-1) ^ N · 2`, where `T_N` is the Chebyshev polynomial with `T_0 = 2` and `N` is
the order of `A ^ 2`. -/
theorem aeval_curveClass_range_chartCircle [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) (A : ℂˣ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V)
    {ψ : EuclideanSpace ℝ (Fin 2) → F} (hψ : ContMDiff (𝓡 2) I ∞ ψ)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) I ψ x))
    (hinj : Set.InjOn ψ {x | ∀ k, |x k| ≤ 3}) :
    Polynomial.aeval (ρ (curveClass o ℂ A (Set.range (chartCircle ψ hψ.continuous))))
        (Polynomial.Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))) =
      ((-1) ^ orderOf ((A : ℂ) ^ 2) * 2 : ℂ) • (1 : Module.End ℂ V) := by
  have hab : (A : ℂ) * (A : ℂ) * (((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  have ha : ((A : ℂ) * (A : ℂ)) ^ orderOf ((A : ℂ) ^ 2) = 1 := by
    rw [← sq]
    exact pow_orderOf_eq_one _
  have hb : (((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) ^ orderOf ((A : ℂ) ^ 2) = 1 := by
    have h := congrArg (fun z : ℂ => z ^ orderOf ((A : ℂ) ^ 2)) hab
    simp only [mul_pow, one_pow] at h
    rw [← mul_pow, ← mul_pow, ha, one_mul] at h
    exact h
  rw [curveClass_range_chartCircle o ℂ A hψ hbij hinj, map_neg, map_smul, map_one, ← neg_smul,
    ← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    Algebra.algebraMap_eq_smul_one, Polynomial.Chebyshev.C_eval_neg,
    Polynomial.Chebyshev.eval_C_add_of_mul_eq_one hab, ha, hb, one_add_one_eq_two]

/-! ### The vertical band over a simple closed curve -/

/-- The product of a simple closed curve of the surface, parametrised by the unit circle, with
a segment of heights is swept out by a family of bands. -/
theorem exists_isBandFamily_range_prod_Icc [IsManifold I ∞ F] (γ : C(Circle, F))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) {a b : ℝ} (hab : a < b) :
    ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      Set.range γ ×ˢ Set.Icc a b = bandSet β := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => 2 * Real.pi * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hc : (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) =
      (fun t : ℝ => γ (Circle.exp t)) ∘ (fun t : ℝ => 2 * Real.pi * t) := rfl
  obtain ⟨k, β, hβ, hset⟩ := exists_isBandFamily_iUnion_prod_Icc (I := I)
    (γ := fun (_ : Fin 1) (t : ℝ) => γ (Circle.exp (2 * Real.pi * t)))
    (a := fun _ => a) (b := fun _ => b) (fun _ => hab) (fun _ => hsm.comp hlin)
    (fun _ t => by
      show γ (Circle.exp (2 * Real.pi * (t + 1))) = γ (Circle.exp (2 * Real.pi * t))
      rw [mul_add, mul_one, Circle.exp_add_two_pi])
    (fun _ t h0 => by
      rw [hc, mfderiv_comp t (hsm.mdifferentiableAt (by simp))
        (hlin.mdifferentiableAt (by simp))] at h0
      have h1 : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ)) = 0 :=
        congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace I _ => L (1 : ℝ)) h0
      have hd : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h2' : fderiv ℝ (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) = 2 * Real.pi :=
        fderiv_apply_one_eq_deriv.trans hd.deriv
      have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) =
          (2 * Real.pi) • (1 : ℝ) := by
        rw [mfderiv_eq_fderiv, smul_eq_mul, mul_one]
        exact h2'
      rw [h2] at h1
      have h3 : (2 * Real.pi) •
          mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) (1 : ℝ) = 0 :=
        ((mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t)).map_smul
          (2 * Real.pi) (1 : ℝ)).symm.trans h1
      have h4 : mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) (2 * Real.pi * t) (1 : ℝ) = 0 :=
        (smul_eq_zero.1 h3).resolve_left hπ.ne'
      exact hreg (2 * Real.pi * t) (ContinuousLinearMap.ext_ring h4))
    (fun _ t t' h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj h)
      refine ⟨-m, ?_⟩
      have : 2 * Real.pi * (t' + m - t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hπ.ne'
      · push_cast
        linarith)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ t => hint _)
  refine ⟨k, β, hβ, ?_⟩
  rw [← hset, Set.iUnion_const]
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨t / (2 * Real.pi), ?_⟩
    show γ (Circle.exp (2 * Real.pi * (t / (2 * Real.pi)))) = γ (Circle.exp t)
    rw [mul_div_cancel₀ _ hπ.ne']
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩

/-- The vertical band over a simple closed curve is a framed link: the framed link of the
thickened surface given by the product of the curve with a segment of heights has this product
as its underlying set. -/
theorem coe_ofSet_range_prod_Icc [IsManifold I ∞ F] [T2Space F] (γ : C(Circle, F))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) {a b : ℝ} (hab : a < b) :
    ((FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (Set.range γ ×ˢ Set.Icc a b) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) = Set.range γ ×ˢ Set.Icc a b :=
  FramedLink.coe_ofSet (exists_isBandFamily_range_prod_Icc γ hinj hsm hreg hint hab)

end Skein
