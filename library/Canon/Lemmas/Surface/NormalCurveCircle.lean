/-
A coordinate circle around an interior point of a surface, as a curve system.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Manifold.InteriorChart

/-!
# A coordinate circle as a curve system

Around an interior point `x` of a surface there is a closed curve of period `1` which is a curve
system with one curve (`Surface.IsCurveSystem`), is freely homotopic to the constant curve at `x`
(`Surface.LoopHomotopic`) and has the class `-(A² + A⁻²)` in the skein algebra: the circle of
radius `3/2` of a chart onto the whole plane which sends `x` to the origin.

## Main statements

* `Surface.exists_isCurveSystem_loopHomotopic_const`: the coordinate circle around an interior
  point.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **A coordinate circle around an interior point.**  Around an interior point `x` of a surface
there is a closed curve `δ` of period `1` which forms a curve system with one curve, is freely
homotopic to the constant curve at `x`, and has the class `-(A² + A⁻²)` in the skein algebra of
the surface. -/
theorem exists_isCurveSystem_loopHomotopic_const [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (A : Rˣ) {x : S} (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ δ : ℝ → S, IsCurveSystem (fun _ : Fin 1 => δ) ∧ LoopHomotopic δ (fun _ => x) ∧
      Skein.curveClass o R A (range δ) =
        -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          (1 : Skein.SkeinModule (Skein.thickenedOrientation o) R A)) := by
  obtain ⟨e, hxe, hex, -, het, he, hes, hint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) hx Filter.univ_mem
  have hmem : ∀ y, e.symm y ∈ e.source := fun y => e.map_target (by rw [het]; trivial)
  -- the inverse chart is a coordinate square
  have hloc : ∀ y, IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ e.symm y := fun y =>
    ⟨⟨e.symm.toPartialEquiv, e.symm.open_source, e.symm.open_target, hes.contMDiffOn,
      by simpa using he⟩, by simp [het], fun _ _ => rfl⟩
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) e.symm y) := fun y =>
    ((hloc y).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hinj : InjOn e.symm {y : EuclideanSpace ℝ (Fin 2) | ∀ k, |y k| ≤ 3} :=
    e.symm.injOn.mono fun y _ => by simp [het]
  have hsurj : Function.Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), by
      show Circle.exp (2 * Real.pi * (s / (2 * Real.pi))) = Circle.exp s
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  set c : C(Circle, S) := Skein.chartCircle e.symm hes.continuous with hc
  have hcexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => c (Circle.exp t) :=
    Skein.contMDiff_chartCircle_exp hes
  have hscale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * Real.pi * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨fun t => c (Circle.exp (2 * Real.pi * t)), ⟨fun _ => hcexp.comp hscale, fun _ t => ?_,
    fun _ t h0 => ?_, fun i j t t' h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩, ?_, ?_⟩
  · -- periodicity
    show c (Circle.exp (2 * Real.pi * (t + 1))) = c (Circle.exp (2 * Real.pi * t))
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · -- regularity
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => c (Circle.exp s))
        (2 * Real.pi * t) := hcexp.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) t :=
      hscale.mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => c (Circle.exp (2 * Real.pi * s))) t =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => c (Circle.exp s)) (2 * Real.pi * t)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) t) :=
      mfderiv_comp t h1 h2
    have h4 : ∀ w : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) t
        (w / (2 * Real.pi)) = w := fun w => by
      have hd : HasFDerivAt (fun s : ℝ => 2 * Real.pi * s)
          ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).const_mul (2 * Real.pi)
      rw [mfderiv_eq_fderiv, hd.fderiv]
      show 2 * Real.pi * (w / (2 * Real.pi)) = w
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    refine Skein.mfderiv_chartCircle_exp_ne_zero hes hbij (2 * Real.pi * t)
      (ContinuousLinearMap.ext fun w : ℝ => ?_)
    have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => c (Circle.exp s)) (2 * Real.pi * t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 2 * Real.pi * s) t (w / (2 * Real.pi))) = 0 :=
      congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡∂ 2)
        (c (Circle.exp (2 * Real.pi * t))) => L (w / (2 * Real.pi))) (h3.symm.trans h0)
    rw [h4 w] at h5
    exact h5
  · -- injectivity up to the period
    have h' : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * t') :=
      Skein.chartCircle_injective hes.continuous hinj h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
    refine ⟨-m, ?_⟩
    have h6 : 2 * Real.pi * (t' - (t + ((-m : ℤ) : ℝ))) = 0 := by
      push_cast
      linarith
    have h7 := (mul_eq_zero.1 h6).resolve_left Real.two_pi_pos.ne'
    linarith
  · exact hint _ (hmem _)
  · -- the homotopy to the constant curve, through the circles of smaller radius
    refine ⟨fun p => e.symm ((1 - p.1) • Skein.planeCircleAngle (2 * Real.pi * p.2)), ?_,
      fun t => ?_, fun t => ?_, fun u t => ?_⟩
    · have := Skein.contDiff_planeCircleAngle.continuous
      exact hes.continuous.comp (by fun_prop)
    · show e.symm ((1 - (0 : ℝ)) • Skein.planeCircleAngle (2 * Real.pi * t)) =
        e.symm (Skein.planeCircle (Circle.exp (2 * Real.pi * t)))
      rw [sub_zero, one_smul, Skein.planeCircle_exp]
    · show e.symm ((1 - (1 : ℝ)) • Skein.planeCircleAngle (2 * Real.pi * t)) = x
      rw [sub_self, zero_smul, ← hex, e.left_inv hxe]
    · show e.symm ((1 - u) • Skein.planeCircleAngle (2 * Real.pi * (t + 1))) =
        e.symm ((1 - u) • Skein.planeCircleAngle (2 * Real.pi * t))
      rw [← Skein.planeCircle_exp, ← Skein.planeCircle_exp, mul_add, mul_one, Circle.exp_add,
        Circle.exp_two_pi, mul_one]
  · -- the class
    have hr : range (fun t : ℝ => c (Circle.exp (2 * Real.pi * t))) = range c :=
      hsurj.range_comp c
    rw [hr]
    exact Skein.curveClass_range_chartCircle o R A hes hbij hinj
