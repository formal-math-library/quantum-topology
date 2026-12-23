/-
A family of complex structures on the unit disc and their Ricci potentials.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ConstantSymplectic
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciExists
import Canon.Lemmas.StatementNotions.Manifold.PrequantumDisc

/-!
# Complex structures on the unit disc

The linear maps `J t` of the plane, with the holomorphic coordinate `exp(t) a + √-1 exp(-t) b`, are
Kähler structures of the unit disc with the area form `da ∧ db`.  Their metrics are flat, so the
square of the norm of this coordinate gives the Ricci potentials.

## Main definitions

* `StatementNotions.PrequantumDisc.J`, `StatementNotions.PrequantumDisc.form`
* `StatementNotions.PrequantumDisc.square`: a multiple of it is the potential.

## Main results

* `StatementNotions.PrequantumDisc.exists_isRicciPotential`
* `StatementNotions.PrequantumDisc.isBivectorDecomposition`: Hitchin's tensor for the velocity of the
  family at zero.
-/

open FurtherTheory.Faithful Manifold MeasureTheory QuantumRep.SUn TopologicalSpace
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace StatementNotions.PrequantumDisc

/-- The complex structures of the disc. -/
def J (t : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-Real.exp (-(2 * t)) * v 1, Real.exp (2 * t) * v 0]
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun a p => by
        ext i
        fin_cases i <;> simp <;> ring }

theorem J_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    J t v = !₂[-Real.exp (-(2 * t)) * v 1, Real.exp (2 * t) * v 0] := rfl

/-- The holomorphic coordinate of the complex structure `J t`. -/
def coordinate (t : ℝ) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 1 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v _ => ⟨Real.exp t * v 0, Real.exp (-t) * v 1⟩
      invFun := fun z => !₂[Real.exp (-t) * (z 0).re, Real.exp t * (z 0).im]
      map_add' := fun p q => by
        ext i
        apply Complex.ext <;> simp <;> ring
      map_smul' := fun a p => by
        ext i
        apply Complex.ext <;> simp <;> ring
      left_inv := fun v => by
        ext i
        fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]
      right_inv := fun z => by
        ext i
        rw [Subsingleton.elim i 0]
        apply Complex.ext <;> simp [← mul_assoc, ← Real.exp_add] }

theorem coordinate_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    coordinate t v i = ⟨Real.exp t * v 0, Real.exp (-t) * v 1⟩ := rfl

theorem coordinate_J (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    coordinate t (J t v) i = Complex.I * coordinate t v i := by
  rw [coordinate_apply, coordinate_apply, J_apply]
  apply Complex.ext
  · simp [← mul_assoc, ← Real.exp_add]
    exact .inl (by ring_nf)
  · simp [← mul_assoc, ← Real.exp_add]
    exact .inl (by ring_nf)

/-- The holomorphic chart of the disc. -/
def chart (t : ℝ) : OpenPartialHomeomorph disc (Fin 1 → ℂ) :=
  (disc.openPartialHomeomorphSubtypeCoe ⟨⟨0, Metric.mem_ball_self one_pos⟩⟩).trans
    (coordinate t).toHomeomorph.toOpenPartialHomeomorph

theorem mem_source_chart (t : ℝ) (m : disc) : m ∈ (chart t).source := by
  simp [chart]

theorem isHolomorphicChart (t : ℝ) :
    IsHolomorphicChart (𝓡 2) (fun _ : disc => J t) (chart t) := by
  refine ⟨fun x _ a => ?_, fun z hz => contMDiffWithinAt_opens_iff.2
    (((coordinate t).symm.contDiff.contMDiff z).contMDiffWithinAt.congr (fun w hw => ?_) ?_)⟩
  · let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) a ∘L (coordinate t : _ →L[ℝ] _)
    have h1 : dComplex (𝓡 2) (fun y => chart t y a) x = L :=
      (hasMFDerivAt_restrict L.differentiableAt).mfderiv.trans L.fderiv
    refine ⟨(L.contDiff.comp_contMDiff contMDiff_subtype_val) x, fun v => ?_⟩
    rw [h1]
    exact coordinate_J t v a
  · exact ((coordinate t).symm_apply_apply _).symm.trans
      (congrArg (coordinate t).symm ((chart t).right_inv hw))
  · exact ((coordinate t).symm_apply_apply _).symm.trans
      (congrArg (coordinate t).symm ((chart t).right_inv hz))

/-- The area form, divided by `2π`. -/
def unitArea (_ : disc) (v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * π)⁻¹ * area v w

theorem exists_symplecticForm : ∃ σ : SymplecticForm (𝓡 2) disc,
    ∀ x v w, σ.toFun x ![v, w] = unitArea x v w := by
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ v w, φ ![v, w] = area v w := by
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v i => v i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ := Matrix.detRowAlternating.compLinearMap L
    have hf : ∀ m : Fin 2 → EuclideanSpace ℝ (Fin 2),
        f m = m 0 0 * m 1 1 - m 0 1 * m 1 0 := fun m =>
      Matrix.det_fin_two fun i => L (m i)
    have h : ∀ i j : Fin 2, Continuous fun m : Fin 2 → EuclideanSpace ℝ (Fin 2) => m i j :=
      fun i j => by
        have h0 : Continuous fun m : Fin 2 → EuclideanSpace ℝ (Fin 2) => m i := continuous_apply i
        exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp h0
    have hc : Continuous fun m : Fin 2 → EuclideanSpace ℝ (Fin 2) => f m :=
      (continuous_congr hf).2 (((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0)))
    refine ⟨⟨⟨f.toMultilinearMap, hc⟩, f.map_eq_zero_of_eq'⟩, fun v w => ?_⟩
    have h1 : f ![v, w] = v 0 * w 1 - v 1 * w 0 := hf ![v, w]
    exact h1.trans (by linear_combination -area_apply v w)
  have h1 : ∀ v w, ((2 * π)⁻¹ • φ) ![v, w] = (2 * π)⁻¹ * area v w := fun v w => by
    rw [ContinuousAlternatingMap.smul_apply, hφ, smul_eq_mul]
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_const_opens disc ((2 * π)⁻¹ • φ) fun v hv => by
    have h2 : ∀ w, area v w = 0 := fun w => by
      have h3 := (h1 v w).symm.trans (hv w)
      exact (mul_eq_zero.1 h3).resolve_left (by positivity)
    have h3 := h2 !₂[0, 1]
    have h4 := h2 !₂[1, 0]
    rw [area_apply] at h3 h4
    ext i
    fin_cases i
    · simpa using h3
    · simpa using h4
  exact ⟨σ, fun x v w => (congrArg (fun f => f x ![v, w]) hσ).trans (h1 v w)⟩

theorem isKahlerForm (t : ℝ) : IsKahlerForm (𝓡 2) (fun _ : disc => J t) unitArea := by
  obtain ⟨σ, hσ⟩ := exists_symplecticForm
  obtain ⟨hs, hc⟩ := isSmoothForm_and_extDeriv_eq_zero σ
  refine ⟨⟨σ.toFun, hs, hc, fun x v w => (hσ x v w).symm⟩, fun _ v => ?_, fun _ v w => ?_,
    fun _ v hv => ?_⟩
  · ext i
    fin_cases i <;> simp [J_apply, ← mul_assoc, ← Real.exp_add]
  · have h1 : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]
      simp
    refine congrArg ((2 * π)⁻¹ * ·) ?_
    rw [area_apply, area_apply, J_apply, J_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (v 0 * w 1 - v 1 * w 0) * h1
  · refine mul_pos (by positivity) ?_
    rw [area_apply, J_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      refine hv (PiLp.ext fun i => ?_)
      fin_cases i
      exacts [h.1, h.2]
    rcases h1 with h1 | h1
    · have := mul_pos (Real.exp_pos (2 * t)) (sq_pos_of_ne_zero h1)
      have := mul_nonneg (Real.exp_pos (-(2 * t))).le (sq_nonneg (v 1))
      nlinarith
    · have := mul_pos (Real.exp_pos (-(2 * t))) (sq_pos_of_ne_zero h1)
      have := mul_nonneg (Real.exp_pos (2 * t)).le (sq_nonneg (v 0))
      nlinarith

/-- The form `Ω = da ∧ db` on the disc. -/
def form (m : disc) : TangentSpace (𝓡 2) m →L[ℝ] TangentSpace (𝓡 2) m →L[ℝ] ℝ :=
  area

theorem form_eq (m : disc) (v w : EuclideanSpace ℝ (Fin 2)) :
    form m v w = 2 * π * unitArea m v w :=
  (mul_inv_cancel_left₀ (by positivity) _).symm

theorem exists_kahler (t : ℝ) : ∃ K : KahlerStructure (𝓡 2) form, K.J = fun _ => J t := by
  obtain ⟨σ, hσ⟩ := exists_symplecticForm
  exact FurtherNotions.HitchinOperator.exists_kahlerStructure (isKahlerForm t) σ hσ form_eq
    fun x => ⟨chart t, mem_source_chart t x, isHolomorphicChart t⟩

theorem exists_ricciForm {t : ℝ} {K : KahlerStructure (𝓡 2) form} (hK : K.J = fun _ => J t) :
    ∃ ric, IsRicciForm K ric := by
  have h1 : IsKahlerForm (𝓡 2) (fun x => K.J x) unitArea := hK ▸ isKahlerForm t
  have h2 : IsHolomorphicChart (𝓡 2) (fun x => K.J x) (chart t) := hK ▸ isHolomorphicChart t
  obtain ⟨D⟩ := FurtherNotions.HitchinOperator.nonempty_kahlerConnection (r := 1) K fun x =>
    ⟨chart t, mem_source_chart t x, h2,
      FurtherNotions.HitchinOperator.isKahlerFormOn_chartForm h1 form_eq h2⟩
  exact FurtherNotions.HitchinOperator.exists_isRicciForm D

theorem coe_chart_symm {t : ℝ} {z : Fin 1 → ℂ} (hz : z ∈ (chart t).target) :
    ((chart t).symm z).1 = (coordinate t).symm z :=
  ((coordinate t).symm_apply_apply _).symm.trans
    (congrArg (coordinate t).symm ((chart t).right_inv hz))

/-- The derivative of the inverse of the chart. -/
theorem mfderiv_chart_symm {t : ℝ} {z : Fin 1 → ℂ} (hz : z ∈ (chart t).target) :
    mfderiv 𝓘(ℝ, Fin 1 → ℂ) (𝓡 2) (chart t).symm z =
      ((coordinate t).symm : (Fin 1 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  mfderiv_eq_of_val (((isHolomorphicChart t).contMDiffOn_symm.contMDiffAt
    ((chart t).open_target.mem_nhds hz)).mdifferentiableAt (by simp))
      (((coordinate t).symm.hasFDerivAt (x := z)).hasMFDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((chart t).open_target.mem_nhds hz) fun _ => coe_chart_symm))

/-- The density of the area in the holomorphic chart is constant. -/
theorem logDensity_eq {t : ℝ} {z : Fin 1 → ℂ} (hz : z ∈ (chart t).target) :
    logDensity (𝓡 2) unitArea 0 (chart t).symm z = Real.log 2⁻¹ := by
  have h1 : (kahlerMatrix (𝓡 2) unitArea (chart t).symm z).det = 2⁻¹ := by
    have h2 : ∀ w : Fin 1 → ℂ, (coordinate t).symm w =
      !₂[Real.exp (-t) * (w 0).re, Real.exp t * (w 0).im] := fun _ => rfl
    have h3 : unitArea ((chart t).symm z) ((coordinate t).symm (Pi.single 0 1))
        ((coordinate t).symm (Complex.I • Pi.single 0 1)) = (2 * π)⁻¹ := by
      rw [unitArea, area_apply, h2, h2]
      simp [← Real.exp_add]
    have h4 : unitArea ((chart t).symm z) ((coordinate t).symm (Pi.single 0 1))
        ((coordinate t).symm (Pi.single 0 1)) = 0 := by
      rw [unitArea, area_apply, h2]
      simp
    rw [Matrix.det_fin_one, kahlerMatrix, Matrix.of_apply, mfderiv_chart_symm hz]
    refine (congrArg₂ (fun a b : ℝ => (π * (a - Complex.I * b) : ℂ)) h3 h4).trans ?_
    have h5 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    simp
  rw [logDensity, h1]
  simp

theorem ricciForm_eq_zero {t : ℝ} {K : KahlerStructure (𝓡 2) form} (hK : K.J = fun _ => J t)
    {ric} (h : IsRicciForm K ric) (x : disc) (v w : EuclideanSpace ℝ (Fin 2)) : ric x v w = 0 := by
  have h1 : IsKahlerForm (𝓡 2) (fun x => K.J x) unitArea := hK ▸ isKahlerForm t
  have h2 : IsHolomorphicChart (𝓡 2) (fun x => K.J x) (chart t) := hK ▸ isHolomorphicChart t
  have hz := (chart t).map_source (mem_source_chart t x)
  have h3 := FurtherNotions.HitchinOperator.ricciForm_eq h2 h1 form_eq hz h v w
  have h4 : logDensity (𝓡 2) unitArea 0 (chart t).symm =ᶠ[𝓝 (chart t x)] fun _ => Real.log 2⁻¹ :=
    Filter.eventually_of_mem ((chart t).open_target.mem_nhds hz) fun _ => logDensity_eq
  have h5 : fderiv ℝ (logDensity (𝓡 2) unitArea 0 (chart t).symm) =ᶠ[𝓝 (chart t x)] fun _ => 0 :=
    h4.fderiv.trans (.of_forall fun _ => by simp)
  rw [h5.fderiv_eq] at h3
  rw [(chart t).left_inv (mem_source_chart t x)] at h3
  simpa using h3

/-- The square of the norm of the holomorphic coordinate, up to a constant. -/
def square (c : ℝ) (t : ℝ) (m : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (2 * t) * (m 0 ^ 2 - c) + Real.exp (-(2 * t)) * (m 1 ^ 2 - c)

theorem contDiff_square (c t : ℝ) : ContDiff ℝ ∞ (square c t) := by
  have h : ∀ i, ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) => p i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_const.mul (((h 0).pow 2).sub contDiff_const)).add
    (contDiff_const.mul (((h 1).pow 2).sub contDiff_const))

theorem fderiv_square (c t : ℝ) (p v : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (square c t) p v =
    2 * (Real.exp (2 * t) * (p 0 * v 0) + Real.exp (-(2 * t)) * (p 1 * v 1)) := by
  have h : ∀ i, HasDerivAt (fun t : ℝ => (p + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  rw [← ((contDiff_square c t).differentiable (by simp) p).lineDeriv_eq_fderiv]
  refine (((((h 0).pow 2).sub_const c).const_mul (Real.exp (2 * t))).add
    ((((h 1).pow 2).sub_const c).const_mul (Real.exp (-(2 * t))))).deriv.trans ?_
  simp
  ring

theorem ddc_eq {t : ℝ} {K : KahlerStructure (𝓡 2) form} (hK : K.J = fun _ => J t) (a c : ℝ)
    {X Y : Π m : disc, TangentSpace (𝓡 2) m}
    (hX : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle (𝓡 2) disc))
    (hY : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 2) disc))
    (x : disc) : ddc K (fun m : disc => a * square c t m.1) X Y x = 4 * a * form x (X x) (Y x) := by
  let b (i : Fin 2) (m : EuclideanSpace ℝ (Fin 2)) : ℝ := ![-(2 * a) * m 1, 2 * a * m 0] i
  have h0 : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have h1 : ∀ y : disc, ∀ v : EuclideanSpace ℝ (Fin 2),
      -(id (mfderiv (𝓡 2) 𝓘(ℝ) (fun m : disc => a * square c t m.1) y (K.J y v)) : ℝ) =
        oneForm b y v := fun y v => by
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ) (fun m : disc => a * square c t m.1) y =
        a • fderiv ℝ (square c t) y.1 :=
      ((hasMFDerivAt_restrict ((contDiff_square c t).differentiable (by simp) y.1)).const_smul
        a).mfderiv
    rw [h2, hK, oneForm_apply]
    refine (congrArg (fun r : ℝ => -(a * r)) (fderiv_square c t y.1 (J t v))).trans ?_
    rw [J_apply]
    simp [b, dx, Fin.sum_univ_two]
    linear_combination (2 * a * (y.1 0 * v 1 - y.1 1 * v 0)) * h0
  have h2 : ∀ i, ContDiff ℝ ∞ (b i) := fun i => by
    fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h3 := dOneForm (a := b) hX hY (fun i => (h2 i).contDiffOn) x
  have h4 : ∀ v w : EuclideanSpace ℝ (Fin 2), ∑ i, (fderiv ℝ (b i) x.1 v * dx i w -
      fderiv ℝ (b i) x.1 w * dx i v) = 4 * a * area v w := fun v w => by
    have h5 : fderiv ℝ (b 0) x.1 = -(2 * a) • dx 1 := ((dx 1).hasFDerivAt.const_mul _).fderiv
    have h6 : fderiv ℝ (b 1) x.1 = (2 * a) • dx 0 := ((dx 0).hasFDerivAt.const_mul _).fderiv
    rw [Fin.sum_univ_two, h5, h6, area_apply]
    simp [dx]
    ring
  have h5 : ∀ Z : Π m : disc, TangentSpace (𝓡 2) m,
      (fun y => -(id (mfderiv (𝓡 2) 𝓘(ℝ) (fun m : disc => a * square c t m.1) y (K.J y (Z y))) :
        ℝ)) = fun y => oneForm b y (Z y) := fun Z => funext fun y => h1 y (Z y)
  refine Eq.trans ?_ (h3.trans (h4 (X x) (Y x)))
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (congrArg (fun f : disc → ℝ => (id (mfderiv (𝓡 2) 𝓘(ℝ) f x (X x)) : ℝ)) (h5 Y))
    (congrArg (fun f : disc → ℝ => (id (mfderiv (𝓡 2) 𝓘(ℝ) f x (Y x)) : ℝ)) (h5 X))) (h1 x _)

/-- The average of the square of a coordinate. -/
def meanSquare : ℝ :=
  ⨍ m in (disc : Set (EuclideanSpace ℝ (Fin 2))), m 0 ^ 2

theorem integrableOn_disc {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IntegrableOn f disc :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall

theorem integral_square_coord (i : Fin 2) :
    ∫ m in (disc : Set (EuclideanSpace ℝ (Fin 2))), (m i ^ 2 - meanSquare) = 0 := by
  have : IsFiniteMeasure (volume.restrict (disc : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt measure_ball_lt_top⟩
  have h1 := integral_sub_average (volume.restrict (disc : Set (EuclideanSpace ℝ (Fin 2))))
    fun m => m 0 ^ 2
  fin_cases i
  · exact h1
  · let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
    have h2 := e.measurePreserving.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding (fun m => m 0 ^ 2 - meanSquare) disc
    have h3 : e ⁻¹' disc = disc := (e.preimage_ball 0 1).trans (by rw [map_zero]; rfl)
    rw [h3] at h2
    exact h2.trans h1

theorem integral_square (t : ℝ) :
    ∫ m in (disc : Set (EuclideanSpace ℝ (Fin 2))), square meanSquare t m = 0 := by
  have h (i : Fin 2) : Continuous fun m : EuclideanSpace ℝ (Fin 2) => m i ^ 2 - meanSquare :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).sub continuous_const
  unfold square
  rw [integral_add ((integrableOn_disc (h 0)).const_mul _) ((integrableOn_disc (h 1)).const_mul _),
    integral_const_mul, integral_const_mul, integral_square_coord, integral_square_coord, mul_zero,
    mul_zero, add_zero]

theorem source_extChartAt (x : disc) : (extChartAt (𝓡 2) x).source = Set.univ := by
  rw [extChartAt_source]
  refine (OpenPartialHomeomorph.subtypeRestr_source _ _).trans ?_
  rw [chartAt_self_eq]
  rfl

theorem target_extChartAt (x : disc) : (extChartAt (𝓡 2) x).target = disc := by
  have h1 := (extChartAt (𝓡 2) x).image_source_eq_target
  rw [source_extChartAt, Set.image_univ] at h1
  exact h1.symm.trans Subtype.range_coe

theorem exists_map_liouville (vol : LiouvilleMeasure (𝓡 2) form) : ∃ b : ENNReal, b ≠ ⊤ ∧
    vol.μ.map Subtype.val = b • volume.restrict (disc : Set (EuclideanSpace ℝ (Fin 2))) := by
  let x : disc := ⟨0, Metric.mem_ball_self one_pos⟩
  have h1 := vol.map_chart x
  have h2 : ∀ y ∈ (disc : Set (EuclideanSpace ℝ (Fin 2))),
      mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) x).symm y =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    intro y hy
    rw [← target_extChartAt x] at hy
    have hval : (extChartAt (𝓡 2) x : disc → EuclideanSpace ℝ (Fin 2)) = Subtype.val := rfl
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hy
    rw [hval, mfderiv_opens_subtype_val, modelWithCornersSelf_coe, Set.range_id,
      mfderivWithin_univ] at h
    exact (ContinuousLinearMap.id_comp _).symm.trans h
  rw [source_extChartAt, target_extChartAt, Measure.restrict_univ] at h1
  let e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  refine ⟨ENNReal.ofReal √(Matrix.det fun i j => area (e i) (e j)), ENNReal.ofReal_ne_top,
    h1.trans ((withDensity_congr_ae ?_).trans (withDensity_const _))⟩
  filter_upwards [ae_restrict_mem disc.isOpen.measurableSet] with y hy
  rw [h2 y hy]
  rfl

/-- The Ricci potentials of the complex structures `J t` for the constant `n`. -/
def potential (n : ℕ) (t : ℝ) (m : disc) : ℝ :=
  -(n / 2) * square meanSquare t m

/-- **The Ricci potentials of the disc.** -/
theorem exists_isRicciPotential (n : ℕ) (t : ℝ) :
    ∃ (K : KahlerStructure (𝓡 2) form) (vol : LiouvilleMeasure (𝓡 2) form)
      (ric : Π m : disc, TangentSpace (𝓡 2) m →L[ℝ] TangentSpace (𝓡 2) m →L[ℝ] ℝ),
      K.J = (fun _ => J t) ∧ Integrable (potential n t) vol.μ ∧
        IsRicciPotential K vol n ric (potential n t) := by
  obtain ⟨K, hK⟩ := exists_kahler t
  obtain ⟨ric, hric⟩ := exists_ricciForm hK
  obtain ⟨vol⟩ := nonempty_liouvilleMeasure (I := 𝓡 2) (Ω := form)
  obtain ⟨b, hb, hvol⟩ := exists_map_liouville vol
  have h1 := contDiff_square meanSquare t
  have h2 : MeasurableEmbedding (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) :=
    .subtype_coe disc.isOpen.measurableSet
  have h3 : Integrable (square meanSquare t ∘ (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)))
      vol.μ :=
    h2.integrable_map_iff.1 (hvol ▸ (integrableOn_disc h1.continuous).smul_measure hb)
  refine ⟨K, vol, ric, hK, h3.const_mul _, ⟨hric, ?_, ?_, fun X Y hX hY x => ?_⟩⟩
  · exact (contDiff_const.mul h1).comp_contMDiff contMDiff_subtype_val
  · have h4 := h2.integral_map (μ := vol.μ) (square meanSquare t)
    rw [hvol, integral_smul_measure, integral_square, smul_zero] at h4
    exact (integral_const_mul _ _).trans (by rw [← h4, mul_zero])
  · have h4 : ddc K (potential n t) X Y x = _ := ddc_eq hK (-(n / 2)) meanSquare hX hY x
    refine (ricciForm_eq_zero hK hric x (X x) (Y x)).trans ?_
    rw [h4]
    ring

/-- The derivative at zero of the complex structures `J t`. -/
def shear (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * v 1, 2 * v 0]

theorem hasDerivAt_exp (c : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (c * t)) c 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp

theorem hasDerivAt_J (v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t => J t v) (shear v) 0 := by
  have h1 : (fun t => J t v) = fun t => Real.exp (-2 * t) • !₂[-v 1, 0] +
      Real.exp (2 * t) • !₂[0, v 0] := funext fun t => by
    rw [J_apply]
    ext i
    fin_cases i <;> simp
  rw [h1]
  refine (((hasDerivAt_exp (-2)).smul_const _).add ((hasDerivAt_exp 2).smul_const _)).congr_deriv ?_
  ext i
  fin_cases i <;> simp [shear]

theorem hasDerivAt_square (c : ℝ) (m : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t => square c t m) (2 * (m 0 ^ 2 - m 1 ^ 2)) 0 := by
  have h1 : (fun t => square c t m) = fun t => Real.exp (2 * t) * (m 0 ^ 2 - c) +
      Real.exp (-2 * t) * (m 1 ^ 2 - c) := funext fun t => by
    rw [square, neg_mul]
  rw [h1]
  refine (((hasDerivAt_exp 2).mul_const _).add ((hasDerivAt_exp (-2)).mul_const _)).congr_deriv ?_
  ring

theorem hasDerivAt_potential (n : ℕ) (m : disc) :
    HasDerivAt (fun t => potential n t m) (-n * (m.1 0 ^ 2 - m.1 1 ^ 2)) 0 :=
  ((hasDerivAt_square _ _).const_mul (-(n / 2 : ℝ))).congr_deriv (by ring)

/-- The derivatives of the potential of `J 0` along the coordinate fields. -/
theorem mvfderiv_potential (n : ℕ) (m : disc) (i : Fin 2) :
    (mvfderiv (𝓡 2) (potential n 0) m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (EuclideanSpace.single i 1) = -n * m.1 i := by
  have h1 := (contDiff_square meanSquare 0).differentiable (by simp) m.1
  refine (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
    ((mvfderiv_restrict (h1.const_mul (-(n / 2 : ℝ)))).trans (fderiv_const_mul h1 _))).trans ?_
  rw [smul_apply, fderiv_square]
  fin_cases i <;> simp <;> ring

/-- The functions `b` and `-a`. -/
def hamiltonian (i : Fin 2) (m : disc) : ℝ :=
  ![dx 1, -dx 0] i m.1

theorem contMDiff_hamiltonian (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (hamiltonian i) :=
  (![dx 1, -dx 0] i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp_contMDiff
    contMDiff_subtype_val

/-- The coordinate fields are the Hamiltonian vector fields of `b` and `-a`. -/
theorem area_single (m : disc) (i : Fin 2) :
    area (EuclideanSpace.single i 1) = mvfderiv (𝓡 2) (hamiltonian i) m := by
  refine Eq.trans (ContinuousLinearMap.ext fun v => (area_apply _ v).trans ?_)
    ((mvfderiv_restrict (![dx 1, -dx 0] i).differentiableAt).trans
      (![dx 1, -dx 0] i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).fderiv).symm
  fin_cases i <;> simp [dx]

/-- The coefficients of Hitchin's tensor on the disc. -/
def tensorCoef (i j : Fin 2) : ℂ :=
  !![1, -Complex.I; -Complex.I, -1] i j

/-- Hitchin's tensor at zero is `Z ⊗ Z` for `Z = ∂/∂a - √-1 ∂/∂b`. -/
theorem isBivectorDecomposition {G : LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)}
    (hG : IsContractedBivector (J 0) shear (complexCovector area) G) :
    IsBivectorDecomposition G (complexCovector area) (fun v w => area v w) tensorCoef
      fun i => EuclideanSpace.single i 1 := fun α Z => by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 2), α v =
      v 0 * α (EuclideanSpace.single 0 1) + v 1 * α (EuclideanSpace.single 1 1) := fun v => by
    have h2 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [h2]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hG.contract, h1 (shear Z), h1 (J 0 _), J_apply]
  simp [shear, area_apply, tensorCoef, Fin.sum_univ_two]
  linear_combination (0 : ℂ) * Complex.I_mul_I

end StatementNotions.PrequantumDisc

end
