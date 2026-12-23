/-
The Conley–Zehnder index of the orbit of a linear tube.
-/
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.EmbeddedContact.Index.PlanarShear
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFlow

/-!
# The index of the orbit of a linear tube

In a tube in which the Reeb flow is linear the Conley–Zehnder indices of the covers of the orbit, in
the frame of the tube, are those of this linear flow.

## Main results

* `SeibergWitten.SpinorFlow.hasOrbitIndex_orbit`: the indices.
* `SeibergWitten.SpinorFlow.orbit_nondegenerate`: covers that have an index are nondegenerate.
-/

open Complex EmbeddedContact Manifold Manifold3 SeibergWitten.VortexLine Set
open EmbeddedContact.Ends (modelDeriv)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexSurface (IsReebFrame)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

section Coordinates

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}

/-- The differential of the coordinates of a tube at the core. -/
private theorem modelDeriv_eq_sum (T : LinearTube e) (t σ : ℝ) (z : ℂ) :
    modelDeriv T (t, 0) (σ, z) =
      ∑ k, ![σ, z.re, z.im] k • (e k (T (t, 0)) : EuclideanSpace ℝ (Fin 3)) := by
  have h0 : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
  have h1 (k : Fin 3) : modelDeriv T (t, 0) (![(1, 0), (0, 1), (0, I)] k) = e k (T (t, 0)) := by
    refine Eq.trans ?_ (LinearTube.mfderiv_field h0 k)
    congr 1
    fin_cases k <;> simp [LinearTube.field, flow]
  have h2 : (σ, z) = ∑ k, ![σ, z.re, z.im] k • (![(1, 0), (0, 1), (0, I)] k : ℝ × ℂ) := by
    simp [Fin.sum_univ_three]
  rw [h2, map_sum]
  exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (h1 k))

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The part of a vector in the plane of the last two fields of the frame. -/
private def planePart (y : Y) (w : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨he.coeff 1 y w, he.coeff 2 y w⟩

private theorem planePart_modelDeriv (t σ : ℝ) (z : ℂ) :
    planePart he (T (t, 0)) (modelDeriv T (t, 0) (σ, z)) = z := by
  rw [modelDeriv_eq_sum]
  exact Complex.ext (he.coeff_sum_smul (mem_univ _) _ 1) (he.coeff_sum_smul (mem_univ _) _ 2)

private theorem exists_eq_modelDeriv (T : LinearTube e) (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    ∃ σ, w = modelDeriv T (t, 0) (σ, planePart he (T (t, 0)) w) := by
  refine ⟨he.coeff 0 (T (t, 0)) w, ?_⟩
  rw [modelDeriv_eq_sum]
  refine (he.coeff_sum_eq (fun _ => w) (mem_univ (T (t, 0)))).trans ?_
  exact Finset.sum_congr rfl fun k _ => by fin_cases k <;> rfl

private theorem planePart_add (y : Y) (s s' : ℝ) (w w' : EuclideanSpace ℝ (Fin 3)) :
    planePart he y (s • w + s' • w') = s * planePart he y w + s' * planePart he y w' := by
  let p (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := he.coeff k y
  have h (w : EuclideanSpace ℝ (Fin 3)) : planePart he y w = ⟨p 1 w, p 2 w⟩ := rfl
  rw [h, h, h]
  exact Complex.ext (by simp) (by simp)

variable {he} in
/-- The differential of the contact form along the core. -/
private theorem extDeriv_eq {o : Manifold.Orientation (𝓡 3) Y}
    {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
    (hα : IsReebFrame o he α v) {t : ℝ} (hv : v (T (t, 0)) = ![1, 0, 0])
    (w w' : EuclideanSpace ℝ (Fin 3)) : Manifold.extDeriv (𝓡 3) α (T (t, 0)) ![w, w'] =
      (planePart he (T (t, 0)) w).re * (planePart he (T (t, 0)) w').im -
        (planePart he (T (t, 0)) w).im * (planePart he (T (t, 0)) w').re := by
  obtain ⟨σ, h1⟩ := exists_eq_modelDeriv he T t w
  obtain ⟨σ', h2⟩ := exists_eq_modelDeriv he T t w'
  generalize planePart he (T (t, 0)) w = z at h1 ⊢
  generalize planePart he (T (t, 0)) w' = z' at h2 ⊢
  rw [h1, h2, modelDeriv_eq_sum, modelDeriv_eq_sum]
  refine (hα.extDeriv_apply _ _ _).trans ?_
  rw [hv]
  simp [cross_apply]

end Coordinates

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} (e : OrientedFrame o)
  {X : (y : Y) → TangentSpace (𝓡 3) y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y}

/-- In the frame given by `ψ` the linearised flow along the orbit is that of the tube. -/
private theorem exists_conjugate_flow (hα : IsReebFrame o e.isFrame α v) {T : LinearTube e.toFun}
    (hT : T.IsAdapted e.isFrame X v 0) (hψT : ∀ y ∈ T.orbit, ψ y = e.toFun 1 y) {k : ℕ} {m : ℤ}
    (h : HasOrbitIndex α J ψ T.orbit k m) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t) :
    ∃ (Φ' : ℝ → ℂ →L[ℝ] ℂ) (b : ℝ → ℂ) (s : ℝ) (P : ℂ →L[ℝ] ℂ), Continuous b ∧
      (∀ t, 0 < (b t).im) ∧ b (k * T.period) = b 0 ∧
      (∀ z, P z = (Φ s z).re + (Φ s z).im * b 0) ∧
      (∀ t z, Φ' t (P z) = (Φ (t + s) z).re + (Φ (t + s) z).im * b t) ∧
      (∀ z, Φ' (k * T.period) z = z → z = 0) ∧ conleyZehnderIndex Φ' (k * T.period) = m := by
  obtain ⟨-, -, hpos, -, hJ, φ, γ, τ, hφ, hγ, hC, hnd, hm⟩ := h
  have hv := hT.field_eq
  have hv0 (t : ℝ) : v (T (t, 0)) = ![1, 0, 0] := hv (t, 0) (by simpa using T.radius_pos)
  have hγ₀ := LinearTube.isReebOrbit hα hv
  have hmem (t : ℝ) : T (t, 0) ∈ T.orbit := ⟨(t, 0), rfl, rfl⟩
  have hC₀ : range (fun t : ℝ => T (t, 0)) = T.orbit := by
    refine (range_subset_iff.2 hmem).antisymm ?_
    rintro _ ⟨⟨t, z⟩, rfl, rfl⟩
    exact ⟨t, rfl⟩
  obtain ⟨rfl, a, ha⟩ := exists_shift hα.isContactForm hγ₀ hγ (hC.trans hC₀.symm)
  -- the second vector of the frame
  have hψ (t : ℝ) : planePart e.isFrame (T (t, 0)) (ψ (T (t, 0))) = 1 := by
    have h1 : ψ (T (t, 0)) = modelDeriv T (t, 0) (0, 1) := by
      rw [hψT _ (hmem t), modelDeriv_eq_sum]
      simp [Fin.sum_univ_three]
    rw [h1, planePart_modelDeriv]
  let b (t : ℝ) : ℂ := planePart e.isFrame (T (t, 0)) (J (T (t, 0)) (ψ (T (t, 0))))
  have hb (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
      Manifold.extDeriv (𝓡 3) α (T (t, 0)) ![w, J (T (t, 0)) (ψ (T (t, 0)))] =
        (planePart e.isFrame (T (t, 0)) w).re * (b t).im -
          (planePart e.isFrame (T (t, 0)) w).im * (b t).re := extDeriv_eq hα (hv0 t) _ _
  have hb' (t : ℝ) : Manifold.extDeriv (𝓡 3) α (T (t, 0))
      ![ψ (T (t, 0)), J (T (t, 0)) (ψ (T (t, 0)))] = (b t).im :=
    (hb t _).trans (by rw [hψ]; simp)
  have hb0 (t : ℝ) : 0 < (b t).im := (hpos _ (hmem t)).trans_eq (hb' t)
  have hbc : Continuous b := by
    have h1 := (contMDiff_frame_coeff_totalSpace e.isFrame).continuous.comp
      (hJ.comp_continuous hγ₀.2.1.1.continuous hmem)
    have h2 (t : ℝ) : b t = (b t).re + (b t).im * I := (re_add_im _).symm
    rw [funext h2]
    exact (continuous_ofReal.comp ((continuous_apply 1).comp h1)).add
      ((continuous_ofReal.comp ((continuous_apply 2).comp h1)).mul continuous_const)
  -- the linearised flow in both frames
  let c (t : ℝ) : ℂ := (I - (b (t + a)).re) / (b (t + a)).im
  refine ⟨_, c, a, (reCLM.smulRight (1 : ℂ) + imCLM.smulRight (c 0)).comp (Φ a), ?_,
    fun t => by simp [c, hb0 (t + a)], ?_, fun z => by simp, fun t z => ?_, hnd, hm⟩
  · have h1 : Continuous fun t => b (t + a) := hbc.comp (continuous_add_const a)
    exact (continuous_const.sub (continuous_ofReal.comp (continuous_re.comp h1))).div
      (continuous_ofReal.comp (continuous_im.comp h1)) fun t => ofReal_ne_zero.2 (hb0 _).ne'
  · have h1 : T (k * T.period + a, 0) = T (0 + a, 0) := by
      rw [add_comm, zero_add]
      exact hγ₀.2.2.1.nat_mul k a
    simp only [c, b]
    rw [h1]
  · set ζ := (reCLM.smulRight (1 : ℂ) + imCLM.smulRight (c 0)).comp (Φ a) z with hζ
    have h1 : planePart e.isFrame (T (a, 0)) (frameVector J ψ (T (a, 0)) ζ) = Φ a z := by
      refine (planePart_add e.isFrame _ ζ.re ζ.im (ψ (T (a, 0)))
        (J (T (a, 0)) (ψ (T (a, 0))))).trans ?_
      have h2 := (hb0 a).ne'
      rw [hψ]
      change _ + _ * b a = _
      apply Complex.ext
      · simp [hζ, c]
        field_simp
        ring
      · simp [hζ, c]
        field_simp
    obtain ⟨σ, h2⟩ := exists_eq_modelDeriv e.isFrame T a (frameVector J ψ (T (a, 0)) ζ)
    have h3 : φ t (T (a, 0)) = T (t + a, 0) := flow_trajectory hα.isContactForm hφ hγ₀.2.1 t a
    have h4 := (hb0 (t + a)).ne'
    rw [framedFlow_apply, ha, zero_add, h3, h2, h1, LinearTube.flowDifferential_eq hα hv hφ hΦ,
      add_comm a t]
    refine Complex.ext ((congrArg₂ (· / ·) (hb _ _) (hb' _)).trans ?_)
      ((congrArg₂ (· / ·) (extDeriv_eq hα (hv0 _) _ _) (hb' _)).trans ?_)
    · rw [planePart_modelDeriv]
      simp [c]
      field_simp
      ring
    · rw [planePart_modelDeriv, hψ]
      simp [c]
      field_simp

/-- **The index of the orbit of a linear tube** and its covers. -/
theorem hasOrbitIndex_orbit (hα : IsReebFrame o e.isFrame α v) {T : LinearTube e.toFun}
    (hT : T.IsAdapted e.isFrame X v 0) (hψT : ∀ y ∈ T.orbit, ψ y = e.toFun 1 y) {k : ℕ} {m : ℤ}
    (h : HasOrbitIndex α J ψ T.orbit k m) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t) :
    m = conleyZehnderIndex Φ (k * T.period) := by
  obtain ⟨Φ', b, s, P, hb, hb0, hbT, -, h1, -, rfl⟩ := exists_conjugate_flow e hα hT hψT h hΦ
  exact conleyZehnderIndex_eq_of_shift (mul_nonneg k.cast_nonneg T.period_pos.le)
    (LinearTube.continuous_flow hΦ) (LinearTube.injective_flow hΦ hΦ0)
    (LinearTube.flow_add_mul hΦ hΦ0 k) hb hb0 hbT h1

/-- A cover of the orbit of a linear tube that has an index is nondegenerate. -/
theorem orbit_nondegenerate (hα : IsReebFrame o e.isFrame α v) {T : LinearTube e.toFun}
    (hT : T.IsAdapted e.isFrame X v 0) (hψT : ∀ y ∈ T.orbit, ψ y = e.toFun 1 y) {k : ℕ} {m : ℤ}
    (h : HasOrbitIndex α J ψ T.orbit k m) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t) {z : ℂ}
    (hz : Φ (k * T.period) z = z) : z = 0 := by
  obtain ⟨Φ', b, s, P, -, hb0, hbT, hP, h1, h2, -⟩ := exists_conjugate_flow e hα hT hψT h hΦ
  have h3 := (hP z).symm.trans (h2 (P z) (by
    rw [h1, hP, add_comm _ s, LinearTube.flow_add_mul hΦ hΦ0 k, hz, hbT]))
  have h4 : (Φ s z).im = 0 := by simpa [(hb0 0).ne'] using congrArg im h3
  refine LinearTube.injective_flow hΦ hΦ0 s (Eq.trans ?_ (map_zero (Φ s)).symm)
  exact Complex.ext (by simpa [h4] using congrArg re h3) h4

end SeibergWitten.SpinorFlow
