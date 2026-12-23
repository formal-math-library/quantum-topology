import Canon.Lemmas.MonopoleFloer.BlownUp.ChartPoints
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.BlownUp.LiftedVariation
import Canon.Lemmas.MonopoleFloer.BlownUp.TransverseSections

/-!
# Derivatives of sections in Coulomb gauge

A section of the line bundle of a basepoint can be read on the triples of a path in Coulomb gauge.
Its derivative there is that along the variation of the point, up to the gauge transformation.

## Main results

* `MonopoleFloer.IsCoulombPath.eq_mul_deriv_section`: the derivative of a section on the triples.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair}

omit [T2Space Y] in
/-- **The derivative of a section in Coulomb gauge**: along the triples it is the derivative along
the variation of the point, up to the gauge transformation. -/
theorem IsCoulombPath.eq_mul_deriv_section
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hu0 : ∀ x, u x ≠ 0)
    (hγ : ∀ t, IsConfiguration e.toFun (γ t)) (hv : IsCoulombPath u γ θ v) {p : Y}
    {σ : BlownUp Y → ℂ} (hσ : IsBasepointSection e.toFun (direction e.isFrame u) p σ)
    {w : FrameFields e.isFrame SpinorPair} {W : Tangent Y} (hW : IsTangent e.toFun (γ 0) W)
    (hw : (extendedSection.symm ⇑w).2 = turnedVariation e.isFrame u (γ 0) (θ 0) W) {d : ℂ}
    (hd : HasDerivAt (fun t : ℝ =>
      σ (pairPoint e.toFun (extendedSection.symm ⇑(v 0 + t • w)).2)) d 0) :
    d = Complex.exp (θ 0 p * Complex.I) * deriv (fun r => σ ((γ 0).move r W)) 0 := by
  have hg := hv.mem_gaugeGroup 0
  set g : Y → ℂ := fun y => Complex.exp (θ 0 y * Complex.I)
  have hc := (hγ 0).gauge hn hg hu0
  set c := (γ 0).gauge (e := e.toFun) e.isFrame u g
  have hx : (extendedSection.symm ⇑(v 0)).2 = c.toPair := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  have hK : turnedVariation e.isFrame u (γ 0) (θ 0) W =
      pushTangent ⟨c.form, 1 + c.radius, c.spinor⟩ (turnTangent e.isFrame u g W) :=
    Prod.ext rfl (funext fun y => (SeibergWitten.spinorSMul_add _ _ _ _).trans
      (congrArg₂ (· + ·) (SeibergWitten.spinorSMul_smul _ _ _ _)
        (SeibergWitten.spinorSMul_smul _ _ _ _)))
  have hz (t : ℝ) : (extendedSection.symm ⇑(v 0 + t • w)).2 =
      c.toPair + t • pushTangent ⟨c.form, 1 + c.radius, c.spinor⟩
        (turnTangent e.isFrame u g W) := by
    rw [FrameFields.coe_add, FrameFields.coe_smul, map_add, map_smul, ← hx, ← hK, ← hw]
    rfl
  simp only [hz] at hd
  set K := pushTangent ⟨c.form, 1 + c.radius, c.spinor⟩ (turnTangent e.isFrame u g W)
  have hWs : IsTangent e.toFun c (turnTangent e.isFrame u g W) :=
    (IsTangentAlong.gauge hn hg hu0 (γ := fun _ => γ 0) (v := fun _ => W)
      ⟨⟨⟨hW.1.1.comp contMDiff_snd, hW.1.2.comp contMDiff_snd⟩, contDiff_const⟩, fun _ => hW⟩).2 0
  have hKs : IsSmoothField K :=
    isSmoothField_pushTangent (c := ⟨c.form, 1 + c.radius, c.spinor⟩) hc.1 hWs.1
  -- the spinor does not vanish for short times
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, c.toPair.2 y₀ ≠ 0 := by
    by_contra! h0
    exact smul_ne_zero (by linarith [hc.2.1]) (FurtherProofs.MonopoleKnot.spinor_ne_zero hc)
      (funext h0)
  obtain ⟨ε, hε, h0⟩ : ∃ ε > 0, ∀ t : ℝ, |t| ≤ ε → (c.toPair + t • K).2 ≠ 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, c.toPair.2 y₀ + t • K.2 y₀ ≠ 0 := by
      have h2 : Continuous fun t : ℝ => c.toPair.2 y₀ + t • K.2 y₀ := by fun_prop
      exact h2.continuousAt.eventually_ne (by simpa using hy₀)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨r / 2, half_pos hr, fun t ht h3 => h2 (y := t) ?_ (congrFun h3 y₀)⟩
    rw [Real.dist_0_eq_abs]
    linarith
  set ρ : ℝ → ℝ := fun t => ε * Real.sin (t / ε)
  have hρ : HasDerivAt ρ 1 0 := by
    have h1 := ((Real.hasDerivAt_sin (0 / ε)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).div_const ε)).const_mul ε
    simpa [hε.ne'] using h1
  have hρε (t : ℝ) : |ρ t| ≤ ε := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)
  have hρs : ContDiff ℝ ∞ ρ := by fun_prop
  have hZ : IsSmoothFamily fun t => c.toPair + ρ t • K := by
    have h1 := hρs.contMDiff.comp
      (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3) (n := ∞) (M := ℝ) (N := Y))
    exact ⟨(hc.isSmoothField_toPair.1.comp contMDiff_snd).add (h1.smul (hKs.1.comp contMDiff_snd)),
      (hc.isSmoothField_toPair.2.comp contMDiff_snd).add (h1.smul (hKs.2.comp contMDiff_snd))⟩
  have hZK : timeDeriv 1 (fun t => c.toPair + ρ t • K) 0 = K := by
    rw [timeDeriv_one]
    exact Prod.ext
      (funext fun y => ((hρ.smul_const (K.1 y)).const_add _).deriv.trans (one_smul _ _))
      (funext fun y => ((hρ.smul_const (K.2 y)).const_add _).deriv.trans (one_smul _ _))
  have h1 := isSmoothTangentPath_blowUp e.isFrame hZ fun t => h0 _ (hρε t)
  have h2 := tangentTimeDeriv_scaledPoint e.isFrame hZ (fun t => h0 _ (hρε t)) hc (by simp [ρ]) hWs
    hZK 1
  have h3 := hasDerivAt_section hσ (c := fun t => scaledPoint e.toFun 1 (c.toPair + ρ t • K))
    ⟨h1.1, contDiff_const.mul (h1.2.sub contDiff_const)⟩
  have h4 (x : Field Y) : scaledPoint e.toFun 1 x = pairPoint e.toFun x :=
    BlownUp.ext rfl (one_mul _) rfl
  rw [h2, h4, one_mul, show ρ 0 = 0 by simp [ρ], zero_smul, add_zero, pairPoint_toPair hc] at h3
  have h5 : HasDerivAt (fun t => σ (pairPoint e.toFun (c.toPair + ρ t • K))) ((1 : ℝ) • d) 0 :=
    hd.scomp_of_eq 0 hρ (by simp [ρ])
  simp only [h4] at h3
  have h6 (r : ℝ) : σ (c.move r (turnTangent e.isFrame u g W)) = g p * σ ((γ 0).move r W) := by
    rw [← gauge_move]
    exact hσ.apply_gauge hg (c := (γ 0).move r W) (isSmoothField_add_smul (hγ 0).1 hW.1 r)
  rw [← one_smul ℝ d, h5.unique h3, ← deriv_const_mul_field]
  exact congrArg (deriv · 0) (funext h6)

end MonopoleFloer
