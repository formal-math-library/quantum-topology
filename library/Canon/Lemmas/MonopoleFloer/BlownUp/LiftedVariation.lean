/-
Variations of trajectories on the blow-up from variations of their triples in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.BoundedGauge
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVariation

/-!
# Variations from Coulomb gauge

In Coulomb gauge a point of the blow-up is a pair whose spinor is not zero.  So each variation of
the pairs belongs to exactly one tangent variation of the points.

## Main results

* `MonopoleFloer.eq_of_turnedVariation_eq`: the tangent variation is unique.
* `MonopoleFloer.exists_turnedVariation_eq`: smooth paths of variations.
* `MonopoleFloer.tendsToTangent_zero`: variations that tend to zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The inverse of a number of modulus one. -/
private theorem exp_neg_mul_I (r : ℝ) :
    Complex.exp ((-r : ℝ) * Complex.I) = (Complex.exp (r * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, Complex.ofReal_neg, neg_mul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The variations of pairs are additive in those of the points. -/
theorem turnedVariation_add (c : BlownUp Y) (θ : Y → ℝ) (V W : Tangent Y) :
    turnedVariation he u c θ (V + W) = turnedVariation he u c θ V + turnedVariation he u c θ W := by
  rw [turnedVariation, pushTangent_add, turnField_add]
  rfl

/-- The section of the variation zero. -/
theorem extendedSection_turnedVariation_zero (c : BlownUp Y) (θ : Y → ℝ) :
    extendedSection ((0 : Y → ℝ), turnedVariation he u c θ 0) = 0 := by
  rw [show turnedVariation he u c θ 0 = 0 by
    simpa using turnedVariation_add (he := he) (u := u) c θ 0 0]
  exact map_zero extendedSection

/-- Infinitesimal gauge transformations of the points are those of the pairs. -/
theorem turnedVariation_gaugeDirection_eq (hu0 : ∀ x, u x ≠ 0) (c : BlownUp Y) (θ f : Y → ℝ) :
    turnedVariation he u c θ (gaugeDirection (e := e) he u c f) = orbitDirection he u
      (c.gauge (e := e) he u fun y => Complex.exp (θ y * Complex.I)).toPair f := by
  rw [toPair_gauge, orbitDirection_gaugeField hu0]
  exact congrArg (turnField he u _)
    (pushTangent_gaugeDirection (he := he) ⟨c.form, 1 + c.radius, c.spinor⟩ f)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The tangent variation of a point in terms of that of its pair. -/
theorem liftTangent_turnField_turnedVariation (hu0 : ∀ x, u x ≠ 0) {c : BlownUp Y}
    (hc : IsConfiguration e c) {θ : Y → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {V : Tangent Y}
    (hV : IsTangent e c V) : liftTangent e ⟨c.form, 1 + c.radius, c.spinor⟩ (turnField he u
      (fun y => Complex.exp ((-θ y : ℝ) * Complex.I)) (turnedVariation he u c θ V)) = V := by
  have h0 : 0 < 1 + c.radius := by linarith [hc.2.1]
  have hg := exp_mem_gaugeGroup (f := fun y => -θ y) hθ.neg 1
  simp only [one_mul] at hg
  have h1 (y : Y) : Complex.exp (θ y * Complex.I) = (Complex.exp ((-θ y : ℝ) * Complex.I))⁻¹ := by
    rw [exp_neg_mul_I, inv_inv]
  rw [turnedVariation, funext h1, turnField_inv hu0 hg]
  exact liftTangent_pushTangent he (c := ⟨c.form, 1 + c.radius, c.spinor⟩)
    ⟨hc.1, h0.le, hc.2.2⟩ h0.ne' hV.1.2.continuous hV.2

/-- **Tangent variations are determined** by those of the pairs in Coulomb gauge. -/
theorem eq_of_turnedVariation_eq (hu0 : ∀ x, u x ≠ 0) {c : BlownUp Y} (hc : IsConfiguration e c)
    {θ : Y → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) {V W : Tangent Y} (hV : IsTangent e c V)
    (hW : IsTangent e c W) (h : turnedVariation he u c θ V = turnedVariation he u c θ W) :
    V = W := by
  rw [← liftTangent_turnField_turnedVariation (he := he) hu0 hc hθ hV, h,
    liftTangent_turnField_turnedVariation hu0 hc hθ hW]

variable {γ : ℝ → BlownUp Y} (hc : ∀ t, IsConfiguration e (γ t)) {θ : ℝ → Y → ℝ}
  (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ)

include hc hθ

/-- **Variations which belong to a smooth path** of variations of pairs. -/
theorem exists_turnedVariation_eq [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hγ : IsSmoothTangentPath (coordinates γ)) {k : ℝ → Field Y} (hk : IsSmoothFamily k) :
    ∃ V, IsTangentAlong e γ V ∧ ∀ t, turnedVariation he u (γ t) (θ t) (V t) = k t := by
  have h0 (t : ℝ) : 0 < 1 + (γ t).radius := by linarith [(hc t).2.1]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Y => Complex.exp ((-θ p.1 p.2 : ℝ) * Complex.I) :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)).comp_contMDiff hθ.neg
  have h2 : IsSmoothFamily fun t =>
      turnField he u (fun y => Complex.exp ((-θ t y : ℝ) * Complex.I)) (k t) :=
    ⟨hk.1, (isSmoothFamily_gaugeField he hu hu0 hk
      (G := fun t y => Complex.exp ((-θ t y : ℝ) * Complex.I)) h1
        fun t y => Complex.norm_exp_ofReal_mul_I _).2⟩
  have h3 := isTangentAlong_liftTangent (γ := fun t => ⟨(γ t).form, 1 + (γ t).radius,
    (γ t).spinor⟩) he ⟨hγ.1, contDiff_const.add hγ.2⟩ (fun t => ⟨(hc t).1, (h0 t).le, (hc t).2.2⟩)
      (fun t => (h0 t).ne') h2
  refine ⟨_, ⟨h3.1, fun t => ⟨(h3.2 t).1, (h3.2 t).2⟩⟩, fun t => ?_⟩
  have hg := exp_mem_gaugeGroup (FarTopology.InstantonClosed.contMDiff_slice hθ t) 1
  simp only [one_mul] at hg
  rw [turnedVariation, pushTangent_liftTangent (c := ⟨_, 1 + (γ t).radius, _⟩) (h0 t).ne']
  simp only [exp_neg_mul_I, turnField_inv hu0 hg]

/-- **Variations tend to zero** if those of the pairs in Coulomb gauge do. -/
theorem tendsToTangent_zero (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu0 : ∀ x, u x ≠ 0) {l : Filter ℝ} [l.IsCountablyGenerated] {c : BlownUp Y}
    (hc₀ : IsConfiguration e c) (hl : TendsToPoint e l γ c) {x : Field Y} (hx : IsSmoothField x)
    (hlx : TendsToField e l (fun t => ((γ t).gauge (e := e) he u fun y =>
      Complex.exp (θ t y * Complex.I)).toPair) x) {V : ℝ → Tangent Y} (hV : IsTangentAlong e γ V)
    (h : TendsToField e l (fun t => turnedVariation he u (γ t) (θ t) (V t)) 0) :
    TendsToTangent e l V 0 := by
  have hθt (t : ℝ) := FarTopology.InstantonClosed.contMDiff_slice hθ t
  have hg (t : ℝ) := exp_mem_gaugeGroup (hθt t) 1
  have hg' (t : ℝ) := exp_mem_gaugeGroup (f := fun y => -θ t y) (hθt t).neg 1
  simp only [one_mul] at hg hg'
  have hp {c : BlownUp Y} (hc : IsConfiguration e c) : IsSmoothField c.toPair :=
    ⟨hc.1.1, ((1 + c.radius) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  have hl' : TendsToPoint e l (fun t => ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩)
    ⟨c.form, 1 + c.radius, c.spinor⟩ := ⟨hl.1, hl.2.1.const_add 1, hl.2.2⟩
  have h0 (t : ℝ) : (γ t).toPair = gaugeField he u
      (fun y => Complex.exp ((-θ t y : ℝ) * Complex.I))
        ((γ t).gauge (e := e) he u fun y => Complex.exp (θ t y * Complex.I)).toPair := by
    simp only [← toPair_gauge, exp_neg_mul_I, gauge_inv_gauge hu0 (hg t)]
  have h1 (i : Fin 3) (k : ℕ) := exists_eventually_supSize_frameDeriv_le he (u := u)
    (f := fun t y => -θ t y) (fun t => (hθt t).neg) (fun t => hp ((hc t).gauge hn (hg t) hu0))
    (z' := fun t => (γ t).toPair) (fun t => hp (hc t)) hx (hp hc₀) hlx
      (tendsToField_blowDown he (γ := fun t => ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩)
        (c := ⟨c.form, 1 + c.radius, c.spinor⟩) (fun t => (hc t).1) hc₀.1 hl')
          (fun t => congrArg Prod.fst (h0 t)) i k
  have hV' (t : ℝ) : IsSmoothField (turnedVariation he u (γ t) (θ t) (V t)) :=
    isSmoothField_turnField hn (hg t) (isSmoothField_pushTangent
      (c := ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩) (hc t).1 (hV.2 t).1)
  have h2 := tendsToField_turnField_zero he hn hg'
    (exists_eventually_supSize_exp_le he (fun t => (hθt t).neg) h1) hV' h
  have h3 := tendsToTangent_liftTangent he
    (γ := fun t => ⟨(γ t).form, 1 + (γ t).radius, (γ t).spinor⟩)
    (c := ⟨c.form, 1 + c.radius, c.spinor⟩) (fun t => (hc t).1) hc₀.1
    (by linarith [hc₀.2.1] : 0 < 1 + c.radius).ne' hl'
      (fun t => isSmoothField_turnField hn (hg' t) (hV' t)) ⟨contMDiff_const, contMDiff_const⟩ h2
  simp only [liftTangent_turnField_turnedVariation hu0 (hc _) (hθt _) (hV.2 _)] at h3
  refine Eq.mp (congrArg (TendsToTangent e l V) ?_) h3
  simp [liftTangent]

end MonopoleFloer
