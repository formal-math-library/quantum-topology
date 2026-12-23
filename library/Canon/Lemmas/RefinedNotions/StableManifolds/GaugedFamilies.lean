/-
Points of the blow-up from pairs and gauge transformations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.BlownUp.MovingGauge
import Canon.Lemmas.MonopoleFloer.BlownUp.PointFamilies

/-!
# Families of pairs after gauge transformations

A pair with a spinor that is not zero records a point of the blow-up.  Here the pairs of a smooth
family are moved by gauge transformations `exp (i θ)` which depend on the parameters too.

## Main results

* `RefinedNotions.isSmoothFamily_gaugeField_exp`: the moved pairs are a smooth family.
* `RefinedNotions.tangentTimeDeriv_pairPoint_gaugeField`: the velocity of the points.
* `RefinedNotions.tendsToPoint_pairPoint_gaugeField`: their limits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten (direction)

noncomputable section

namespace RefinedNotions

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The gauge transformation `exp (i f)`. -/
theorem expI_mem_gaugeGroup {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
  simpa only [one_mul] using exp_mem_gaugeGroup hf 1

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **Gauge transformations which depend on parameters** carry smooth families of pairs to smooth
families. -/
theorem isSmoothFamily_gaugeField_exp (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {z : P → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {θ : P → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : P × Y => θ p.1 p.2) :
    IsSmoothFamily fun x => gaugeField he u (fun y => Complex.exp (θ x y * Complex.I)) (z x) := by
  have hθx (x : P) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ x) :=
    hθ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨contMDiff_pi_space.2 fun k => ?_, ?_⟩
  · refine ((contMDiff_pi_space.1 hz.1 k).sub ((contMDiff_const (c := (2 : ℝ))).mul
      (SeibergWitten.contMDiff_frameDeriv_family he k hθ))).congr fun p => ?_
    exact congrFun₂ (gaugeField_exp_fst (hθx p.1) (z p.1)) p.2 k
  · refine (((Real.contDiff_cos.contMDiff.comp hθ).smul hz.2).sub
      ((Real.contDiff_sin.contMDiff.comp hθ).smul (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        hz.2 (SeibergWitten.contMDiff_family_of_point
          (SeibergWitten.imQCLM.contMDiff.comp hn))))).congr fun p => ?_
    simp [gaugeField, SeibergWitten.spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul,
      SeibergWitten.imQCLM_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The variation below a turned variation. -/
theorem turnField_pushTangent (g : Y → ℂ) (c : BlownUp Y) (V : Tangent Y) :
    turnField he u g (pushTangent c V) =
      pushTangent (c.gauge (e := e) he u g) (turnTangent he u g V) :=
  Prod.ext rfl (funext fun _ => (SeibergWitten.spinorSMul_add _ _ _ _).trans (congrArg₂ (· + ·)
    (SeibergWitten.spinorSMul_smul _ _ _ _) (SeibergWitten.spinorSMul_smul _ _ _ _)))

variable (hu0 : ∀ x, u x ≠ 0)

include hu0

/-- A gauge transformation of a spinor that is not zero. -/
theorem gaugeField_snd_ne_zero {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y}
    (hx : x.2 ≠ 0) : (gaugeField he u g x).2 ≠ 0 := fun h => hx (funext fun y => norm_eq_zero.1
  ((SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
    (hg.2 y) _).symm.trans (norm_eq_zero.2 (congrFun h y))))

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The point which a pair records, after a gauge transformation. -/
theorem pairPoint_gaugeField {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (x : MonopoleFloer.Field Y) :
    pairPoint e (gaugeField he u g x) = (pairPoint e x).gauge (e := e) he u g := by
  have h := blowUp_gaugeField (he := he) hu0 hg x
  exact BlownUp.ext (congrArg BlownUp.form h :) (congrArg (fun c => BlownUp.radius c - 1) h :)
    (congrArg BlownUp.spinor h :)

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hn

/-- Turned variations are tangent to the blow-up. -/
theorem isTangent_turnTangent {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {c : BlownUp Y} {V : Tangent Y}
    (hV : IsTangent e c V) : IsTangent e (c.gauge (e := e) he u g) (turnTangent he u g V) :=
  (IsTangentAlong.gauge (γ := fun _ => c) hn hg hu0 (v := fun _ => V)
    ⟨⟨⟨hV.1.1.comp contMDiff_snd, hV.1.2.comp contMDiff_snd⟩, contDiff_const⟩, fun _ => hV⟩).2 0

variable [CompactSpace Y]

/-- **The velocity of the points** which pairs record after gauge transformations that depend on the
parameter. -/
theorem tangentTimeDeriv_pairPoint_gaugeField {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (h0 : ∀ t, (z t).2 ≠ 0) {θ : ℝ → Y → ℝ}
    (hθ : FarTopology.InstantonClosed.IsSmoothFamily θ) {c : BlownUp Y}
    (hc : IsConfiguration e c) (hzc : z 0 = c.toPair) {V : Tangent Y} (hV : IsTangent e c V)
    (hd : timeDeriv 1 z 0 + orbitDirection he u (z 0) (fun y => deriv (fun r => θ r y) 0) =
      pushTangent ⟨c.form, 1 + c.radius, c.spinor⟩ V) :
    tangentTimeDeriv (coordinates fun t => pairPoint e
      (gaugeField he u (fun y => Complex.exp (θ t y * Complex.I)) (z t))) 0 =
        turnTangent he u (fun y => Complex.exp (θ 0 y * Complex.I)) V := by
  have hg (t : ℝ) := expI_mem_gaugeGroup (FarTopology.InstantonClosed.contMDiff_slice hθ t)
  have h1 := timeDeriv_gaugeField_exp he hu0 hθ hz 0
  have h2 (x : MonopoleFloer.Field Y) (ν : Y → ℝ) :
      orbitDirection he u x (fun y => -ν y) = -orbitDirection he u x ν := by
    refine Prod.ext (funext₂ fun y k => ?_) (funext fun y => neg_smul _ _)
    have h3 : frameDeriv e k (fun y => -ν y) y = -frameDeriv e k ν y :=
      congrArg (· (e k y)) (mfderiv_neg (I := 𝓡 3) (f := ν) (x := y))
    simp [orbitDirection, h3]
  rw [h2, sub_neg_eq_add, orbitDirection_gaugeField hu0, ← turnField_add, hd,
    turnField_pushTangent] at h1
  have h4 := tangentTimeDeriv_scaledPoint he (isSmoothFamily_gaugeField_exp hn hz hθ)
    (fun r => gaugeField_snd_ne_zero hu0 (hg r) (h0 r)) (hc.gauge hn (hg 0) hu0)
    (by rw [toPair_gauge, ← hzc]) (isTangent_turnTangent hu0 hn (hg 0) hV) h1 1
  simp only [scaledPoint, one_mul] at h4
  exact h4

/-- **The limits of the points** which pairs record after gauge transformations. -/
theorem tendsToPoint_pairPoint_gaugeField {l : Filter ℝ} [l.IsCountablyGenerated]
    {z : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, IsSmoothField (z t)) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hx0 : x.2 ≠ 0) (h : TendsToField e l z x) {θ : ℝ → Y → ℝ}
    (hθ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ t)) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hθf : TendsSmoothly e l θ f) :
    TendsToPoint e l (fun t => pairPoint e
      (gaugeField he u (fun y => Complex.exp (θ t y * Complex.I)) (z t)))
        ((pairPoint e x).gauge (e := e) he u fun y => Complex.exp (f y * Complex.I)) := by
  have hg := expI_mem_gaugeGroup hf
  have h1 := tendsToField_gaugeField he hn (fun t => expI_mem_gaugeGroup (hθ t)) hg
    (isSupClose_exp he hθ hf ((tendsSmoothly_iff_isSupClose he hθ hf).1 hθf)) hz hx h
  have h2 := tendsToPoint_blowUp he
    (fun t => isSmoothField_gaugeField hn (expI_mem_gaugeGroup (hθ t)) (hz t))
    (isSmoothField_gaugeField hn hg hx) (gaugeField_snd_ne_zero hu0 hg hx0) h1
  rw [← pairPoint_gaugeField hu0 hg]
  exact ⟨h2.1, h2.2.1.sub_const 1, h2.2.2⟩

end RefinedNotions
