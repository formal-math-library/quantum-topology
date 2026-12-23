/-
The twist along the disc of a small horizontal circle of a box, in the model of the ring.
-/
import Canon.Lemmas.StatementNotions.BlowDown.TwistedTangle
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.RingCoreTwist

/-!
# The model chart of a round circle

An affine chart carries the ring of the cube to the horizontal circle of radius `r` about
`(x₀, 0, z₀)` in a box, the sense of the depth following the sign `ε`.  Off a shell about the
wall of the cylinder it carries the twist of the ring to the twist of `-ε` turns.

## Main definitions

* `StatementNotions.BlowDown.modelPoint`, `modelCoord`: the chart and its inverse.
* `StatementNotions.BlowDown.ringZone`: the shell.
* `StatementNotions.BlowDown.modelTube`: the tube of the circle, read in the model.

## Main results

* `StatementNotions.BlowDown.ringTwist_eventuallyEq`
-/

open Set Filter Topology
open Real (smoothTransition)
open scoped ContDiff
open FiniteTypeFoundations

noncomputable section

namespace StatementNotions.BlowDown

/-- The point of the box over a point of the model of the ring. -/
def modelPoint (ε : ℤ) (x₀ r z₀ h : ℝ) (q : Space) : ℝ × ℝ × ℝ :=
  (x₀ + 2 * r * q 0, 2 * r * q 2, z₀ - ε * (12 * h * q 1))

/-- The point of the model over a point of the box. -/
def modelCoord (ε : ℤ) (x₀ r z₀ h : ℝ) (p : ℝ × ℝ × ℝ) : Space :=
  !₂[(p.1 - x₀) / (2 * r), -(ε * (p.2.2 - z₀)) / (12 * h), p.2.1 / (2 * r)]

/-- The shell about the wall of the cylinder over the circle, with the tube of the circle. -/
def ringZone (x₀ r z₀ h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | r ^ 2 / 4 ≤ (p.1 - x₀) ^ 2 + p.2.1 ^ 2 ∧ (p.1 - x₀) ^ 2 + p.2.1 ^ 2 ≤ 16 * r ^ 2 / 9 ∧
    |p.2.2 - z₀| ≤ 2 * h}

variable {ε : ℤ} {x₀ r z₀ h : ℝ}

/-- The chart and its inverse, on the model. -/
theorem modelCoord_modelPoint (hε : ε = 1 ∨ ε = -1) (hr : r ≠ 0) (hh : h ≠ 0) (q : Space) :
    modelCoord ε x₀ r z₀ h (modelPoint ε x₀ r z₀ h q) = q := by
  have : (ε : ℝ) * ε = 1 := mod_cast mul_self_eq_one_iff.2 hε
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [modelCoord, modelPoint] <;> field_simp; linear_combination q 1 * this

/-- The chart and its inverse, on the box. -/
theorem modelPoint_modelCoord (hε : ε = 1 ∨ ε = -1) (hr : r ≠ 0) (hh : h ≠ 0)
    (p : ℝ × ℝ × ℝ) : modelPoint ε x₀ r z₀ h (modelCoord ε x₀ r z₀ h p) = p := by
  have : (ε : ℝ) * ε = 1 := mod_cast mul_self_eq_one_iff.2 hε
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [modelCoord, modelPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> field_simp
  · ring
  · linear_combination (p.2.2 - z₀) * this

/-- The chart is smooth. -/
theorem contDiff_modelPoint : ContDiff ℝ ∞ (modelPoint ε x₀ r z₀ h) := by
  unfold modelPoint
  fun_prop

/-- The inverse of the chart is smooth. -/
theorem contDiff_modelCoord : ContDiff ℝ ∞ (modelCoord ε x₀ r z₀ h) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;>
    simp only [modelCoord, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

/-- The square of the radius and the modulus of the depth in the model. -/
theorem modelCoord_radius (hε : ε = 1 ∨ ε = -1) (hr : 0 < r) (hh : 0 < h) (p : ℝ × ℝ × ℝ) :
    modelCoord ε x₀ r z₀ h p 0 ^ 2 + modelCoord ε x₀ r z₀ h p 2 ^ 2 =
        ((p.1 - x₀) ^ 2 + p.2.1 ^ 2) / (4 * r ^ 2) ∧
      |modelCoord ε x₀ r z₀ h p 1| = |p.2.2 - z₀| / (12 * h) := by
  constructor
  · simp [modelCoord]; field_simp; ring
  · have : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
    simp only [modelCoord, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [abs_div, abs_neg, abs_mul, this, one_mul, abs_of_pos (by positivity : 0 < 12 * h)]

/-- The chart carries the zone about the rim of the model to the shell. -/
theorem modelCoord_mem_rimZone_iff (hε : ε = 1 ∨ ε = -1) (hr : 0 < r) (hh : 0 < h)
    (p : ℝ × ℝ × ℝ) : modelCoord ε x₀ r z₀ h p ∈ rimZone ↔ p ∈ ringZone x₀ r z₀ h := by
  obtain ⟨h1, h2⟩ := modelCoord_radius (x₀ := x₀) (z₀ := z₀) hε hr hh p
  have h4 : (0 : ℝ) < 4 * r ^ 2 := by positivity
  have h12 : 0 < 12 * h := by positivity
  simp only [rimZone, ringZone, mem_ofPred_eq, h1, h2, le_div_iff₀ h4, div_le_iff₀ h4,
    div_le_iff₀ h12]
  refine and_congr ?_ (and_congr ?_ ?_) <;> constructor <;> intro hx <;> linarith

/-- **The twist of the model is the twist of the box**, off the shell. -/
theorem ringTwist_eventuallyEq (hε : ε = 1 ∨ ε = -1) (hr : 0 < r) (hh : 0 < h)
    {p : ℝ × ℝ × ℝ} (hp : p ∉ ringZone x₀ r z₀ h) :
    ringTwist x₀ r z₀ h (-ε) =ᶠ[𝓝 p]
      fun x => modelPoint ε x₀ r z₀ h (coreTwist (modelCoord ε x₀ r z₀ h x)) := by
  have hc : Continuous (modelCoord ε x₀ r z₀ h) := contDiff_modelCoord.continuous
  have h4 : (0 : ℝ) < 4 * r ^ 2 := by positivity
  have h12 : 0 < 12 * h := by positivity
  have hid : ∀ x, ringTwist x₀ r z₀ h (-ε) x = x →
      coreTwist (modelCoord ε x₀ r z₀ h x) = modelCoord ε x₀ r z₀ h x →
      ringTwist x₀ r z₀ h (-ε) x =
        modelPoint ε x₀ r z₀ h (coreTwist (modelCoord ε x₀ r z₀ h x)) := fun x h1 h2 => by
    rw [h1, h2, modelPoint_modelCoord hε hr.ne' hh.ne']
  obtain ⟨hin, hout⟩ := eventuallyEq_coreTwist (modelCoord ε x₀ r z₀ h p)
  by_cases hR : modelCoord ε x₀ r z₀ h p 0 ^ 2 + modelCoord ε x₀ r z₀ h p 2 ^ 2 < 1 / 16
  · have hR' : (p.1 - x₀) ^ 2 + p.2.1 ^ 2 < r ^ 2 := by
      rw [(modelCoord_radius hε hr hh p).1, div_lt_iff₀ h4] at hR
      nlinarith
    filter_upwards [hc.continuousAt.eventually (hin hR),
      (isOpen_lt (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => (x.1 - x₀) ^ 2 + x.2.1 ^ 2)
        continuous_const).mem_nhds hR'] with x hx hxr
    rw [ringTwist_of_inside _ hxr, hx, turnAbout]
    set φ := twistPhase (-ε) z₀ h x.2.2 with hφ
    set ψ := corePhase (modelCoord ε x₀ r z₀ h x 1) with hψ
    have hcs : Real.cos φ = Real.cos ψ ∧ Real.sin φ = Real.sin ψ := by
      rcases hε with rfl | rfl
      · have e : (12 * modelCoord 1 x₀ r z₀ h x 1 + 1) / 2 = 1 - ((x.2.2 - z₀) / h + 1) / 2 := by
          simp [modelCoord]; field_simp; ring
        have e' : ψ = φ + 2 * Real.pi := by
          rw [hψ, hφ, corePhase, e, twistPhase, Real.smoothTransition_one_sub]
          push_cast
          ring
        simp [e']
      · have e : (12 * modelCoord (-1) x₀ r z₀ h x 1 + 1) / 2 = ((x.2.2 - z₀) / h + 1) / 2 := by
          simp [modelCoord]; field_simp
        have e' : ψ = φ := by
          rw [hψ, hφ, corePhase, e, twistPhase]
          push_cast
          ring
        simp [e']
    rw [hcs.1, hcs.2]
    have : (ε : ℝ) * ε = 1 := mod_cast mul_self_eq_one_iff.2 hε
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [turnAxis, modelPoint, modelCoord, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> field_simp
    linear_combination -(x.2.2 - z₀) * this
  · have hcase : 1 / 4 < modelCoord ε x₀ r z₀ h p 0 ^ 2 + modelCoord ε x₀ r z₀ h p 2 ^ 2 ∨
        1 / 12 < |modelCoord ε x₀ r z₀ h p 1| := by
      by_contra hn
      rw [not_or, not_lt, not_lt] at hn
      exact hp ((modelCoord_mem_rimZone_iff hε hr hh p).1
        ⟨not_lt.1 hR, by linarith [hn.1], by linarith [hn.2]⟩)
    rcases hcase with hb | hb
    · have hb' : r ^ 2 < (p.1 - x₀) ^ 2 + p.2.1 ^ 2 := by
        rw [(modelCoord_radius hε hr hh p).1, lt_div_iff₀ h4] at hb
        linarith
      filter_upwards [hc.continuousAt.eventually (hout (Or.inl hb)),
        (isOpen_lt continuous_const
          (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => (x.1 - x₀) ^ 2 + x.2.1 ^ 2)).mem_nhds hb']
        with x hx hxr
      replace hxr : r ^ 2 < (x.1 - x₀) ^ 2 + x.2.1 ^ 2 := hxr
      refine hid x ?_ hx
      exact ringTwist_of_le_radius _ hxr.le
    · have hb' : h < |p.2.2 - z₀| := by
        rw [(modelCoord_radius hε hr hh p).2, lt_div_iff₀ h12] at hb
        linarith
      filter_upwards [hc.continuousAt.eventually (hout (Or.inr hb)),
        (isOpen_lt continuous_const
          (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => |x.2.2 - z₀|)).mem_nhds hb'] with x hx hxr
      replace hxr : h < |x.2.2 - z₀| := hxr
      refine hid x ?_ hx
      exact ringTwist_of_le_height hh _ hxr.le

/-- The tube of the circle read in the model, the disc coordinate turned a quarter back. -/
def modelTube (p : ℝ × ℂ) : Space :=
  ringTwistTube (p.1, -Complex.I * p.2)

/-- The tube is smooth. -/
theorem contDiff_modelTube : ContDiff ℝ ∞ modelTube :=
  contDiff_ringTwistTube.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))

/-- The core of the tube is the round circle. -/
theorem modelPoint_modelTube (t : ℝ) :
    modelPoint ε x₀ r z₀ h (modelTube (t, 0)) = ringPoint x₀ r z₀ t := by
  simp [modelTube, ringTwistTube_core, ringCore, modelPoint, ringPoint]
  constructor <;> ring

/-- Along its core the tube points in the direction of the framing with `ε` turns. -/
theorem modelVec_fderiv_modelTube (hε : ε = 1 ∨ ε = -1) (t : ℝ) :
    ((2 * r * fderiv ℝ modelTube (t, 0) (0, 1) 0, 2 * r * fderiv ℝ modelTube (t, 0) (0, 1) 2,
      -(ε * (12 * h * fderiv ℝ modelTube (t, 0) (0, 1) 1))) : ℝ × ℝ × ℝ) =
        (1 / 6 : ℝ) • ringField r (6 * h) ε t := by
  have e : fderiv ℝ (modelTube) (t, 0) (0, 1) =
      (1 / 12 : ℝ) • !₂[-(Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)),
        -Real.sin (2 * Real.pi * t),
        -(Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t))] := by
    set d : Space := (1 / 12 : ℝ) • !₂[-(Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * t)),
      -Real.sin (2 * Real.pi * t), -(Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t))]
    rw [← (contDiff_modelTube.differentiable (by simp) _).lineDeriv_eq_fderiv, lineDeriv]
    have e : (fun s : ℝ => modelTube ((t, 0) + s • (0, (1 : ℂ)))) =
        fun s => modelTube (t, 0) + s • d := by
      funext s
      have hre : ∀ x : ℝ, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
        simp [Complex.exp_ofReal_mul_I_re]
      have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = Real.sin x := fun x => by
        simp [Complex.exp_ofReal_mul_I_im]
      refine PiLp.ext fun k => ?_
      fin_cases k <;>
        simp [modelTube, ringTwistTube, ringTube, d, hre, him, -Circle.coe_exp] <;> ring
    rw [e]
    exact ((hasDerivAt_id' (0 : ℝ)).smul_const d |>.const_add _).deriv.trans (one_smul ℝ d)
  rw [e]
  rcases hε with rfl | rfl <;>
  · simp [ringField]
    refine ⟨?_, ?_, ?_⟩ <;> ring

end StatementNotions.BlowDown

end
