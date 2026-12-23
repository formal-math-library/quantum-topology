/-
Contact forms on the open solid tube whose Reeb flow turns about the axis at a constant speed.
-/
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Manifold3.Contact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Canon.Lemmas.Manifold3.SolidTube

/-!
# Twist forms on the open solid tube

For a real number `c` the form `(1 + c (x² + y²) / 2) dz + (x dy - y dx) / 2` on the solid tube is
a positive contact form.  Its Reeb vector at `(x, y, z)` is `(c y, -c x, 1)`, so its flow moves
up at unit speed and turns the plane by the angle `-c t`.  The axis is a closed orbit whose
linearised return map is the rotation by `-c`: elliptic, and degenerate at the `n`-fold cover
exactly when `n c` is a multiple of `2 π`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Manifold3.TwistTube

open RadialForm

/-- The coefficients of the twist form. -/
def coeff (c : ℝ) : Fin 3 → Space3 → ℝ :=
  ![fun p => -(p 1 / 2), fun p => p 0 / 2, fun p => 1 + c / 2 * (p 0 * p 0 + p 1 * p 1)]

/-- The twist form upstairs. -/
def upstairs (c : ℝ) : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ := form (coeff c)

/-- The twist form on the tube. -/
def twistForm (c : ℝ) :
    (q : SolidTube) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ :=
  fun q => show Space3 [⋀^Fin 1]→L[ℝ] ℝ from upstairs c !₂[q.1.1, q.1.2, 0]

variable (c : ℝ)

/-- The form upstairs does not depend on the height. -/
theorem upstairs_congr {p p' : Space3} (h0 : p 0 = p' 0) (h1 : p 1 = p' 1) :
    upstairs c p = upstairs c p' := by
  simp [upstairs, form, coeff, Fin.sum_univ_three, h0, h1]

/-- The twist form at a projected point is the form upstairs. -/
theorem twistForm_proj (z : Space3) :
    (twistForm c (SolidTube.proj z) : Space3 [⋀^Fin 1]→L[ℝ] ℝ) = upstairs c z :=
  upstairs_congr c rfl rfl

/-- The value of the form upstairs on one vector. -/
theorem upstairs_apply (p v : Space3) :
    upstairs c p (fun _ => v) =
      -(p 1 / 2) * v 0 + p 0 / 2 * v 1 + (1 + c / 2 * (p 0 * p 0 + p 1 * p 1)) * v 2 := by
  have e : (fun _ => v) = (![v] : Fin 1 → Space3) := by funext i; fin_cases i; rfl
  rw [e, upstairs, form_apply]
  simp [coeff]

/-- The form upstairs is smooth. -/
theorem contDiff_upstairs : ContDiff ℝ ∞ (upstairs c) := by
  show ContDiff ℝ ∞ fun p : Space3 => ∑ i, coeff c i p • dx i
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.smul (f := fun p : Space3 => coeff c i p) (g := fun _ : Space3 => dx i) ?_
    contDiff_const
  fin_cases i <;> simp [coeff] <;> fun_prop

/-- The twist form read in a chart is the form upstairs. -/
theorem formInChart_eq (x₀ : SolidTube) {z : Space3} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    Manifold.formInChartB (𝓡 3) x₀ (twistForm c) z = upstairs c z := by
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have key : ∀ q : SolidTube, q = SolidTube.proj z → q ∈ (extChartAt (𝓡 3) x₀).source →
      (twistForm c q).compContinuousLinearMap (tangentCoordChange (𝓡 3) x₀ q q) =
        upstairs c z := by
    rintro q rfl h
    rw [SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    ext v
    exact congrArg (fun η : Space3 [⋀^Fin 1]→L[ℝ] ℝ => η v) (twistForm_proj c z)
  exact key _ (SolidTube.extChartAt_symm_apply x₀ z) hq

/-- The twist form is smooth. -/
theorem isSmoothForm_twistForm : Manifold.IsSmoothForm (𝓡 3) (twistForm c) := fun x₀ =>
  (contDiff_upstairs c).contDiffOn.congr fun _ hz => formInChart_eq c x₀ hz

/-- The exterior derivative of the twist form. -/
theorem extDeriv_twistForm (q : SolidTube) (u v : Space3) :
    Manifold.extDeriv (𝓡 3) (twistForm c) q ![u, v] =
      (u 0 * v 1 - u 1 * v 0) + c * q.1.1 * (u 0 * v 2 - u 2 * v 0) +
        c * q.1.2 * (u 1 * v 2 - u 2 * v 1) := by
  set p := extChartAt (𝓡 3) q q with hp
  have hq : SolidTube.proj p = q :=
    (SolidTube.extChartAt_symm_apply q p).symm.trans
      ((extChartAt (𝓡 3) q).left_inv (mem_extChartAt_source q))
  have hev : Manifold.formInChartB (𝓡 3) q (twistForm c) =ᶠ[𝓝 p] upstairs c := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) q] with w hw
    exact formInChart_eq c q hw
  have h1 : Manifold.extDeriv (𝓡 3) (twistForm c) q =
      extDerivWithin (Manifold.formInChartB (𝓡 3) q (twistForm c)) (range (𝓡 3)) p := rfl
  have h2 : extDerivWithin (Manifold.formInChartB (𝓡 3) q (twistForm c)) (range (𝓡 3)) p =
      _root_.extDeriv (upstairs c) p := by
    rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ, hev.extDeriv_eq]
  have h0 : HasFDerivAt (fun p : Space3 => p 0)
      (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hy : HasFDerivAt (fun p : Space3 => p 1)
      (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hc0 := ((hy.mul_const (2 : ℝ)⁻¹).neg).smul_const (dx 0)
  have hc1 := (h0.mul_const (2 : ℝ)⁻¹).smul_const (dx 1)
  have hc2 := ((((h0.mul h0).fun_add (hy.mul hy)).const_mul (c / 2)).const_add 1).smul_const (dx 2)
  have h : HasFDerivAt (upstairs c) _ p := ((hc0.fun_add hc1).fun_add hc2).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by
      show form (coeff c) w = _
      simp [form, coeff, Fin.sum_univ_three, div_eq_mul_inv]
      exact neg_smul (R := ℝ) _ (dx 0))
  have hx : p 0 = q.1.1 := congrArg (fun r : SolidTube => r.1.1) hq
  have hy' : p 1 = q.1.2 := congrArg (fun r : SolidTube => r.1.2) hq
  refine (congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v]) (h1.trans h2)).trans ?_
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  simp [dx_apply, hx, hy']
  ring

/-- The value of the twist form. -/
theorem twistForm_apply (q : SolidTube) (v : Space3) :
    twistForm c q (fun _ => v) =
      -(q.1.2 / 2) * v 0 + q.1.1 / 2 * v 1 + (1 + c / 2 * (q.1.1 * q.1.1 + q.1.2 * q.1.2)) * v 2 :=
  upstairs_apply c _ v

/-- The twist form is a positive contact form. -/
theorem isContactForm_twistForm : IsContactForm SolidTube.orientation (twistForm c) := by
  refine ⟨isSmoothForm_twistForm c, fun q b hb => ?_⟩
  have hdet := (Manifold.orientation_eq_euclidean_iff (show Basis _ ℝ Space3 from b)
    (0 : Space3)).1 hb
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply] at hdet
  set i : Fin 3 → Fin (finrank ℝ Space3) := fun j => finCongr finrank_euclideanSpace_fin.symm j
  have hv : (fun j => b (i j)) = ![b (i 0), b (i 1), b (i 2)] := by
    funext j; fin_cases j <;> rfl
  rw [hv]
  have h1 : ∀ d : Space3, (![d] : Fin 1 → Space3) = fun _ => d := fun d => by
    funext j; fin_cases j; rfl
  have key : ∀ u v w : Space3,
      twistForm c q (fun _ => u) * Manifold.extDeriv (𝓡 3) (twistForm c) q ![v, w] -
        twistForm c q (fun _ => v) * Manifold.extDeriv (𝓡 3) (twistForm c) q ![u, w] +
        twistForm c q (fun _ => w) * Manifold.extDeriv (𝓡 3) (twistForm c) q ![u, v] =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 +
        u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
    intro u v w
    rw [twistForm_apply, twistForm_apply, twistForm_apply, extDeriv_twistForm,
      extDeriv_twistForm, extDeriv_twistForm]
    ring
  have hw := Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := SolidTube)
    (ContinuousLinearMap.mul ℝ ℝ) (twistForm c) (Manifold.extDeriv (𝓡 3) (twistForm c)) q
    (b (i 0)) (b (i 1)) (b (i 2))
  simp only [ContinuousLinearMap.mul_apply'] at hw
  rw [hw]
  have pos : ∀ u v w : Space3,
      0 < u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 + v 0 * w 1 * u 2 +
        w 0 * u 1 * v 2 - w 0 * v 1 * u 2 →
      0 < twistForm c q (![u] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) (twistForm c) q ![v, w] -
        twistForm c q (![v] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) (twistForm c) q ![u, w] +
        twistForm c q (![w] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) (twistForm c) q ![u, v] := by
    intro u v w h
    rw [h1 u, h1 v, h1 w, key]
    linarith
  exact pos _ _ _ hdet

/-- The linear flow upstairs. -/
def upstairsFlow (t : ℝ) (p : Space3) : Space3 :=
  !₂[Real.cos (c * t) * p 0 + Real.sin (c * t) * p 1,
    -Real.sin (c * t) * p 0 + Real.cos (c * t) * p 1, p 2 + t]

/-- The flow on the tube. -/
def flow (t : ℝ) (q : SolidTube) : SolidTube :=
  ((Real.cos (c * t) * q.1.1 + Real.sin (c * t) * q.1.2,
    -Real.sin (c * t) * q.1.1 + Real.cos (c * t) * q.1.2), q.2 + (t : UnitAddCircle))

/-- The flow commutes with the projection. -/
theorem flow_proj (t : ℝ) (p : Space3) :
    flow c t (SolidTube.proj p) = SolidTube.proj (upstairsFlow c t p) := rfl

/-- Near every point the flow is the projection of the flow upstairs in the preferred chart. -/
theorem flow_eventuallyEq (q : SolidTube) :
    ∀ᶠ q' in 𝓝 q, ∀ t, flow c t q' =
      SolidTube.proj (upstairsFlow c t (extChartAt (𝓡 3) q q')) := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) q] with q' hq' t
  rw [← flow_proj, ← SolidTube.extChartAt_symm_apply q, (extChartAt (𝓡 3) q).left_inv hq']

/-- The flow is smooth in time and point together. -/
theorem contMDiff_flow :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × SolidTube => flow c p.1 p.2) := by
  intro p
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space3) ∞
      (fun r : ℝ × SolidTube => (r.1, extChartAt (𝓡 3) p.2 r.2)) p :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt).comp p contMDiffAt_snd)
  have hF : ContDiff ℝ ∞ fun r : ℝ × Space3 => upstairsFlow c r.1 r.2 := by
    have e : (fun r : ℝ × Space3 => upstairsFlow c r.1 r.2) = fun r =>
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![Real.cos (c * r.1) * r.2 0 + Real.sin (c * r.1) * r.2 1,
            -Real.sin (c * r.1) * r.2 0 + Real.cos (c * r.1) * r.2 1, r.2 2 + r.1] := rfl
    rw [e]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  refine (((SolidTube.contMDiff_proj ∞).comp hF.contMDiff).contMDiffAt.comp p hc
    ).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (flow_eventuallyEq c p.2)] with r hr
  exact hr r.1

/-- The Reeb vector at a point. -/
def reebVector (q : SolidTube) : Space3 := !₂[c * q.1.2, -(c * q.1.1), 1]

/-- The Reeb vector of the twist form. -/
theorem reebVector_spec (q : SolidTube) :
    twistForm c q (fun _ => reebVector c q) = 1 ∧
      ∀ w : Space3, Manifold.extDeriv (𝓡 3) (twistForm c) q ![reebVector c q, w] = 0 := by
  refine ⟨(twistForm_apply c q _).trans ?_, fun w => (extDeriv_twistForm c q _ w).trans ?_⟩
  · simp [reebVector]; ring
  · simp [reebVector]; ring

/-- The velocity of the flow is the Reeb vector. -/
theorem hasMFDerivAt_flow (q : SolidTube) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => flow c t q) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (reebVector c (flow c t q))) := by
  obtain ⟨p, rfl⟩ := SolidTube.proj_surjective q
  have hd : HasDerivAt (fun t => upstairsFlow c t p)
      (!₂[c * (-Real.sin (c * t) * p 0 + Real.cos (c * t) * p 1),
        -(c * (Real.cos (c * t) * p 0 + Real.sin (c * t) * p 1)), 1] : Space3) t := by
    have h : HasDerivAt (fun t => ![Real.cos (c * t) * p 0 + Real.sin (c * t) * p 1,
          -Real.sin (c * t) * p 0 + Real.cos (c * t) * p 1, p 2 + t])
        ![c * (-Real.sin (c * t) * p 0 + Real.cos (c * t) * p 1),
          -(c * (Real.cos (c * t) * p 0 + Real.sin (c * t) * p 1)), 1] t := by
      have hl := (hasDerivAt_id t).const_mul c
      rw [hasDerivAt_pi]
      intro i
      fin_cases i <;> simp
      · exact ((hl.cos.mul_const (p 0)).add (hl.sin.mul_const (p 1))).congr_deriv (by simp; ring)
      · exact (((hl.sin.mul_const (p 0)).neg).add (hl.cos.mul_const (p 1))).congr_deriv
          (by simp; ring)
      · simpa using (hasDerivAt_id t).const_add (p 2)
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h)
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (upstairsFlow c t p)).hasMFDerivAt
  refine (hp.comp t hd.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  rw [SolidTube.mfderiv_proj]
  have e : (!₂[c * (-Real.sin (c * t) * p 0 + Real.cos (c * t) * p 1),
        -(c * (Real.cos (c * t) * p 0 + Real.sin (c * t) * p 1)), 1] : Space3) =
      reebVector c (flow c t (SolidTube.proj p)) := rfl
  exact congrArg (fun w : Space3 => (1 : ℝ) • w) e

/-- The differential of the time `t` flow turns the plane. -/
theorem mfderiv_flow (t : ℝ) (q : SolidTube) (v : Space3) :
    (show Space3 →L[ℝ] Space3 from mfderiv (𝓡 3) (𝓡 3) (flow c t) q) v =
      !₂[Real.cos (c * t) * v 0 + Real.sin (c * t) * v 1,
        -Real.sin (c * t) * v 0 + Real.cos (c * t) * v 1, v 2] := by
  let L : Space3 →L[ℝ] Space3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi
      ![Real.cos (c * t) • EuclideanSpace.proj (0 : Fin 3) +
          Real.sin (c * t) • EuclideanSpace.proj (1 : Fin 3),
        -Real.sin (c * t) • EuclideanSpace.proj (0 : Fin 3) +
          Real.cos (c * t) • EuclideanSpace.proj (1 : Fin 3),
        EuclideanSpace.proj (2 : Fin 3)])
  have hL : ∀ p, upstairsFlow c t p = L p + EuclideanSpace.single 2 t := fun p => by
    ext i; fin_cases i <;> simp [L, upstairsFlow]
  have hd : HasFDerivAt (upstairsFlow c t) L (extChartAt (𝓡 3) q q) :=
    ((L.hasFDerivAt).add_const _).congr_of_eventuallyEq (Eventually.of_forall hL)
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (upstairsFlow c t (extChartAt (𝓡 3) q q))).hasMFDerivAt
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q) q (ContinuousLinearMap.id ℝ Space3) :=
    (hasMFDerivAt_extChartAt (mem_chart_source _ q)).congr_mfderiv
      (mfderiv_extChartAt_self)
  have h := ((hp.comp _ hd.hasMFDerivAt).comp q hc).congr_of_eventuallyEq
    ((flow_eventuallyEq c q).mono fun q' hq' => hq' t)
  show mfderiv (𝓡 3) (𝓡 3) (flow c t) q v = _
  rw [h.mfderiv, SolidTube.mfderiv_proj]
  show L v = _
  ext i
  fin_cases i <;> simp [L]

end Manifold3.TwistTube
