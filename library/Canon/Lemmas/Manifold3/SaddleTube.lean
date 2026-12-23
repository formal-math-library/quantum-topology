/-
A family of contact forms on the open solid tube whose Reeb flow is linear.
-/
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Manifold3.Contact
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Canon.Lemmas.Manifold3.SolidTube

/-!
# Saddle forms on the open solid tube

For a real number `s` the form `(1 + s x y) dz + (x dy - y dx) / 2` on the solid tube is a
positive contact form.  Its Reeb vector at `(x, y, z)` is `(s x, -s y, 1)`, so its flow is
`(exp (s t) x, exp (-s t) y, z + t)`.  For `s ≠ 0` the axis is the only closed orbit and it is
hyperbolic and nondegenerate; for `s = 0` every vertical circle is a degenerate closed orbit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace Manifold3.SaddleTube

open RadialForm

/-- The coefficients of the saddle form. -/
def coeff (s : ℝ) : Fin 3 → Space3 → ℝ :=
  ![fun p => -(p 1 / 2), fun p => p 0 / 2, fun p => 1 + s * (p 0 * p 1)]

/-- The saddle form upstairs. -/
def upstairs (s : ℝ) : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ := form (coeff s)

/-- The saddle form on the tube. -/
def saddleForm (s : ℝ) :
    (q : SolidTube) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] ℝ :=
  fun q => show Space3 [⋀^Fin 1]→L[ℝ] ℝ from upstairs s !₂[q.1.1, q.1.2, 0]

variable (s : ℝ)

/-- The form upstairs does not depend on the height. -/
theorem upstairs_congr {p p' : Space3} (h0 : p 0 = p' 0) (h1 : p 1 = p' 1) :
    upstairs s p = upstairs s p' := by
  simp [upstairs, form, coeff, Fin.sum_univ_three, h0, h1]

/-- The saddle form at a projected point is the form upstairs. -/
theorem saddleForm_proj (z : Space3) :
    (saddleForm s (SolidTube.proj z) : Space3 [⋀^Fin 1]→L[ℝ] ℝ) = upstairs s z :=
  upstairs_congr s rfl rfl

/-- The value of the form upstairs on one vector. -/
theorem upstairs_apply (p v : Space3) :
    upstairs s p (fun _ => v) =
      -(p 1 / 2) * v 0 + p 0 / 2 * v 1 + (1 + s * (p 0 * p 1)) * v 2 := by
  have e : (fun _ => v) = (![v] : Fin 1 → Space3) := by funext i; fin_cases i; rfl
  rw [e, upstairs, form_apply]
  simp [coeff]

/-- The form upstairs is smooth. -/
theorem contDiff_upstairs : ContDiff ℝ ∞ (upstairs s) := by
  show ContDiff ℝ ∞ fun p : Space3 => ∑ i, coeff s i p • dx i
  refine ContDiff.sum fun i _ => ?_
  refine ContDiff.smul (f := fun p : Space3 => coeff s i p) (g := fun _ : Space3 => dx i) ?_
    contDiff_const
  fin_cases i <;> simp [coeff] <;> fun_prop

/-- The saddle form read in a chart is the form upstairs. -/
theorem formInChart_eq (x₀ : SolidTube) {z : Space3} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    Manifold.formInChartB (𝓡 3) x₀ (saddleForm s) z = upstairs s z := by
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have key : ∀ q : SolidTube, q = SolidTube.proj z → q ∈ (extChartAt (𝓡 3) x₀).source →
      (saddleForm s q).compContinuousLinearMap (tangentCoordChange (𝓡 3) x₀ q q) =
        upstairs s z := by
    rintro q rfl h
    rw [SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    ext v
    exact congrArg (fun η : Space3 [⋀^Fin 1]→L[ℝ] ℝ => η v) (saddleForm_proj s z)
  exact key _ (SolidTube.extChartAt_symm_apply x₀ z) hq

/-- The saddle form is smooth. -/
theorem isSmoothForm_saddleForm : Manifold.IsSmoothForm (𝓡 3) (saddleForm s) := fun x₀ =>
  (contDiff_upstairs s).contDiffOn.congr fun _ hz => formInChart_eq s x₀ hz

/-- The exterior derivative of the saddle form. -/
theorem extDeriv_saddleForm (q : SolidTube) (u v : Space3) :
    Manifold.extDeriv (𝓡 3) (saddleForm s) q ![u, v] =
      (u 0 * v 1 - u 1 * v 0) + s * q.1.2 * (u 0 * v 2 - u 2 * v 0) +
        s * q.1.1 * (u 1 * v 2 - u 2 * v 1) := by
  set p := extChartAt (𝓡 3) q q with hp
  have hq : SolidTube.proj p = q :=
    (SolidTube.extChartAt_symm_apply q p).symm.trans
      ((extChartAt (𝓡 3) q).left_inv (mem_extChartAt_source q))
  have hev : Manifold.formInChartB (𝓡 3) q (saddleForm s) =ᶠ[𝓝 p] upstairs s := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) q] with w hw
    exact formInChart_eq s q hw
  have h1 : Manifold.extDeriv (𝓡 3) (saddleForm s) q =
      extDerivWithin (Manifold.formInChartB (𝓡 3) q (saddleForm s)) (range (𝓡 3)) p := rfl
  have h2 : extDerivWithin (Manifold.formInChartB (𝓡 3) q (saddleForm s)) (range (𝓡 3)) p =
      _root_.extDeriv (upstairs s) p := by
    rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ, hev.extDeriv_eq]
  have h0 : HasFDerivAt (fun p : Space3 => p 0)
      (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hy : HasFDerivAt (fun p : Space3 => p 1)
      (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hc0 := ((hy.mul_const (2 : ℝ)⁻¹).neg).smul_const (dx 0)
  have hc1 := (h0.mul_const (2 : ℝ)⁻¹).smul_const (dx 1)
  have hc2 := (((h0.mul hy).const_mul s).const_add 1).smul_const (dx 2)
  have h : HasFDerivAt (upstairs s) _ p := ((hc0.fun_add hc1).fun_add hc2).congr_of_eventuallyEq
    (Eventually.of_forall fun w => by
      show form (coeff s) w = _
      simp [form, coeff, Fin.sum_univ_three, div_eq_mul_inv]
      exact neg_smul (R := ℝ) _ (dx 0))
  have hx : p 0 = q.1.1 := congrArg (fun r : SolidTube => r.1.1) hq
  have hy' : p 1 = q.1.2 := congrArg (fun r : SolidTube => r.1.2) hq
  refine (congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v]) (h1.trans h2)).trans ?_
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  simp [dx_apply, hx, hy']
  ring

/-- The value of the saddle form. -/
theorem saddleForm_apply (q : SolidTube) (v : Space3) :
    saddleForm s q (fun _ => v) =
      -(q.1.2 / 2) * v 0 + q.1.1 / 2 * v 1 + (1 + s * (q.1.1 * q.1.2)) * v 2 :=
  upstairs_apply s _ v

/-- The saddle form is a positive contact form. -/
theorem isContactForm_saddleForm : IsContactForm SolidTube.orientation (saddleForm s) := by
  refine ⟨isSmoothForm_saddleForm s, fun q b hb => ?_⟩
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
      saddleForm s q (fun _ => u) * Manifold.extDeriv (𝓡 3) (saddleForm s) q ![v, w] -
        saddleForm s q (fun _ => v) * Manifold.extDeriv (𝓡 3) (saddleForm s) q ![u, w] +
        saddleForm s q (fun _ => w) * Manifold.extDeriv (𝓡 3) (saddleForm s) q ![u, v] =
      u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0 +
        u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
    intro u v w
    rw [saddleForm_apply, saddleForm_apply, saddleForm_apply, extDeriv_saddleForm,
      extDeriv_saddleForm, extDeriv_saddleForm]
    ring
  have hw := Manifold.wedgeOne_apply_two (I := 𝓡 3) (M := SolidTube)
    (ContinuousLinearMap.mul ℝ ℝ) (saddleForm s) (Manifold.extDeriv (𝓡 3) (saddleForm s)) q
    (b (i 0)) (b (i 1)) (b (i 2))
  simp only [ContinuousLinearMap.mul_apply'] at hw
  rw [hw]
  have pos : ∀ u v w : Space3,
      0 < u 0 * v 1 * w 2 - u 0 * w 1 * v 2 - v 0 * u 1 * w 2 + v 0 * w 1 * u 2 +
        w 0 * u 1 * v 2 - w 0 * v 1 * u 2 →
      0 < saddleForm s q (![u] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) (saddleForm s) q ![v, w] -
        saddleForm s q (![v] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) (saddleForm s) q ![u, w] +
        saddleForm s q (![w] : Fin 1 → Space3) *
          Manifold.extDeriv (𝓡 3) (saddleForm s) q ![u, v] := by
    intro u v w h
    rw [h1 u, h1 v, h1 w, key]
    linarith
  exact pos _ _ _ hdet

/-- The linear flow upstairs. -/
def upstairsFlow (t : ℝ) (p : Space3) : Space3 :=
  !₂[Real.exp (s * t) * p 0, Real.exp (-(s * t)) * p 1, p 2 + t]

/-- The flow on the tube. -/
def flow (t : ℝ) (q : SolidTube) : SolidTube :=
  ((Real.exp (s * t) * q.1.1, Real.exp (-(s * t)) * q.1.2), q.2 + (t : UnitAddCircle))

/-- The flow commutes with the projection. -/
theorem flow_proj (t : ℝ) (p : Space3) :
    flow s t (SolidTube.proj p) = SolidTube.proj (upstairsFlow s t p) := rfl

/-- Near every point the flow is the projection of the flow upstairs in the preferred chart. -/
theorem flow_eventuallyEq (q : SolidTube) :
    ∀ᶠ q' in 𝓝 q, ∀ t, flow s t q' =
      SolidTube.proj (upstairsFlow s t (extChartAt (𝓡 3) q q')) := by
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) q] with q' hq' t
  rw [← flow_proj, ← SolidTube.extChartAt_symm_apply q, (extChartAt (𝓡 3) q).left_inv hq']

/-- The flow is smooth in time and point together. -/
theorem contMDiff_flow :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × SolidTube => flow s p.1 p.2) := by
  intro p
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space3) ∞
      (fun r : ℝ × SolidTube => (r.1, extChartAt (𝓡 3) p.2 r.2)) p :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt).comp p contMDiffAt_snd)
  have hF : ContDiff ℝ ∞ fun r : ℝ × Space3 => upstairsFlow s r.1 r.2 := by
    have e : (fun r : ℝ × Space3 => upstairsFlow s r.1 r.2) = fun r =>
        (EuclideanSpace.equiv (Fin 3) ℝ).symm
          ![Real.exp (s * r.1) * r.2 0, Real.exp (-(s * r.1)) * r.2 1, r.2 2 + r.1] := rfl
    rw [e]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  refine (((SolidTube.contMDiff_proj ∞).comp hF.contMDiff).contMDiffAt.comp p hc).congr_of_eventuallyEq
    ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (flow_eventuallyEq s p.2)] with r hr
  exact hr r.1

/-- The Reeb vector at a point. -/
def reebVector (q : SolidTube) : Space3 := !₂[s * q.1.1, -(s * q.1.2), 1]

/-- The Reeb vector of the saddle form. -/
theorem reebVector_spec (q : SolidTube) :
    saddleForm s q (fun _ => reebVector s q) = 1 ∧
      ∀ w : Space3, Manifold.extDeriv (𝓡 3) (saddleForm s) q ![reebVector s q, w] = 0 := by
  refine ⟨(saddleForm_apply s q _).trans ?_, fun w => (extDeriv_saddleForm s q _ w).trans ?_⟩
  · simp [reebVector]; ring
  · simp [reebVector]; ring

/-- The velocity of the flow is the Reeb vector. -/
theorem hasMFDerivAt_flow (q : SolidTube) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => flow s t q) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (reebVector s (flow s t q))) := by
  obtain ⟨p, rfl⟩ := SolidTube.proj_surjective q
  have hd : HasDerivAt (fun t => upstairsFlow s t p)
      (!₂[Real.exp (s * t) * s * p 0, -(Real.exp (-(s * t)) * s * p 1), 1] : Space3) t := by
    have h : HasDerivAt (fun t => ![Real.exp (s * t) * p 0, Real.exp (-(s * t)) * p 1, p 2 + t])
        ![Real.exp (s * t) * s * p 0, -(Real.exp (-(s * t)) * s * p 1), 1] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i <;> simp
      · simpa using (((hasDerivAt_id t).const_mul s).exp).mul_const (p 0)
      · simpa using ((((hasDerivAt_id t).const_mul s).neg).exp).mul_const (p 1)
      · simpa using (hasDerivAt_id t).const_add (p 2)
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t h)
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (upstairsFlow s t p)).hasMFDerivAt
  refine (hp.comp t hd.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  rw [SolidTube.mfderiv_proj]
  have e : (!₂[Real.exp (s * t) * s * p 0, -(Real.exp (-(s * t)) * s * p 1), 1] : Space3) =
      reebVector s (flow s t (SolidTube.proj p)) := by
    ext i
    fin_cases i <;> simp [reebVector, flow, SolidTube.proj] <;> ring
  exact congrArg (fun w : Space3 => (1 : ℝ) • w) e

/-- The differential of the time `t` flow is diagonal. -/
theorem mfderiv_flow (t : ℝ) (q : SolidTube) (v : Space3) :
    (show Space3 →L[ℝ] Space3 from mfderiv (𝓡 3) (𝓡 3) (flow s t) q) v =
      !₂[Real.exp (s * t) * v 0, Real.exp (-(s * t)) * v 1, v 2] := by
  let L : Space3 →L[ℝ] Space3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![Real.exp (s * t) • EuclideanSpace.proj (0 : Fin 3),
      Real.exp (-(s * t)) • EuclideanSpace.proj (1 : Fin 3), EuclideanSpace.proj (2 : Fin 3)])
  have hL : ∀ p, upstairsFlow s t p = L p + EuclideanSpace.single 2 t := fun p => by
    ext i; fin_cases i <;> simp [L, upstairsFlow]
  have hd : HasFDerivAt (upstairsFlow s t) L (extChartAt (𝓡 3) q q) :=
    ((L.hasFDerivAt).add_const _).congr_of_eventuallyEq (Eventually.of_forall hL)
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero
    (upstairsFlow s t (extChartAt (𝓡 3) q q))).hasMFDerivAt
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q) q (ContinuousLinearMap.id ℝ Space3) :=
    (hasMFDerivAt_extChartAt (mem_chart_source _ q)).congr_mfderiv
      (mfderiv_extChartAt_self)
  have h := ((hp.comp _ hd.hasMFDerivAt).comp q hc).congr_of_eventuallyEq
    ((flow_eventuallyEq s q).mono fun q' hq' => hq' t)
  show mfderiv (𝓡 3) (𝓡 3) (flow s t) q v = _
  rw [h.mfderiv, SolidTube.mfderiv_proj]
  show L v = _
  ext i
  fin_cases i <;> simp [L]

/-- The circle over the origin of the plane, traversed at unit speed. -/
def axis (t : ℝ) : SolidTube := ((0, 0), (t : UnitAddCircle))

/-- The axis is traced by the flow. -/
theorem axis_eq_flow : axis = fun t => flow s t ((0, 0), 0) := by
  funext t
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [axis, flow]

/-- The axis has period one. -/
theorem axis_periodic : Function.Periodic axis 1 := fun t => Prod.ext rfl (by simp [axis])

/-- The axis is injective on a period. -/
theorem axis_injOn : InjOn axis (Ico 0 1) := fun a ha b hb h =>
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    (by simpa using ha) (by simpa using hb)).1 (congrArg (fun q : SolidTube => q.2) h)

/-- For `s ≠ 0` a point that the flow brings back after a non-zero time lies on the axis, and
the time is a whole number. -/
theorem eq_axis_of_flow_eq (hs : s ≠ 0) {q : SolidTube} {T : ℝ} (hT : T ≠ 0)
    (h : flow s T q = q) : q.1 = (0, 0) ∧ ∃ n : ℤ, T = n := by
  have hne : ∀ c : ℝ, c ≠ 0 → Real.exp c ≠ 1 := fun c hc he => hc ((Real.exp_eq_one_iff c).1 he)
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · have h0 : Real.exp (s * T) * q.1.1 = q.1.1 := congrArg (fun r : SolidTube => r.1.1) h
    by_contra hx
    exact hne _ (mul_ne_zero hs hT) ((mul_eq_right₀ hx).1 h0)
  · have h1 : Real.exp (-(s * T)) * q.1.2 = q.1.2 := congrArg (fun r : SolidTube => r.1.2) h
    by_contra hx
    exact hne _ (neg_ne_zero.2 (mul_ne_zero hs hT)) ((mul_eq_right₀ hx).1 h1)
  · have h2 : q.2 + (T : UnitAddCircle) = q.2 := congrArg (fun r : SolidTube => r.2) h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 (add_eq_left.1 h2)
    exact ⟨n, by simpa using hn.symm⟩

end Manifold3.SaddleTube
