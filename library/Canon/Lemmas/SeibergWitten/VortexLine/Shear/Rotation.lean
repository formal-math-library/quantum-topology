/-
Solutions in a tube in a rotating frame.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Flow
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Rotating frames

## Main result

* `SeibergWitten.VortexLine.IsTubeSolution.rotate`: **the rotating frame** in which the linear flow
  of a tube does not turn.
-/

open Complex Set Metric SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ K ρ c d k t : ℝ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} {z : ℂ}

theorem norm_exp_mul (k t : ℝ) (z : ℂ) : ‖exp (I * k * t) * z‖ = ‖z‖ := by
  rw [norm_mul, norm_exp]
  simp

theorem exp_mul_conj_exp (k t : ℝ) :
    exp (2 * I * k * t) * conj (exp (I * k * t)) = exp (I * k * t) := by
  rw [← exp_conj, ← exp_add]
  congr 1
  simp
  ring

/-- The derivative of a family in a rotating frame. -/
theorem deriv_rotate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → ℂ → V}
    (hx : DifferentiableAt ℝ (fun p : ℝ × ℂ => x p.1 p.2) (t, exp (I * k * t) * z)) :
    DifferentiableAt ℝ (fun t' : ℝ => x t' (exp (I * k * t') * z)) t ∧
      DifferentiableAt ℝ (fun w => x t (exp (I * k * t) * w)) z ∧
      deriv (fun t' : ℝ => x t' (exp (I * k * t') * z)) t +
        fderiv ℝ (fun w => x t (exp (I * k * t) * w)) z (flow 0 c z) =
      deriv (fun t' => x t' (exp (I * k * t) * z)) t + fderiv ℝ (x t) (exp (I * k * t) * z)
        (flow k (c * exp (2 * I * k * t)) (exp (I * k * t) * z)) := by
  have h1 : HasDerivAt (fun t' : ℝ => exp (I * k * t') * z)
      (exp (I * k * t) * (I * k) * z) t := by
    have h2 : HasDerivAt (fun t' : ℝ => I * k * (t' : ℂ)) (I * k) t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (I * k)
    exact h2.cexp.mul_const z
  have h2 := (hasDerivAt_family_comp (t := 0) (by rwa [zero_add]) h1)
  simp only [zero_add] at h2
  have h3 : HasFDerivAt (fun w => x t (exp (I * k * t) * w)) ((fderiv ℝ (x t)
      (exp (I * k * t) * z)).comp (ContinuousLinearMap.mul ℝ ℂ (exp (I * k * t)))) z :=
    HasFDerivAt.comp z (hx.comp _
      (by fun_prop : DifferentiableAt ℝ (fun w : ℂ => (t, w)) _)).hasFDerivAt
        (((ContinuousLinearMap.mul ℝ ℂ) (exp (I * k * t))).hasFDerivAt (x := z))
  refine ⟨h2.differentiableAt, h3.differentiableAt, ?_⟩
  rw [h2.deriv, h3.fderiv, add_assoc, ContinuousLinearMap.comp_apply, ← map_add,
    ContinuousLinearMap.mul_apply', flow, flow, map_mul, ofReal_zero]
  congr 2
  linear_combination -(c : ℂ) * conj z * exp_mul_conj_exp k t

/-- The Wirtinger derivatives in a rotated frame. -/
theorem wirtinger_rotate {f : ℂ → ℂ} {a : ℂ} (hf : DifferentiableAt ℝ f (a * z)) :
    wirtinger (fun w => f (a * w)) z = wirtinger f (a * z) * a ∧
      wirtingerBar (fun w => f (a * w)) z = wirtingerBar f (a * z) * conj a := by
  have h1 := wirtinger_comp_holomorphic hf (by fun_prop : DifferentiableAt ℂ (fun w => a * w) z)
  rwa [show deriv (fun w => a * w) z = a by simp] at h1

/-- The Cauchy-Riemann operators in a rotated frame. -/
theorem del_rotate {q η : ℂ → ℂ} {a : ℂ} (c : ℂ) (hη : DifferentiableAt ℝ η (a * z)) :
    del (fun w => conj a * q (a * w)) (fun w => c * η (a * w)) z = c * a * del q η (a * z) ∧
      dbar (fun w => conj a * q (a * w)) (fun w => c * η (a * w)) z =
        c * conj a * dbar q η (a * z) := by
  have h1 := wirtinger_rotate hη
  have h2 := wirtinger_const_mul c (hη.comp z (by fun_prop : DifferentiableAt ℝ (fun w => a * w) z))
  simp only [Function.comp_def] at h2
  rw [del, dbar, del, dbar, h2.1, h2.2, h1.1, h1.2, map_mul, conj_conj]
  constructor <;> ring

/-- **The rotating frame** in which the flow does not turn. -/
theorem IsTubeSolution.rotate
    (h : IsTubeSolution κ K ρ d (fun _ => k) (fun t => c * exp (2 * I * k * t)) s q α b) :
    IsTubeSolution κ K ρ d (fun _ => 0) (fun _ => c) (fun t z => s t (exp (I * k * t) * z))
      (fun t z => conj (exp (I * k * t)) * q t (exp (I * k * t) * z))
      (fun t z => α t (exp (I * k * t) * z))
      (fun t z => conj (exp (I * k * t)) * b t (exp (I * k * t) * z)) := by
  have hn (t : ℝ) : ‖exp (I * k * t)‖ = 1 := by simpa using norm_exp_mul k t 1
  have hz {z : ℂ} (hz : ‖z‖ < d) (t : ℝ) : ‖exp (I * k * t) * z‖ < d := by rwa [norm_exp_mul]
  have ho : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => exp (I * k * p.1) :=
    (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).cexp
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, exp (I * k * p.1) * p.2) :=
    contDiff_fst.prodMk (he.mul contDiff_snd)
  have he' : ContDiff ℝ ∞ fun p : ℝ × ℂ => conj (exp (I * k * p.1)) :=
    conjCLE.contDiff.comp he
  have hD {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → ℂ → V}
      (hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) {p | ‖p.2‖ < d}) (t : ℝ) {z : ℂ}
      (hz' : ‖z‖ < d) := deriv_rotate (c := c) (k := k)
        ((hx.contDiffAt (ho.mem_nhds (hz hz' t))).differentiableAt (by simp))
  have hx {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ → ℂ → V}
      (hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) {p | ‖p.2‖ < d})
      (t : ℝ) {z : ℂ} (hz' : ‖z‖ < d) : DifferentiableAt ℝ (x t) (exp (I * k * t) * z) :=
    ((hx.contDiffAt (ho.mem_nhds (hz hz' t))).differentiableAt (by simp)).comp
      (f := fun w => (t, w)) (exp (I * k * t) * z) (by fun_prop)
  have hα (t : ℝ) {z : ℂ} (hz' : ‖z‖ < d) := del_rotate (q := q t) 1 (hx h.contDiffOn_first t hz')
  have hb (t : ℝ) {z : ℂ} (hz' : ‖z‖ < d) :=
    del_rotate (q := q t) (conj (exp (I * k * t))) (hx h.contDiffOn_second t hz')
  have hee (t : ℝ) : conj (exp (I * k * t)) * exp (I * k * t) = 1 := by
    rw [conj_mul', hn]
    simp
  simp only [one_mul, hee] at hα hb
  have hd {x : ℝ → ℂ → ℂ} (hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => x p.1 p.2) {p | ‖p.2‖ < d})
      (t : ℝ) {z : ℂ} (hz' : ‖z‖ < d) :
      deriv (fun t' : ℝ => conj (exp (I * k * t')) * x t' (exp (I * k * t') * z)) t +
          fderiv ℝ (fun w => conj (exp (I * k * t)) * x t (exp (I * k * t) * w)) z (flow 0 c z) =
        conj (exp (I * k * t)) * (deriv (fun t' => x t' (exp (I * k * t) * z)) t + fderiv ℝ (x t)
          (exp (I * k * t) * z) (flow k (c * exp (2 * I * k * t)) (exp (I * k * t) * z)) -
            I * k * x t (exp (I * k * t) * z)) := by
    obtain ⟨h1, h2, h3⟩ := hD hx t hz'
    have h4 : HasDerivAt (fun t' : ℝ => conj (exp (I * k * t')))
        (conj (exp (I * k * t) * (I * k))) t := by
      have h5 : HasDerivAt (fun t' : ℝ => I * k * (t' : ℂ)) (I * k) t := by
        simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (I * k)
      exact conjCLE.hasFDerivAt.comp_hasDerivAt t h5.cexp
    rw [← h3, (h4.fun_mul h1.hasDerivAt).deriv, fderiv_const_mul h2]
    simp
    ring
  exact {
    contDiffOn_line := h.contDiffOn_line.comp hf.contDiffOn fun p hp => hz hp _
    contDiffOn_connection := he'.contDiffOn.mul
      (h.contDiffOn_connection.comp hf.contDiffOn fun p hp => hz hp _)
    contDiffOn_first := h.contDiffOn_first.comp hf.contDiffOn fun p hp => hz hp _
    contDiffOn_second := he'.contDiffOn.mul
      (h.contDiffOn_second.comp hf.contDiffOn fun p hp => hz hp _)
    curvature_line t z hz' := by
      have h1 := (wirtinger_rotate (f := fun w => (s t w : ℂ))
        (ofRealCLM.differentiableAt.comp _ (hx h.contDiffOn_line t hz'))).2
      rw [hd h.contDiffOn_connection t hz', h1, map_mul, conj_conj, ofReal_zero]
      linear_combination conj (exp (I * k * t)) * h.curvature_line t _ (hz hz' t) -
        c * conj (q t (exp (I * k * t) * z)) * exp_mul_conj_exp k t
    deriv_first t z hz' := by
      rw [(hD h.contDiffOn_first t hz').2.2, (hb t hz').1]
      exact h.deriv_first t _ (hz hz' t)
    curvature_plane t z hz' := by
      have h1 := hx h.contDiffOn_connection t hz'
      have h2 := (wirtinger_const_mul (conj (exp (I * k * t))) (h1.comp z
        (by fun_prop : DifferentiableAt ℝ (fun w => exp (I * k * t) * w) z))).1
      simp only [Function.comp_def] at h2
      rw [h2, (wirtinger_rotate h1).1, mul_left_comm, hee, mul_one, norm_mul, norm_conj, hn,
        one_mul]
      exact h.curvature_plane t _ (hz hz' t)
    deriv_second t z hz' := by
      rw [hd h.contDiffOn_second t hz', (hα t hz').2, ofReal_zero]
      linear_combination conj (exp (I * k * t)) * h.deriv_second t _ (hz hz' t)
    norm_first_sq_le t z hz' := h.norm_first_sq_le t _ (hz hz' t)
    norm_second_sq_le t z hz' := by
      rw [norm_mul, norm_conj, hn, one_mul]
      exact h.norm_second_sq_le t _ (hz hz' t)
    norm_del_first_sq_le t z hz' := by
      rw [(hα t hz').1, norm_mul, hn, one_mul]
      exact h.norm_del_first_sq_le t _ (hz hz' t)
    norm_dbar_first_le t z hz' := by
      rw [(hα t hz').2, norm_mul, norm_conj, hn, one_mul]
      exact h.norm_dbar_first_le t _ (hz hz' t)
    norm_second_deriv_le t z hz' := by
      rw [(hb t hz').1, (hb t hz').2, norm_mul, norm_mul, norm_conj, hn, one_mul, one_mul]
      exact h.norm_second_deriv_le t _ (hz hz' t) }

/-- The winding number of a rotated section. -/
theorem HasWinding.rotate {m : ℤ} {r r' : ℝ} {α : ℂ → ℂ} (h : HasWinding m r r' α) (k t : ℝ) :
    HasWinding m r r' fun z => α (exp (I * k * t) * z) := by
  obtain ⟨θ, hθ, h1⟩ := h
  refine ⟨fun z => θ (exp (I * k * t) * z) + m * (k * t), (hθ.comp (by fun_prop) fun z hz => ?_).add
    continuousOn_const, fun z hz hz' => ?_⟩
  · rwa [mem_ofPred_eq, norm_exp_mul]
  · have h2 := h1 (exp (I * k * t) * z) (by rwa [norm_exp_mul]) (by rwa [norm_exp_mul])
    rw [norm_exp_mul] at h2
    refine h2.trans ?_
    rw [mul_div_assoc, mul_zpow, ← exp_int_mul]
    push_cast
    rw [mul_add, exp_add, show I * (m * (k * t)) = m * (I * k * t) by ring]
    ring

end SeibergWitten.VortexLine
