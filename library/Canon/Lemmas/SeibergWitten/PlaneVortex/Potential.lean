/-
The potential of the vortex with given zeros.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Barrier
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Polynomial.Basic

/-!
# The potential of a vortex

For every monic polynomial `P` there is exactly one real function `g` for which `P exp g` is a
vortex, the potential. It depends continuously on `P`, with constants that depend on the degree
only.

## Main definitions

* `SeibergWitten.PlaneVortex.potential`: the potential.

## Main results

* `SeibergWitten.PlaneVortex.potential_eq`: uniqueness of the potential.
* `SeibergWitten.PlaneVortex.exists_abs_potential_sub_le`: the potential is continuous.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {P Q : ℂ[X]} {g : ℂ → ℝ}

variable (κ P) in
/-- The potential of the vortex with the zeros of `P`: the real function `g` for which `P exp g` is
a vortex. -/
def potential : ℂ → ℝ :=
  Classical.epsilon fun g => ContDiff ℝ ∞ g ∧
    IsVortex κ (realConnection g) fun z => P.eval z * Real.exp (g z)

/-- The potential is smooth and defines a vortex. -/
theorem potential_spec (hκ : 0 < κ) (hP : P.Monic) : ContDiff ℝ ∞ (potential κ P) ∧
    IsVortex κ (realConnection (potential κ P)) fun z => P.eval z * Real.exp (potential κ P z) :=
  Classical.epsilon_spec (exists_isVortex_eval hκ hP)

/-- The norm of a vortex is that of its potential. -/
theorem IsVortex.re_eq_potential {q α u : ℂ → ℂ} (h : IsVortex κ q α) (hκ : 0 < κ) (hP : P.Monic)
    (hu : ContDiff ℝ ∞ u) (hα : ∀ z, α z = P.eval z * exp (u z)) (z : ℂ) :
    (u z).re = potential κ P z := by
  obtain ⟨h1, h2⟩ := potential_spec hκ hP
  obtain ⟨f, -, hf, -⟩ := h2.exists_gauge hκ h hP.ne_zero (u := fun z => potential κ P z)
    (ofRealCLM.contDiff.comp h1) hu (fun z => by rw [ofReal_exp]) hα
  have hd : Dense {z : ℂ | P.eval z = 0}ᶜ :=
    ((P.rootSet_finite ℂ).subset fun z (hz : P.eval z = 0) =>
      (mem_rootSet_of_ne hP.ne_zero).2 (by simpa using hz)).countable.dense_compl ℝ
  refine congrFun (Continuous.ext_on hd (continuous_re.comp hu.continuous) h1.continuous
    fun z hz => ?_) z
  have h3 := congrArg norm (hf z)
  rw [hα, norm_mul (exp _), mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp] at h3
  exact Real.exp_injective (mul_left_cancel₀ (norm_ne_zero_iff.2 hz) h3)

/-- The potential is unique. -/
theorem potential_eq (hκ : 0 < κ) (hP : P.Monic) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => P.eval z * Real.exp (g z)) :
    potential κ P = g :=
  funext fun z => (h.re_eq_potential hκ hP (u := fun z => g z) (ofRealCLM.contDiff.comp hg)
    (fun z => by rw [ofReal_exp]) z).symm

/-- The equation of the potential. -/
theorem laplacian_potential (hκ : 0 < κ) (hP : P.Monic) (z : ℂ) :
    Δ (potential κ P) z = κ * (‖P.eval z‖ ^ 2 * Real.exp (2 * potential κ P z) - 1) := by
  obtain ⟨h1, h2⟩ := potential_spec hκ hP
  have h3 := h2.curvature_eq z
  rw [curvature_realConnection h1, norm_mul_exp_sq] at h3
  linarith

/-- Translates of vortices are vortices. -/
theorem IsVortex.comp_add_right {q α : ℂ → ℂ} (h : IsVortex κ q α) (a : ℂ) :
    IsVortex κ (fun z => q (z + a)) fun z => α (z + a) where
  contDiff_connection := h.contDiff_connection.comp (contDiff_id.add contDiff_const)
  contDiff_section := h.contDiff_section.comp (contDiff_id.add contDiff_const)
  dbar_eq_zero z := by
    rw [← h.dbar_eq_zero (z + a), dbar, dbar, wirtingerBar, wirtingerBar, fderiv_comp_add_right]
  curvature_eq z := by
    rw [← h.curvature_eq (z + a), wirtinger, wirtinger, fderiv_comp_add_right]
  norm_le_one z := h.norm_le_one (z + a)
  integrable := h.integrable.comp_add_right a

/-- The potential of a translate. -/
theorem potential_comp_X_add_C (hκ : 0 < κ) (hP : P.Monic) (a z : ℂ) :
    potential κ (P.comp (X + C a)) z = potential κ P (z + a) := by
  obtain ⟨h1, h2⟩ := potential_spec hκ hP
  exact ((h2.comp_add_right a).re_eq_potential hκ (hP.comp_X_add_C a)
    (u := fun z => potential κ P (z + a))
    (ofRealCLM.contDiff.comp (h1.comp (contDiff_id.add contDiff_const)))
    (fun z => by simp) z).symm

/-- The chain rule for multiplications. -/
theorem wirtinger_comp_mul_left {f : ℂ → ℂ} {c z : ℂ} (hf : DifferentiableAt ℝ f (c * z)) :
    DifferentiableAt ℝ (fun w => f (c * w)) z ∧
      wirtinger (fun w => f (c * w)) z = wirtinger f (c * z) * c ∧
        wirtingerBar (fun w => f (c * w)) z = wirtingerBar f (c * z) * conj c := by
  have h1 : DifferentiableAt ℂ (fun w => c * w) z := by fun_prop
  have h2 := wirtinger_comp_holomorphic (w := fun w => c * w) hf h1
  rw [deriv_const_mul_id] at h2
  exact ⟨hf.comp z (h1.restrictScalars ℝ), h2⟩

/-- Rotations of vortices are vortices. -/
theorem IsVortex.comp_mul_left {q α : ℂ → ℂ} (h : IsVortex κ q α) {a c : ℂ} (ha : ‖a‖ = 1)
    (hc : ‖c‖ = 1) : IsVortex κ (fun z => conj c * q (c * z)) fun z => a * α (c * z) where
  contDiff_connection :=
    contDiff_const.mul (h.contDiff_connection.comp (contDiff_const.mul contDiff_id))
  contDiff_section := contDiff_const.mul (h.contDiff_section.comp (contDiff_const.mul contDiff_id))
  dbar_eq_zero z := by
    obtain ⟨h1, -, h2⟩ :=
      wirtinger_comp_mul_left (h.contDiff_section.differentiable (by simp) (c * z))
    have h3 := h.dbar_eq_zero (c * z)
    rw [dbar] at h3 ⊢
    rw [(wirtinger_const_mul a h1).2, h2]
    linear_combination a * conj c * h3
  curvature_eq z := by
    obtain ⟨h1, h2, -⟩ :=
      wirtinger_comp_mul_left (h.contDiff_connection.differentiable (by simp) (c * z))
    rw [(wirtinger_const_mul _ h1).1, h2, mul_comm _ c, ← mul_assoc, conj_mul', hc, norm_mul, ha,
      ofReal_one, one_pow, one_mul, one_mul]
    exact h.curvature_eq (c * z)
  norm_le_one z := by
    rw [norm_mul, ha, one_mul]
    exact h.norm_le_one (c * z)
  integrable := by
    simp only [norm_mul, ha, one_mul]
    exact (rotation ⟨c, mem_sphere_zero_iff_norm.2 hc⟩).measurePreserving
      |>.integrable_comp_of_integrable h.integrable

/-- The potential of a rotation. -/
theorem potential_eq_comp_mul (hκ : 0 < κ) (hP : P.Monic) (hQ : Q.Monic) {a c : ℂ} (ha : ‖a‖ = 1)
    (hc : ‖c‖ = 1) (h : ∀ z, Q.eval z = a * P.eval (c * z)) (z : ℂ) :
    potential κ Q z = potential κ P (c * z) := by
  obtain ⟨h1, h2⟩ := potential_spec hκ hP
  exact ((h2.comp_mul_left ha hc).re_eq_potential hκ hQ (u := fun z => potential κ P (c * z))
    (ofRealCLM.contDiff.comp (h1.comp (contDiff_const.mul contDiff_id)))
    (fun z => by rw [h, ofReal_exp, mul_assoc]) z).symm

/-- The potentials of two polynomials of the same degree are close to each other at infinity. -/
theorem tendsto_potential_sub (hκ : 0 < κ) (hP : P.Monic) (hQ : Q.Monic)
    (h : P.natDegree = Q.natDegree) :
    Tendsto (fun z => potential κ Q z - potential κ P z) (cocompact ℂ) (𝓝 0) := by
  have hd' : Q.degree = P.degree := by
    rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hQ.ne_zero, h]
  have hd : (Q - P).degree < P.degree := hd' ▸ degree_sub_lt_left hd' hQ.ne_zero (by
    rw [hP.leadingCoeff, hQ.leadingCoeff])
  have hr {P : ℂ[X]} (hP : P.Monic) : ∀ᶠ z in cocompact ℂ, P.eval z ≠ 0 :=
    mem_of_superset (P.rootSet_finite ℂ).isCompact.compl_mem_cocompact fun z hz h =>
      hz ((mem_rootSet_of_ne hP.ne_zero).2 (by simpa using h))
  have h0 := (hr hP).and (hr hQ)
  have h1 := ((potential_spec hκ hQ).2.tendsto_norm hκ).div ((potential_spec hκ hP).2.tendsto_norm
    hκ) one_ne_zero
  have h2 : Tendsto (fun z => Q.eval z / P.eval z) (cocompact ℂ) (𝓝 1) := by
    have h3 := (isLittleO_cobounded_of_degree_lt hd).tendsto_div_nhds_zero.add_const 1
    rw [Metric.cobounded_eq_cocompact, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [h0] with z hz
    rw [eval_sub, sub_div, div_self hz.1, sub_add_cancel]
  have h3 := (h1.log (by norm_num)).sub (h2.norm.log (by norm_num))
  simp only [div_one, Real.log_one, norm_one, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h0] with z hz
  have h4 := norm_ne_zero_iff.2 hz.1
  have h5 := norm_ne_zero_iff.2 hz.2
  rw [Pi.div_apply, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.abs_exp, Real.abs_exp, norm_div, Real.log_div (by positivity) (by positivity),
    Real.log_mul h5 (Real.exp_pos _).ne', Real.log_mul h4 (Real.exp_pos _).ne', Real.log_exp,
    Real.log_exp, Real.log_div h5 h4]
  ring

/-- A bound of the potential from above. -/
private theorem potential_sub_le (hκ : 0 < κ) (hP : P.Monic) (hQ : Q.Monic)
    (h : P.natDegree = Q.natDegree) {b : ℂ → ℝ} {B η : ℝ} (hb : ContDiff ℝ ∞ b)
    (hbB : ∀ z, b z ∈ Set.Icc κ⁻¹ B ∧
      1 ≤ 2 * κ * ‖P.eval z * Real.exp (potential κ P z)‖ ^ 2 * b z - Δ b z) (hη : 0 < η)
    (hηB : 4 * κ * η * B ≤ 1) (hPQ : ∀ z, ‖P.eval z‖ ^ 2 * Real.exp (2 * potential κ P z) - η ≤
      ‖Q.eval z‖ ^ 2 * Real.exp (2 * potential κ P z)) (z : ℂ) :
    potential κ Q z - potential κ P z ≤ 4 * κ * η * B := by
  by_contra! hz
  have hP' := (potential_spec hκ hP).1
  have hQ' := (potential_spec hκ hQ).1
  have hκ' : 0 < κ⁻¹ := inv_pos.2 hκ
  set t := 4 * κ * η with ht
  have ht0 : 0 < t := by positivity
  set d : ℂ → ℝ := fun z => potential κ Q z - potential κ P z
  have hd : ContDiff ℝ 2 d := contDiff_infty.1 (hQ'.sub hP') 2
  have hD : ContDiff ℝ 2 (d - t • b) := hd.sub (contDiff_const.smul (contDiff_infty.1 hb 2))
  obtain ⟨w, hw⟩ := hD.continuous.exists_forall_ge' (x₀ := z) (by
    filter_upwards [(tendsto_potential_sub hκ hP hQ h).eventually_le_const
      (show 0 < t * κ⁻¹ by positivity)] with x hx
    have h1 := mul_le_mul_of_nonneg_left (hbB x).1.1 ht0.le
    have h2 := mul_le_mul_of_nonneg_left (hbB z).1.2 ht0.le
    have h3 : d x ≤ t * κ⁻¹ := hx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith)
  have h1 := laplacian_nonpos_of_isLocalMax hD.contDiffAt (z := w) (Eventually.of_forall hw)
  have h2 : Δ (d - t • b) w = Δ (potential κ Q) w - Δ (potential κ P) w - t * Δ b w := by
    have h3 : Δ d w = Δ (potential κ Q) w - Δ (potential κ P) w :=
      (contDiff_infty.1 hQ' 2).contDiffAt.laplacian_sub (contDiff_infty.1 hP' 2).contDiffAt
    have h4 := contDiff_infty.1 hb 2
    rw [← h3, ← smul_eq_mul, ← laplacian_smul t h4.contDiffAt]
    exact hd.contDiffAt.laplacian_sub (h4.const_smul t).contDiffAt
  have h3 : t * b w < d w := by
    have h4 := hw z
    have h5 := mul_le_mul_of_nonneg_left (hbB z).1.2 ht0.le
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h4
    linarith
  rw [h2, laplacian_potential hκ hP, laplacian_potential hκ hQ] at h1
  obtain ⟨⟨h4, h5⟩, h6⟩ := hbB w
  rw [norm_mul_exp_sq] at h6
  have h7 := hPQ w
  have h8 : ‖Q.eval w‖ ^ 2 * Real.exp (2 * potential κ Q w) =
      ‖Q.eval w‖ ^ 2 * Real.exp (2 * potential κ P w) * Real.exp (2 * d w) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 3
    simp only [d]
    ring
  have h9 : 1 + 2 * (t * b w) ≤ Real.exp (2 * d w) := by
    linarith [Real.add_one_le_exp (2 * d w)]
  have h10 : t * b w ≤ 1 := (mul_le_mul_of_nonneg_left h5 ht0.le).trans hηB
  have h11 : 0 ≤ t * b w := mul_nonneg ht0.le (hκ'.le.trans h4)
  rw [h8] at h1
  set H := ‖Q.eval w‖ ^ 2 * Real.exp (2 * potential κ P w)
  have hH : 0 ≤ H := by positivity
  set A := ‖P.eval w‖ ^ 2 * Real.exp (2 * potential κ P w)
  have h12 : (A - η) * (1 + 2 * (t * b w)) ≤ H * Real.exp (2 * d w) :=
    (mul_le_mul_of_nonneg_right h7 (by linarith)).trans (mul_le_mul_of_nonneg_left h9 hH)
  have h13 := mul_le_mul_of_nonneg_left h12 hκ.le
  have h14 := mul_le_mul_of_nonneg_left h6 ht0.le
  have h15 : κ * η * (1 + 2 * (t * b w)) ≤ κ * η * 3 := by
    gcongr
    linarith
  have h16 : 0 < κ * η := by positivity
  nlinarith

/-- **The potential depends continuously on the polynomial**, with constants that depend on the
degree only. -/
theorem exists_abs_potential_sub_le (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {P Q : ℂ[X]} {η : ℝ},
    P.Monic → Q.Monic → P.natDegree = m → Q.natDegree = m → 0 < η → C * η ≤ 1 →
      (∀ z, |‖Q.eval z‖ ^ 2 - ‖P.eval z‖ ^ 2| * Real.exp (2 * potential κ P z) ≤ η) →
        ∀ z, |potential κ Q z - potential κ P z| ≤ C * η := by
  obtain ⟨B, hB⟩ := exists_barrier hκ m
  have hle {P Q : ℂ[X]} {η : ℝ} (hP : P.Monic) (hQ : Q.Monic) (hPm : P.natDegree = m)
      (hQm : Q.natDegree = m) (hη : 0 < η) (hηB : 4 * κ * η * |B| ≤ 1)
      (h : ∀ z, ‖P.eval z‖ ^ 2 * Real.exp (2 * potential κ P z) - η ≤
        ‖Q.eval z‖ ^ 2 * Real.exp (2 * potential κ P z)) (z : ℂ) :
      potential κ Q z - potential κ P z ≤ 4 * κ * η * |B| := by
    obtain ⟨h1, h2⟩ := potential_spec hκ hP
    obtain ⟨b, hb, hbB⟩ := hB h2 hP hPm (u := fun z => potential κ P z) (ofRealCLM.contDiff.comp h1)
      fun z => by rw [ofReal_exp]
    exact potential_sub_le hκ hP hQ (hPm.trans hQm.symm) hb
      (fun z => ⟨⟨(hbB z).1.1, (hbB z).1.2.trans (le_abs_self B)⟩, (hbB z).2.2⟩) hη hηB h z
  refine ⟨32 * κ * (|B| + 1), by positivity, fun {P Q η} hP hQ hPm hQm hη hηC h z => ?_⟩
  have h0 : 0 < κ * η := by positivity
  have h1 : 0 ≤ κ * η * |B| := by positivity
  have h2 := hle hP hQ hPm hQm hη (by linarith) fun w => by
    have h3 := mul_le_mul_of_nonneg_right (neg_abs_le (‖Q.eval w‖ ^ 2 - ‖P.eval w‖ ^ 2))
      (Real.exp_pos (2 * potential κ P w)).le
    linarith [h w]
  have h3 := hle (η := 8 * η) hQ hP hQm hPm (by positivity) (by linarith) (fun w => by
    have h3 : Real.exp (2 * potential κ Q w) = Real.exp (2 * potential κ P w) *
        Real.exp (2 * (potential κ Q w - potential κ P w)) := by
      rw [← Real.exp_add]
      ring_nf
    have h4 : Real.exp (2 * (potential κ Q w - potential κ P w)) ≤ 8 :=
      (Real.exp_le_exp.2 (show _ ≤ 1 by linarith [h2 w])).trans
        (Real.exp_one_lt_three.le.trans (by norm_num))
    have h5 := mul_le_mul (h w) h4 (Real.exp_pos _).le hη.le
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self (‖Q.eval w‖ ^ 2 - ‖P.eval w‖ ^ 2))
      (Real.exp_pos (2 * potential κ Q w)).le
    rw [mul_assoc, ← h3] at h5
    linarith) z
  rw [abs_le]
  constructor <;> linarith [h2 z]

end SeibergWitten.PlaneVortex
