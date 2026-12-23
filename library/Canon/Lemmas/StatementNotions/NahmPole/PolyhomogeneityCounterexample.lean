/-
Solutions of the linearised equations that are not polyhomogeneous.
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.Gauge.NahmPole.StarFrame
import Canon.Lemmas.Gauge.NahmPole.Symbol
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Interpolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kernel elements need not be polyhomogeneous without expansions of the fields

On the half space with the flat metric let `ρ = y² sin (1/y)` and rotate the first two members of
an `su(2)` triple by the angle `ρ (y)`: this is the gauge transform of the Nahm pole by
`exp (ρ t₂)`.  The fields still solve the equations and differ from the pole by bounded terms,
and the transform of the kernel element `y (t₀ dx⁰ - t₁ dx¹)` is not polyhomogeneous.

## Main results

* `KapustinWitten.StatementNotions.exists_solution_not_isPolyhomogeneousOn`: polyhomogeneity of the
  kernel needs polyhomogeneity of the fields.
-/

open Set Filter MeasureTheory Matrix
open scoped ContDiff Topology

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A skew two-form with the six components `p` plus the star of `Ω` vanishes when they cancel. -/
theorem add_starTwo_eq_zero {P Ω : Fin 4 → Fin 4 → 𝔸} (hP : ∀ μ ν, P ν μ = -P μ ν)
    (hQ : ∀ μ ν, Ω ν μ = -Ω μ ν)
    (h : P 0 1 = -Ω 2 3 ∧ P 1 2 = -Ω 0 3 ∧ P 2 0 = -Ω 1 3 ∧ P 0 3 = -Ω 1 2 ∧ P 1 3 = -Ω 2 0 ∧
      P 2 3 = -Ω 0 1) :
    (fun μ ν => P μ ν + starTwo 1 Ω μ ν) = 0 := by
  obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_one_values hQ
  have hneg : ∀ μ ν, starTwo 1 Ω ν μ = -starTwo 1 Ω μ ν := fun μ ν => by
    simp only [starTwo, leviCivita_swap_first μ ν, neg_mul, neg_smul, Finset.sum_neg_distrib,
      smul_neg]
  have hd : ∀ (R : Fin 4 → Fin 4 → 𝔸), (∀ μ ν, R ν μ = -R μ ν) → ∀ μ, R μ μ = 0 := fun R hR μ => by
    have h2 : (2 : ℝ) • R μ μ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hR μ μ)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  obtain ⟨p01, p12, p20, p03, p13, p23⟩ := h
  funext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [hd P hP, hd _ hneg, hP 0 1, hP 2 0, hP 0 3, hP 1 2, hP 1 3, hP 2 3, hneg 0 1,
      hneg 2 0, hneg 0 3, hneg 1 2, hneg 1 3, hneg 2 3, s01, s12, s20, s03, s13, s23, p01, p12,
      p20, p03, p13, p23]

/-- The equations and their linearisation for a rotated pole at one point. -/
theorem rotated_pole_equations {T : Fin 3 → 𝔸} (h01 : T 0 * T 1 - T 1 * T 0 = T 2)
    (h12 : T 1 * T 2 - T 2 * T 1 = T 0) (h20 : T 2 * T 0 - T 0 * T 2 = T 1) (y a a' : ℝ)
    (hy : y ≠ 0) :
    jetEquations (1 : Matrix (Fin 4) (Fin 4) ℝ) 0
        (Pi.single 3 (a • T 2), Pi.single 3 (Pi.single 3 (a' • T 2)))
        (![y⁻¹ • T 0, y⁻¹ • T 1, y⁻¹ • T 2, 0],
          Pi.single 3 ![-(y⁻¹ * y⁻¹) • T 0 - (y⁻¹ * a) • T 1,
            -(y⁻¹ * y⁻¹) • T 1 + (y⁻¹ * a) • T 0, -(y⁻¹ * y⁻¹) • T 2, 0]) = 0 ∧
      jetLinearization (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 (Pi.single 3 (a • T 2))
        ![y⁻¹ • T 0, y⁻¹ • T 1, y⁻¹ • T 2, 0]
        ((0, 0), (![y • T 0, -(y • T 1), 0, 0],
          Pi.single 3 ![T 0 - (y * a) • T 1, -(T 1 + (y * a) • T 0), 0, 0])) = 0 := by
  have h10 : T 1 * T 0 = T 0 * T 1 - T 2 := by rw [← h01]; abel
  have h21 : T 2 * T 1 = T 1 * T 2 - T 0 := by rw [← h12]; abel
  have h02 : T 0 * T 2 = T 2 * T 0 - T 1 := by rw [← h20]; abel
  constructor
  · refine Prod.ext ?_ ?_
    · refine add_starTwo_eq_zero (fun μ ν => ?_) (fun μ ν => ?_) ?_
      · abel
      · abel
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [smul_sub, smul_smul, h10, h21, h02, mul_comm]
    · simp [jetEquations, divergence, Fin.sum_univ_four, Matrix.one_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine add_starTwo_eq_zero (fun μ ν => ?_) (fun μ ν => ?_) ?_
      · abel
      · abel
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [smul_sub, smul_smul, h10, h21, h02, hy, mul_comm]
    · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply]
    · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, smul_smul, mul_comm]

/-- The angle `y² sin (1/y)`. -/
def angle (y : ℝ) : ℝ := y ^ 2 * Real.sin y⁻¹

/-- Its derivative, bounded but without limit at zero. -/
def angleDeriv (y : ℝ) : ℝ := 2 * y * Real.sin y⁻¹ - Real.cos y⁻¹

/-- `angleDeriv` is the derivative of the angle away from zero. -/
theorem hasDerivAt_angle {y : ℝ} (hy : y ≠ 0) : HasDerivAt angle (angleDeriv y) y := by
  refine ((hasDerivAt_pow 2 y).mul (hasDerivAt_inv hy).sin).congr_deriv ?_
  simp only [angleDeriv, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
  field_simp
  ring

/-- The derivative of the angle is smooth away from zero. -/
theorem contDiffAt_angleDeriv {y : ℝ} (hy : y ≠ 0) : ContDiffAt ℝ ∞ angleDeriv y :=
  ((contDiffAt_const.mul contDiffAt_id).mul (contDiffAt_inv ℝ hy).sin).sub
    (contDiffAt_inv ℝ hy).cos

/-- The angle is smooth away from zero. -/
theorem contDiffAt_angle {y : ℝ} (hy : y ≠ 0) : ContDiffAt ℝ ∞ angle y :=
  (contDiffAt_id.pow 2).mul (contDiffAt_inv ℝ hy).sin

/-- The angle is at most `y²` in absolute value. -/
theorem abs_angle_le (y : ℝ) : |angle y| ≤ y ^ 2 := by
  rw [angle, abs_mul, abs_of_nonneg (sq_nonneg y)]
  exact mul_le_of_le_one_right (sq_nonneg y) (Real.abs_sin_le_one _)

/-- The triple turned by the angle about its last member. -/
def turned (t : Fin 3 → 𝔸) (y : ℝ) : Fin 3 → 𝔸 :=
  ![Real.cos (angle y) • t 0 + Real.sin (angle y) • t 1,
    -Real.sin (angle y) • t 0 + Real.cos (angle y) • t 1, t 2]

/-- Turning keeps the relations of the triple. -/
theorem turned_relations {t : Fin 3 → 𝔸} (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (y : ℝ) :
    turned t y 0 * turned t y 1 - turned t y 1 * turned t y 0 = turned t y 2 ∧
      turned t y 1 * turned t y 2 - turned t y 2 * turned t y 1 = turned t y 0 ∧
      turned t y 2 * turned t y 0 - turned t y 0 * turned t y 2 = turned t y 1 := by
  have h10 : t 1 * t 0 = t 0 * t 1 - t 2 := by rw [← h01]; abel
  have h21 : t 2 * t 1 = t 1 * t 2 - t 0 := by rw [← h12]; abel
  have h02 : t 0 * t 2 = t 2 * t 0 - t 1 := by rw [← h20]; abel
  simp only [turned, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, h10, h21, h02]
  refine ⟨?_, by module, by module⟩
  match_scalars <;> linarith [Real.sin_sq_add_cos_sq (angle y)]

/-- The derivatives of the first two members of the turned triple. -/
theorem hasDerivAt_turned (t : Fin 3 → 𝔸) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun s => turned t s 0) (angleDeriv y • turned t y 1) y ∧
      HasDerivAt (fun s => turned t s 1) (-(angleDeriv y • turned t y 0)) y := by
  have hc := (hasDerivAt_angle hy).cos
  have hs := (hasDerivAt_angle hy).sin
  constructor
  · refine ((hc.smul_const (t 0)).add (hs.smul_const (t 1))).congr_deriv ?_
    simp only [turned, Matrix.cons_val_one, Matrix.cons_val_zero]
    module
  · refine ((hs.neg.smul_const (t 0)).add (hc.smul_const (t 1))).congr_deriv ?_
    simp only [turned, Matrix.cons_val_zero]
    module

/-- The jet of components that depend on the height alone. -/
theorem jet_of_height {F : Fin 4 → ℝ → 𝔸} {F' : Fin 4 → 𝔸} {z : Coord}
    (h : ∀ ν, HasDerivAt (F ν) (F' ν) (z 3)) :
    jet (fun v ν => F ν (v 3)) z = (fun ν => F ν (z 3), Pi.single 3 F') := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have hd : HasFDerivAt (fun v : Coord => F ν (v 3))
      ((ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).smulRight (F' ν)) z :=
    ((h ν).hasFDerivAt.comp z (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
      (by ext v; simp)
  simp only [jet, hd.fderiv, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rcases eq_or_ne μ 3 with rfl | hμ
  · simp
  · simp [hμ]

/-- The turned connection: its component on `dy`. -/
def turnedConnection (t : Fin 3 → 𝔸) (z : Coord) (ν : Fin 4) : 𝔸 :=
  ![0, 0, 0, -angleDeriv (z 3) • t 2] ν

/-- The turned pole. -/
def turnedPole (t : Fin 3 → 𝔸) (z : Coord) (ν : Fin 4) : 𝔸 :=
  ![(z 3)⁻¹ • turned t (z 3) 0, (z 3)⁻¹ • turned t (z 3) 1, (z 3)⁻¹ • t 2, 0] ν

/-- The turned kernel element `y (t₀ dx⁰ - t₁ dx¹)`, a component `ϕ`. -/
def turnedKernel (t : Fin 3 → 𝔸) (z : Coord) (ν : Fin 4) : 𝔸 :=
  ![z 3 • turned t (z 3) 0, -(z 3 • turned t (z 3) 1), 0, 0] ν

/-- The turned triple is smooth above the boundary. -/
theorem contDiffOn_turned (t : Fin 3 → 𝔸) (a : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Coord => turned t (z 3) a) upperPart := by
  intro z hz
  have hρ : ContDiffAt ℝ ∞ (fun w : Coord => angle (w 3)) z :=
    (contDiffAt_angle (show 0 < z 3 from hz).ne').comp z (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
  fin_cases a
  · exact ((hρ.cos.smul contDiffAt_const).add (hρ.sin.smul contDiffAt_const)).contDiffWithinAt
  · exact ((hρ.sin.neg.smul contDiffAt_const).add
      (hρ.cos.smul contDiffAt_const)).contDiffWithinAt
  · exact contDiffWithinAt_const

/-- A polyhomogeneous function on the half space is conormal of some order. -/
theorem exists_isConormal_of_isPolyhomogeneousOn {f : Coord → 𝔸}
    (h : IsPolyhomogeneousOn {z | 0 ≤ z 3} f) : ∃ b, IsConormal b univ f := by
  obtain ⟨-, hsm, I, c, hfin, -, hexp⟩ := h
  have hs : ∀ z ∈ upperPart, ContDiffAt ℝ ∞ f z := fun z hz =>
    hsm.contDiffAt (mem_of_superset (isOpen_upperPart.mem_nhds hz)
      fun w hw => ⟨show 0 ≤ w 3 from (show 0 < w 3 from hw).le, hw⟩)
  obtain ⟨m, hm⟩ := ((hfin 0).image fun q => q.1.re).bddBelow
  have hempty : {q ∈ I | q.1.re ≤ min m 0 - 1} = ∅ := by
    refine eq_empty_of_forall_notMem fun q ⟨hq, hle⟩ => ?_
    have h1 := min_le_left m 0
    have h2 := min_le_right m 0
    have := hm ⟨q, ⟨hq, by linarith⟩, rfl⟩
    linarith
  set b := min m 0 - 1
  refine ⟨b, fun n => ⟨fun z hz => hs z hz.2, fun l _ K hK _ => ?_⟩⟩
  refine hK.induction_on (p := fun V => ∃ C : ℝ, ∀ z ∈ V ∩ upperPart,
    ‖conormalDeriv l f z‖ ≤ C * z 3 ^ b) ⟨0, by simp⟩ ?_ ?_ fun x _ => ?_
  · exact fun V V' hV ⟨C, hC⟩ => ⟨C, fun z hz => hC z ⟨hV hz.1, hz.2⟩⟩
  · rintro V V' ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨max C C', fun z hz => ?_⟩
    have hy := Real.rpow_nonneg (show 0 < z 3 from hz.2).le b
    rcases hz.1 with h' | h'
    · exact (hC z ⟨h', hz.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy)
    · exact (hC' z ⟨h', hz.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy)
  · rcases lt_trichotomy (x 3) 0 with hx | hx | hx
    · refine ⟨{z | z 3 < 0}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (continuous_apply 3) continuous_const).mem_nhds hx), 0, fun z hz => ?_⟩
      exact absurd (show z 3 < 0 from hz.1) (show 0 < z 3 from hz.2).not_gt
    · obtain ⟨C, hC⟩ := hexp b l x (show (0 : ℝ) ≤ x 3 from hx.ge) hx
      simp only [hempty, finsum_mem_empty, sub_zero] at hC
      obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hC
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, C, fun z hz =>
        hVs ⟨hz.1, show 0 ≤ z 3 from (show 0 < z 3 from hz.2).le, hz.2⟩⟩
    · have hc : ContinuousAt (fun z : Coord => ‖conormalDeriv l f z‖ / z 3 ^ b) x :=
        ((contDiffAt_conormalDeriv (hs x hx) l).continuousAt.norm).div
          ((continuous_apply 3).continuousAt.rpow_const (Or.inl hx.ne'))
          (Real.rpow_pos_of_pos hx b).ne'
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))),
        ‖conormalDeriv l f x‖ / x 3 ^ b + 1, fun z hz => ?_⟩
      exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hz.2 b)).1 hz.1).le

/-- The turned kernel element is not polyhomogeneous. -/
theorem not_isPolyhomogeneousOn_turnedKernel {t : Fin 3 → 𝔸} (ht : t 1 ≠ 0)
    {f : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hf : (fun z => ((0 : Fin 4 → 𝔸), turnedKernel t z)) =ᵐ[volume.restrict upperPart] f) :
    ¬ IsPolyhomogeneousOn {z | 0 ≤ z 3} f := by
  intro hp
  obtain ⟨b, hb⟩ := exists_isConormal_of_isPolyhomogeneousOn hp
  set d : Coord → 𝔸 := fun z => z 3 • turned t (z 3) 0 - z 3 • t 0
  have hcont : ContinuousOn (fun z => ((0 : Fin 4 → 𝔸), turnedKernel t z)) upperPart := by
    refine continuousOn_const.prodMk (continuousOn_pi.2 fun ν => ?_)
    fin_cases ν
    · exact (continuous_apply 3).continuousOn.smul (contDiffOn_turned t 0).continuousOn
    · exact ((continuous_apply 3).continuousOn.smul (contDiffOn_turned t 1).continuousOn).neg
    · exact continuousOn_const
    · exact continuousOn_const
  have heq : EqOn (fun z => ((0 : Fin 4 → 𝔸), turnedKernel t z)) f upperPart :=
    Measure.eqOn_of_ae_eq hf hcont
      (fun z hz => ((hb 0).1 z ⟨mem_univ z, hz⟩).continuousAt.continuousWithinAt)
      (by rw [isOpen_upperPart.interior_eq]; exact subset_closure)
  let pr : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] 𝔸 :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  have hlin : ∀ n, IsConormalUpTo n (min b 0) univ fun z : Coord => z 3 • -t 0 := fun n => by
    have hsm : ∀ z, ContDiffAt ℝ ∞ (fun w : Coord => w 3 • -t 0) z := fun z =>
      ((contDiff_apply ℝ ℝ (3 : Fin 4)).smul contDiff_const).contDiffAt
    refine ⟨fun z _ => hsm z, fun l _ K hK _ => ?_⟩
    have hc : Continuous (conormalDeriv l fun w : Coord => w 3 • -t 0) :=
      continuous_iff_continuousAt.2 fun z => (contDiffAt_conormalDeriv (hsm z) l).continuousAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := conormalDeriv l
      fun w : Coord => w 3 • -t 0) hc.continuousOn
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (continuous_apply 3).continuousOn
    refine ⟨max B 0 * max R 1 ^ (-min b 0), fun z hz => (hB z hz.1).trans ?_⟩
    have hy : 0 < z 3 := hz.2
    have hzR : z 3 ≤ max R 1 := ((le_abs_self _).trans (hR z hz.1)).trans (le_max_left _ _)
    refine (le_max_left B 0).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right (le_max_right _ _) ?_
    rw [Real.rpow_neg (by positivity), inv_mul_eq_div, one_le_div (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos hy hzR (min_le_right _ _)
  have hd : IsConormal (min b 0) univ d := fun n => by
    refine ((((hb n).clm isOpen_univ pr).mono (min_le_left _ _)).add isOpen_univ (hlin n)).congr
      isOpen_univ fun z hz => ?_
    simp only [pr, d, ← heq hz.2, turnedKernel, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_neg, sub_eq_add_neg]
    rfl
  have hd0 : IsConormalUpTo 0 3 univ d := by
    refine ⟨fun z hz => (hd 0).1 z hz, fun l hl K hK _ => ⟨‖t 0‖ + ‖t 1‖, fun z hz => ?_⟩⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have hy : 0 < z 3 := hz.2
    have hρ := abs_angle_le (z 3)
    have h1 : |Real.cos (angle (z 3)) - 1| ≤ z 3 ^ 2 := by
      have := Real.abs_cos_sub_cos_le (angle (z 3)) 0
      simp only [Real.cos_zero, sub_zero] at this
      linarith
    have h2 : |Real.sin (angle (z 3))| ≤ z 3 ^ 2 := Real.abs_sin_le_abs.trans hρ
    have he : d z = (z 3 * (Real.cos (angle (z 3)) - 1)) • t 0 +
        (z 3 * Real.sin (angle (z 3))) • t 1 := by
      simp only [d, turned, Matrix.cons_val_zero]
      module
    simp only [conormalDeriv, he, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hy,
      add_mul, mul_comm ‖t 0‖, mul_comm ‖t 1‖, show z 3 ^ 3 = z 3 * z 3 ^ 2 by ring]
    gcongr
  have h52 : IsConormal (3 - 1 / 2) univ d := IsConormal.of_bound isOpen_univ hd hd0 one_half_pos
  obtain ⟨C, hC⟩ := (h52 1).2 [3] le_rfl (Metric.closedBall 0 1) (isCompact_closedBall _ _)
    (subset_univ _)
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → Real.sin s⁻¹ = 0 → Real.cos s⁻¹ = 1 →
      s ^ 2 * ‖t 1‖ ≤ C * s ^ (3 - 1 / 2 : ℝ) := by
    intro s hs hs1 hsin hcos
    set z : Coord := Pi.single 3 s
    have hz3 : z 3 = s := by simp [z]
    have hF : HasDerivAt (fun r => r • turned t r 0 - r • t 0) (-(s • t 1)) s := by
      refine ((((hasDerivAt_id s).smul (hasDerivAt_turned t hs.ne').1)).sub
        ((hasDerivAt_id s).smul_const (t 0))).congr_deriv ?_
      simp [turned, angle, angleDeriv, hsin, hcos]
    have hdz : HasFDerivAt d ((ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).smulRight
        (-(s • t 1))) z := by
      rw [← hz3] at hF
      refine (hF.hasFDerivAt.comp z
        (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
      ext v
      simp [hz3]
    have := hC z ⟨by
      rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_single, Real.norm_of_nonneg hs.le]
      exact hs1, show 0 < z 3 from hz3.symm ▸ hs⟩
    simp only [conormalDeriv, if_pos, hdz.fderiv, hz3] at this
    rw [show s ^ 2 * ‖t 1‖ = ‖s • ((ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ).smulRight
      (-(s • t 1))) (Pi.single 3 1)‖ by
        simp [norm_smul, abs_of_pos hs]; ring]
    exact this
  have htend : Tendsto (fun n : ℕ => (((n : ℝ) + 1) * (2 * Real.pi))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity))
  have hlim : Tendsto (fun s : ℝ => C * s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const (0 : ℝ) (1 / 2) (Or.inr (by norm_num))).tendsto.const_mul
      C).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1 := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  obtain ⟨n, ⟨hn, hn1⟩, hn2⟩ := ((htend.eventually (hpos.and hle)).and
    (htend.eventually (hlim.eventually (gt_mem_nhds (norm_pos_iff.2 ht))))).exists
  set s := (((n : ℝ) + 1) * (2 * Real.pi))⁻¹
  have hsi : s⁻¹ = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by simp [s]
  have := key s hn hn1 (by rw [hsi]; simpa using Real.sin_periodic.nat_mul_eq (n + 1))
    (by rw [hsi]; exact Real.cos_nat_mul_two_pi _)
  rw [show (3 - 1 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_two] at this
  nlinarith [pow_pos (show 0 < s from hn) 2]

/-- **Polyhomogeneity of the kernel needs polyhomogeneity of the fields.**  For every nonzero
`su(2)` triple there are fields on the half space that solve the equations and differ from the
pole by bounded terms, and a solution of the linearised equations bounded by `y`, so in
`y^λ L²` near the boundary for `λ < 3/2`, that is almost everywhere equal to no function
polyhomogeneous at `y = 0`. -/
theorem exists_solution_not_isPolyhomogeneousOn {t : Fin 3 → 𝔸}
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) (ht : t 1 ≠ 0) :
    ∃ (A Φ ψ : Coord → Fin 4 → 𝔸) (C : ℝ),
      (∀ ν, ContDiffOn ℝ ∞ (fun z => A z ν) upperPart ∧ ContDiffOn ℝ ∞ (fun z => Φ z ν) upperPart ∧
        ContDiffOn ℝ ∞ (fun z => ψ z ν) upperPart) ∧
      (∀ z ν, A z ν ∈ Submodule.span ℝ (range t) ∧ Φ z ν ∈ Submodule.span ℝ (range t) ∧
        ψ z ν ∈ Submodule.span ℝ (range t)) ∧
      (∀ z : Coord, 0 < z 3 →
        jetEquations (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 (jet A z) (jet Φ z) = 0 ∧
        jetLinearization (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 (A z) (Φ z) (0, jet ψ z) = 0) ∧
      (∀ z : Coord, 0 < z 3 → z 3 ≤ 1 → ∀ ν, ‖A z ν‖ ≤ C ∧
        ‖Φ z ν - ![(z 3)⁻¹ • t 0, (z 3)⁻¹ • t 1, (z 3)⁻¹ • t 2, 0] ν‖ ≤ C ∧
        ‖ψ z ν‖ ≤ C * z 3) ∧
      ∀ f : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸),
        (fun z => ((0 : Fin 4 → 𝔸), ψ z)) =ᵐ[volume.restrict upperPart] f →
          ¬ IsPolyhomogeneousOn {z | 0 ≤ z 3} f := by
  refine ⟨turnedConnection t, turnedPole t, turnedKernel t, 3 * (‖t 0‖ + ‖t 1‖ + ‖t 2‖),
    fun ν => ?_, fun z ν => ?_, fun z hz => ?_, fun z hz h1 ν => ?_,
    fun f hf => not_isPolyhomogeneousOn_turnedKernel ht hf⟩
  · have hy : ContDiffOn ℝ ∞ (fun z : Coord => z 3) upperPart := (contDiff_apply ℝ ℝ 3).contDiffOn
    have hi := hy.inv fun z hz => (show 0 < z 3 from hz).ne'
    have ha : ContDiffOn ℝ ∞ (fun z : Coord => angleDeriv (z 3)) upperPart := fun z hz =>
      ((contDiffAt_angleDeriv (show 0 < z 3 from hz).ne').comp z
        (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt).contDiffWithinAt
    fin_cases ν
    · exact ⟨contDiffOn_const, hi.smul (contDiffOn_turned t 0),
        hy.smul (contDiffOn_turned t 0)⟩
    · exact ⟨contDiffOn_const, hi.smul (contDiffOn_turned t 1),
        (hy.smul (contDiffOn_turned t 1)).neg⟩
    · exact ⟨contDiffOn_const, hi.smul contDiffOn_const, contDiffOn_const⟩
    · exact ⟨ha.neg.smul contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  · have hm : ∀ a, turned t (z 3) a ∈ Submodule.span ℝ (range t) := fun a => by
      have h : ∀ b, t b ∈ Submodule.span ℝ (range t) := fun b => Submodule.subset_span ⟨b, rfl⟩
      fin_cases a <;> simp [turned, add_mem, Submodule.smul_mem, h]
    fin_cases ν <;> simp [turnedConnection, turnedPole, turnedKernel, Submodule.smul_mem, hm] <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  · have hne := hz.ne'
    obtain ⟨r01, r12, r20⟩ := turned_relations h01 h12 h20 (z 3)
    obtain ⟨e1, e2⟩ := rotated_pole_equations r01 r12 r20 (z 3) (-angleDeriv (z 3))
      (-deriv angleDeriv (z 3)) hne
    obtain ⟨d0, d1⟩ := hasDerivAt_turned t hne
    have dA : jet (turnedConnection t) z = (Pi.single 3 (-angleDeriv (z 3) • turned t (z 3) 2),
        Pi.single 3 (Pi.single 3 (-deriv angleDeriv (z 3) • turned t (z 3) 2))) := by
      have h := jet_of_height (z := z)
        (F := fun ν y => ![(0 : 𝔸), 0, 0, -angleDeriv y • t 2] ν)
        (F' := ![(0 : 𝔸), 0, 0, -deriv angleDeriv (z 3) • t 2]) fun ν => by
          fin_cases ν
          · exact hasDerivAt_const _ _
          · exact hasDerivAt_const _ _
          · exact hasDerivAt_const _ _
          · exact
              (((contDiffAt_angleDeriv hne).differentiableAt (by simp)).hasDerivAt.neg).smul_const _
      refine h.trans (Prod.ext (funext fun ν => ?_)
        (congrArg (fun v : Fin 4 → 𝔸 => (Pi.single 3 v : Fin 4 → Fin 4 → 𝔸))
          (funext fun ν => ?_))) <;>
        fin_cases ν <;> simp [turned]
    have dΦ : jet (turnedPole t) z = (![(z 3)⁻¹ • turned t (z 3) 0, (z 3)⁻¹ • turned t (z 3) 1,
        (z 3)⁻¹ • turned t (z 3) 2, 0],
        Pi.single 3 ![-((z 3)⁻¹ * (z 3)⁻¹) • turned t (z 3) 0 -
            ((z 3)⁻¹ * -angleDeriv (z 3)) • turned t (z 3) 1,
          -((z 3)⁻¹ * (z 3)⁻¹) • turned t (z 3) 1 +
            ((z 3)⁻¹ * -angleDeriv (z 3)) • turned t (z 3) 0,
          -((z 3)⁻¹ * (z 3)⁻¹) • turned t (z 3) 2, 0]) := by
      have hi := hasDerivAt_inv hne
      refine (jet_of_height (z := z)
        (F := fun ν y => ![y⁻¹ • turned t y 0, y⁻¹ • turned t y 1, y⁻¹ • t 2, 0] ν)
        fun ν => ?_).trans rfl
      fin_cases ν
      · exact (hi.smul d0).congr_deriv (by simp [sq, turned]; module)
      · exact (hi.smul d1).congr_deriv (by simp [sq, turned]; module)
      · exact (hi.smul_const _).congr_deriv (by simp [sq, turned])
      · exact hasDerivAt_const _ _
    have dψ : jet (turnedKernel t) z = (![z 3 • turned t (z 3) 0, -(z 3 • turned t (z 3) 1), 0, 0],
        Pi.single 3 ![turned t (z 3) 0 - (z 3 * -angleDeriv (z 3)) • turned t (z 3) 1,
          -(turned t (z 3) 1 + (z 3 * -angleDeriv (z 3)) • turned t (z 3) 0), 0, 0]) := by
      refine (jet_of_height (z := z)
        (F := fun ν y => ![y • turned t y 0, -(y • turned t y 1), 0, 0] ν)
        fun ν => ?_).trans rfl
      fin_cases ν
      · exact ((hasDerivAt_id (z 3)).smul d0).congr_deriv (by simp; module)
      · exact ((hasDerivAt_id (z 3)).smul d1).neg.congr_deriv (by simp; module)
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
    constructor
    · rw [dA, dΦ]; exact e1
    · have hA : turnedConnection t z = Pi.single 3 (-angleDeriv (z 3) • turned t (z 3) 2) :=
        congrArg Prod.fst dA
      have hΦ : turnedPole t z = _ := congrArg Prod.fst dΦ
      rw [hA, hΦ, dψ]; exact e2
  · have hρ := abs_angle_le (z 3)
    have hc : |Real.cos (angle (z 3)) - 1| ≤ z 3 ^ 2 := by
      have := Real.abs_cos_sub_cos_le (angle (z 3)) 0
      simp only [Real.cos_zero, sub_zero] at this
      linarith
    have hs : |Real.sin (angle (z 3))| ≤ z 3 ^ 2 := Real.abs_sin_le_abs.trans hρ
    have n0 := norm_nonneg (t 0)
    have n1 := norm_nonneg (t 1)
    have n2 := norm_nonneg (t 2)
    have hsmall : ∀ (a b : ℝ) (K : ℝ) (u v : 𝔸), |a| ≤ K → |b| ≤ K →
        ‖a • u + b • v‖ ≤ K * (‖u‖ + ‖v‖) := fun a b K u v ha hb => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, mul_add, Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    have hT : ‖turned t (z 3) 0‖ ≤ ‖t 0‖ + ‖t 1‖ ∧ ‖turned t (z 3) 1‖ ≤ ‖t 0‖ + ‖t 1‖ := by
      have hco := Real.abs_cos_le_one (angle (z 3))
      have hsi := Real.abs_sin_le_one (angle (z 3))
      have h0 := hsmall _ _ 1 (t 0) (t 1) hco hsi
      have h1' := hsmall (-Real.sin (angle (z 3))) _ 1 (t 0) (t 1) (by rwa [abs_neg]) hco
      rw [one_mul] at h0 h1'
      exact ⟨h0, h1'⟩
    have hy1 : (z 3)⁻¹ * z 3 ^ 2 = z 3 := by field_simp
    have hD : ∀ a b : ℝ, |a| ≤ z 3 ^ 2 → |b| ≤ z 3 ^ 2 → ∀ u v : 𝔸,
        ‖(z 3)⁻¹ • (a • u + b • v)‖ ≤ ‖u‖ + ‖v‖ := fun a b ha hb u v => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz.le)]
      refine (mul_le_mul_of_nonneg_left (hsmall a b _ u v ha hb) (inv_nonneg.2 hz.le)).trans ?_
      rw [← mul_assoc, hy1]
      exact mul_le_of_le_one_left (by positivity) h1
    have hA2 : |angleDeriv (z 3)| ≤ 3 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_two, abs_of_pos hz]
      nlinarith [Real.abs_sin_le_one (z 3)⁻¹, Real.abs_cos_le_one (z 3)⁻¹,
        abs_nonneg (Real.sin (z 3)⁻¹)]
    obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> simp
    · refine ⟨by simpa [turnedConnection] using by positivity, ?_, ?_⟩
      · rw [show turnedPole t z 0 - ![(z 3)⁻¹ • t 0, (z 3)⁻¹ • t 1, (z 3)⁻¹ • t 2, 0] 0 = (z 3)⁻¹ •
          ((Real.cos (angle (z 3)) - 1) • t 0 + Real.sin (angle (z 3)) • t 1) by
            simp [turnedPole, turned]; module]
        exact (hD _ _ hc hs _ _).trans (by linarith)
      · simp only [turnedKernel, Matrix.cons_val_zero, norm_smul, Real.norm_of_nonneg hz.le]
        nlinarith [hT.1]
    · refine ⟨by simpa [turnedConnection] using by positivity, ?_, ?_⟩
      · rw [show turnedPole t z 1 - ![(z 3)⁻¹ • t 0, (z 3)⁻¹ • t 1, (z 3)⁻¹ • t 2, 0] 1 = (z 3)⁻¹ •
          ((-Real.sin (angle (z 3))) • t 0 + (Real.cos (angle (z 3)) - 1) • t 1) by
            simp [turnedPole, turned]; module]
        exact (hD _ _ (by rw [abs_neg]; exact hs) hc _ _).trans (by linarith)
      · simp only [turnedKernel, Matrix.cons_val_one, Matrix.cons_val_zero, norm_neg, norm_smul,
          Real.norm_of_nonneg hz.le]
        nlinarith [hT.2]
    · simp [turnedConnection, turnedPole, turnedKernel]
      constructor <;> positivity
    · refine ⟨?_, by simp [turnedPole]; positivity, by simp [turnedKernel]; positivity⟩
      simp only [turnedConnection, Matrix.cons_val, norm_smul, norm_neg, Real.norm_eq_abs]
      nlinarith

end KapustinWitten.StatementNotions

end
