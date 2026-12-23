/-
Fields of rotations near a closed orbit as fields of unit quaternions.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.PathLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Rotations

/-!
# Rotations near a closed orbit

A closed path of rotations need not come from a closed path of unit quaternions, but it does after
the last two rows have been turned a number of times.  The same holds for a field of rotations in a
tube about the orbit.

## Main definition

* `SeibergWitten.HeegaardPlug.axisTurn`: turns of the last two coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.exists_unit_of_axis`: the quaternions of the orbit extend to a tube.
* `SeibergWitten.HeegaardPlug.exists_unit_of_tube`: fields of rotations in a tube.
-/

open Complex Manifold Matrix Module Set Topology
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The turn of the last two coordinates by the angle `a`. -/
def axisTurn (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos a, Real.sin a; 0, -Real.sin a, Real.cos a]

theorem isRotation_axisTurn (a : ℝ) : IsRotation (axisTurn a) := by
  have h := Real.cos_sq_add_sin_sq a
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [axisTurn, Matrix.mul_apply, Fin.sum_univ_three] <;>
      linarith
  · simp [axisTurn, Matrix.det_fin_three]
    linarith

/-- The rows of a turned matrix. -/
theorem axisTurn_mul (a : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : (axisTurn a * A) 0 = A 0 ∧
    (axisTurn a * A) 1 = Real.cos a • A 1 + Real.sin a • A 2 ∧
      (axisTurn a * A) 2 = Real.cos a • A 2 - Real.sin a • A 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> rw [Matrix.mul_apply, Fin.sum_univ_three] <;> simp [axisTurn]
  ring

theorem contDiff_axisTurn (k j : Fin 3) : ContDiff ℝ ∞ fun a => axisTurn a k j := by
  fin_cases k <;> fin_cases j
  exacts [contDiff_const, contDiff_const, contDiff_const, contDiff_const, Real.contDiff_cos,
    Real.contDiff_sin, contDiff_const, Real.contDiff_sin.neg, Real.contDiff_cos]

/-- The quaternion of a rotation in the standard basis. -/
theorem rotationLift_eq (A : Matrix (Fin 3) (Fin 3) ℝ) : rotationLift A =
    (1 + A.trace) • 1 + (A 1 2 - A 2 1) • imQ (Pi.single 0 1) +
      (A 2 0 - A 0 2) • imQ (Pi.single 1 1) + (A 0 1 - A 1 0) • imQ (Pi.single 2 1) := by
  ext <;> simp [rotationLift, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

/-- Rows of products of rotations. -/
theorem imVec_mul_mul_star (g u : ℍ[ℝ]) (k : Fin 3) :
    imVec (g * u * imQ (Pi.single k 1) * star (g * u)) = ∑ l,
      imVec (u * imQ (Pi.single k 1) * star u) l •
        imVec (g * imQ (Pi.single l 1) * star g) := by
  have h1 : u * imQ (Pi.single k 1) * star u =
      imQ (imVec (u * imQ (Pi.single k 1) * star u)) := by
    fin_cases k <;> ext <;> simp [imVec, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    all_goals ring
  have h2 (v : Fin 3 → ℝ) : imVec (g * imQ v * star g) =
      ∑ l, v l • imVec (g * imQ (Pi.single l 1) * star g) := by
    ext i
    fin_cases i <;> simp [imVec, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  rw [← h2, ← h1, star_mul]
  simp only [mul_assoc]

variable {T ρ : ℝ} {A : ℝ × ℂ → Matrix (Fin 3) (Fin 3) ℝ}

/-- Rotations near an orbit come from unit quaternions if those of the orbit do. -/
theorem exists_unit_of_axis (hT : 0 < T) (hρ : 0 < ρ)
    (hAs : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) {p | ‖p.2‖ < ρ})
    (hA : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → IsRotation (A p))
    (hp : ∀ t z, ‖z‖ < ρ → A (t + T, z) = A (t, z)) {g : ℝ → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g)
    (hg1 : ∀ t, ‖g t‖ = 1) (hgp : ∀ t, g (t + T) = g t)
    (hgA : ∀ t k, imVec (g t * imQ (Pi.single k 1) * star (g t)) = A (t, 0) k) :
    ∃ (r : ℝ) (q : ℝ × ℂ → ℍ[ℝ]), 0 < r ∧ r ≤ ρ ∧
      ContDiffOn ℝ ∞ q {p | ‖p.2‖ < r} ∧ (∀ t z, q (t + T, z) = q (t, z)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < r → ‖q p‖ = 1) ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < r → ∀ k,
        imVec (q p * imQ (Pi.single k 1) * star (q p)) = A p k := by
  have h00 : ‖(0 : ℂ)‖ < ρ := by simpa using hρ
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ × ℂ → Matrix (Fin 3) (Fin 3) ℝ, ∀ p, A₀ p = (A (p.1, 0))ᵀ :=
    ⟨_, fun _ => rfl⟩
  have hA₀s (k j : Fin 3) : ContDiff ℝ ∞ fun p => A₀ p k j := by
    simp only [hA₀, transpose_apply]
    exact (hAs j k).comp_contDiff (contDiff_fst.prodMk contDiff_const) fun p => h00
  obtain ⟨D, hDA⟩ : ∃ D : ℝ × ℂ → Matrix (Fin 3) (Fin 3) ℝ, ∀ p, D p = A p * A₀ p :=
    ⟨_, fun _ => rfl⟩
  have hD (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : IsRotation (D p) := by
    rw [hDA, hA₀]
    exact (hA p hp).mul (hA (p.1, 0) h00).transpose
  have hDs (k j : Fin 3) : ContDiffOn ℝ ∞ (fun p => D p k j) {p | ‖p.2‖ < ρ} := by
    simp only [hDA]
    exact contMDiffOn_iff_contDiffOn.1 (contMDiffOn_mul_apply (fun k j => (hAs k j).contMDiffOn)
      (fun k j => (hA₀s k j).contMDiff.contMDiffOn) k j)
  have hDp (t : ℝ) (z : ℂ) (hz : ‖z‖ < ρ) : D (t + T, z) = D (t, z) := by
    simp only [hDA, hA₀, hp t z hz, hp t 0 h00]
  have hDt : ContDiffOn ℝ ∞ (fun p => 1 + (D p).trace) {p | ‖p.2‖ < ρ} := by
    simp only [Matrix.trace, Matrix.diag]
    exact contDiffOn_const.add (ContDiffOn.sum fun k _ => hDs k k)
  have hopen : IsOpen {p : ℝ × ℂ | ‖p.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hr : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t, ‖z‖ < ρ ∧ 0 < 1 + (D (t, z)).trace := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 T, ‖z‖ < ρ ∧ 0 < 1 + (D (t, z)).trace := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have h2 : ∀ᶠ p in 𝓝 (t, (0 : ℂ)), ‖p.2‖ < ρ ∧ 0 < 1 + (D p).trace := by
        refine (hopen.eventually_mem h00).and ((hDt.continuousOn.continuousAt
          (hopen.mem_nhds h00)).eventually_const_lt ?_)
        have h3 : D (t, 0) = 1 := by rw [hDA, hA₀, (hA (t, 0) h00).1]
        simp [h3]
        norm_num
      exact (continuous_swap.tendsto ((0 : ℂ), t)).eventually h2
    filter_upwards [h1] with z hz t
    have hz' := (hz 0 ⟨le_rfl, hT.le⟩).1
    have h3 : Function.Periodic (fun t => D (t, z)) T := fun t => hDp t z hz'
    obtain ⟨s, hs, h4⟩ := h3.exists_mem_Ico₀ hT t
    exact ⟨hz', h4 ▸ (hz s (Ico_subset_Icc_self hs)).2⟩
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.1 hr
  replace hr (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ) : 0 < 1 + (D p).trace :=
    (hr (by simpa using hp.trans_le (min_le_left _ _)) p.1).2
  have hL (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ) :=
    (hD p (hp.trans_le (min_le_right _ _))).exists_smul_rotationLift (hr p hp)
  have hsub : {p : ℝ × ℂ | ‖p.2‖ < min r ρ} ⊆ {p | ‖p.2‖ < ρ} :=
    fun p hp => (mem_ofPred.1 hp).trans_le (min_le_right _ _)
  have hLs : ContDiffOn ℝ ∞ (fun p => rotationLift (D p)) {p | ‖p.2‖ < min r ρ} := by
    have h1 (k j : Fin 3) := (hDs k j).mono hsub
    simp only [rotationLift_eq]
    exact ((((hDt.mono hsub).smul contDiffOn_const).add
      (((h1 _ _).sub (h1 _ _)).smul contDiffOn_const)).add
        (((h1 _ _).sub (h1 _ _)).smul contDiffOn_const)).add
          (((h1 _ _).sub (h1 _ _)).smul contDiffOn_const)
  classical
  let u (p : ℝ × ℂ) : ℍ[ℝ] := ‖rotationLift (D p)‖⁻¹ • rotationLift (D p)
  let q (p : ℝ × ℂ) : ℍ[ℝ] := if ‖p.2‖ < min r ρ then g p.1 * u p else 1
  have hq (p : ℝ × ℂ) (hp : ‖p.2‖ < min r ρ) : q p = g p.1 * u p := if_pos hp
  refine ⟨min r ρ, q, lt_min hr0 hρ, min_le_right _ _, ?_, fun t z => ?_, fun p hp => ?_,
    fun p hp k => ?_⟩
  · exact ((hg.comp contDiff_fst).contDiffOn.mul (((hLs.norm ℝ fun p hp => (hL p hp).1).inv
      fun p hp => norm_ne_zero_iff.2 (hL p hp).1).smul hLs)).congr hq
  · by_cases hz : ‖z‖ < min r ρ
    · rw [hq (t + T, z) hz, hq (t, z) hz]
      simp only [u, hgp, hDp t z (hz.trans_le (min_le_right _ _))]
    · exact (if_neg hz).trans (if_neg hz).symm
  · rw [hq p hp, norm_mul, hg1, one_mul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hL p hp).1)]
  · rw [hq p hp, imVec_mul_mul_star]
    simp only [u, (hL p hp).2, hgA]
    have h1 : D p * A (p.1, 0) = A p := by
      rw [hDA, hA₀, Matrix.mul_assoc, mul_eq_one_comm.1 (hA (p.1, 0) h00).1, Matrix.mul_one]
    conv_rhs => rw [← h1]
    ext j
    simp [Matrix.mul_apply]

/-- **Rotations near an orbit** come from unit quaternions, after they have been turned a number of
times along the orbit. -/
theorem exists_unit_of_tube (hT : 0 < T) (hρ : 0 < ρ)
    (hAs : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) {p | ‖p.2‖ < ρ})
    (hA : ∀ p : ℝ × ℂ, ‖p.2‖ < ρ → IsRotation (A p))
    (hp : ∀ t z, ‖z‖ < ρ → A (t + T, z) = A (t, z)) :
    ∃ (n : ℤ) (r : ℝ) (q : ℝ × ℂ → ℍ[ℝ]), 0 < r ∧ r ≤ ρ ∧
      ContDiffOn ℝ ∞ q {p | ‖p.2‖ < r} ∧ (∀ t z, q (t + T, z) = q (t, z)) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < r → ‖q p‖ = 1) ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < r → ∀ k,
        imVec (q p * imQ (Pi.single k 1) * star (q p)) =
          (axisTurn (2 * π * n * p.1 / T) * A p) k := by
  have h00 : ‖(0 : ℂ)‖ < ρ := by simpa using hρ
  have hAo (t : ℝ) (k l : Fin 3) : A (t, 0) k ⬝ᵥ A (t, 0) l = if k = l then 1 else 0 := by
    rw [← Matrix.one_apply, ← (hA (t, 0) h00).1]
    rfl
  obtain ⟨g, n, hg, hg1, hgp, hgn⟩ := exists_unit_of_periodic hT.ne'
    (f := fun k t => A (t, 0) k) (fun k => contDiff_pi.2 fun j => (hAs k j).comp_contDiff
      (contDiff_id.prodMk contDiff_const) fun t => h00) (fun t => by simp [hAo])
    (fun t => by simp [hAo]) (fun t => by simp [hAo])
    (fun t => row_eq_cross_of_rotation (hA (t, 0) h00).1 (hA (t, 0) h00).2 2)
    fun k t => congrFun (hp t 0 h00) k
  have has (k j : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × ℂ => axisTurn (2 * π * n * p.1 / T) k j :=
    (contDiff_axisTurn k j).comp ((contDiff_const.mul contDiff_fst).div_const _)
  refine ⟨n, exists_unit_of_axis hT hρ (fun k j => contMDiffOn_iff_contDiffOn.1
    (contMDiffOn_mul_apply (fun k j => (has k j).contMDiff.contMDiffOn)
      (fun k j => (hAs k j).contMDiffOn) k j)) (fun p hp => (isRotation_axisTurn _).mul (hA p hp))
    (fun t z hz => ?_) hg hg1 hgp fun t k => ?_⟩
  · have h1 : 2 * π * n * (t + T) / T = 2 * π * n * t / T + n * (2 * π) := by field_simp
    simp only [hp t z hz, h1, axisTurn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · obtain ⟨h1, h2, h3⟩ := hgn t
    obtain ⟨h4, h5, h6⟩ := axisTurn_mul (2 * π * n * t / T) (A (t, 0))
    fin_cases k
    exacts [h1.trans h4.symm, h2.trans h5.symm, h3.trans h6.symm]

end SeibergWitten.HeegaardPlug
