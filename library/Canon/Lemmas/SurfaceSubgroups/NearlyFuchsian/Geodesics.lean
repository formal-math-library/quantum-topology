/-
The geodesics spanned by the circle of end points stay near the orbit.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.VisualSphere.OnePoint
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.QuasiFuchsian

/-!
# Geodesics with both ends on the boundary curve

A point on a geodesic with both ends on the circle of end points is at bounded distance from the
image of a frame of the ray through the two ends, hence, if every frame is at bounded distance
from `K`, the group moves it into one compact set.
-/

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace Set OnePoint
open scoped MatrixGroups Matrix.Norms.Frobenius

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

open Hyperbolic.GoodPants (axisShift)

/-- A sequence indexed by the integers that falls at a definite rate comes within a bounded
factor of every positive number. -/
theorem exists_index_near {f : ℤ → ℝ} (hpos : ∀ i, 0 < f i)
    (hlow : ∀ i, f i / 5 ≤ f (i + 1)) (hup : ∀ i, f (i + 1) ≤ f i / 3) {c : ℝ} (hc : 0 < c) :
    ∃ i, c ≤ f i ∧ f i ≤ 5 * c := by
  have hpow : ∀ (n : ℕ) (i : ℤ), f (i + n) * 3 ^ n ≤ f i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      have h2 := hup (i + n)
      rw [Nat.cast_succ, ← add_assoc, pow_succ]
      nlinarith [ih i, pow_pos (by norm_num : (0 : ℝ) < 3) n]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (f 0 / c) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (c / f 0) (by norm_num : (1 : ℝ) < 3)
  rw [div_lt_iff₀ hc] at hN
  rw [div_lt_iff₀ (hpos 0)] at hM
  have hlo : ∃ i : ℤ, c ≤ f i := by
    refine ⟨-(M : ℤ), ?_⟩
    have h2 := hpow M (-(M : ℤ))
    rw [neg_add_cancel] at h2
    nlinarith
  have hbdd : ∃ b : ℤ, ∀ i, c ≤ f i → i ≤ b := by
    refine ⟨N, fun i hi => not_lt.1 fun hlt => ?_⟩
    obtain ⟨n, hn⟩ := Int.le.dest hlt.le
    have h2 := hpow (N + n) 0
    rw [zero_add, Nat.cast_add, hn] at h2
    have h3 : (3 : ℝ) ^ N ≤ 3 ^ (N + n) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [mul_le_mul hi h3 (by positivity) (hpos i).le]
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd hbdd hlo
  refine ⟨i, hi, ?_⟩
  by_contra h
  have := hlow i
  have := hmax (i + 1) (by linarith)
  omega

variable {η : ℝ} {Φ : SL(2, ℝ) → SL(2, ℂ)} (hΦ : IsNearlyFrameMap Φ η) (hη : η ≤ 1 / 1000)

include hΦ hη

theorem endPoint_mul_stretch_mul_turn (n : SL(2, ℝ)) :
    endPoint Φ (n * stretch * rotation (Real.pi / 2)) =
      endPoint Φ (n * rotation (Real.pi / 2)) := by
  refine endPoint_congr hΦ hη ?_
  rw [show (n * rotation (Real.pi / 2))⁻¹ * (n * stretch * rotation (Real.pi / 2)) =
    (rotation (Real.pi / 2))⁻¹ * stretch * rotation (Real.pi / 2) by group]
  obtain ⟨r00, r01, r10, r11⟩ := rotation_apply (Real.pi / 2)
  obtain ⟨s00, s01, s10, s11⟩ : stretch 0 0 = 4 ∧ stretch 0 1 = 0 ∧ stretch 1 0 = 0 ∧
      stretch 1 1 = 1 / 4 := by simp [stretch]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, r00, r01, r10, r11,
    s00, s01, s10, s11, Real.cos_pi_div_two]
  simp

/-- The two ends are the same from every frame of the line. -/
theorem endPoint_zpow (k : SL(2, ℝ)) (i : ℤ) :
    endPoint Φ (k * stretch ^ i) = endPoint Φ k ∧
      endPoint Φ (k * stretch ^ i * rotation (Real.pi / 2)) =
        endPoint Φ (k * rotation (Real.pi / 2)) := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, ← mul_assoc, endPoint_mul_stretch hΦ hη,
      endPoint_mul_stretch_mul_turn hΦ hη]
    exact ih
  | pred n ih =>
    have e : k * stretch ^ (-(n : ℤ)) = k * stretch ^ (-(n : ℤ) - 1) * stretch := by
      rw [mul_assoc, ← zpow_add_one, sub_add_cancel]
    rw [e, endPoint_mul_stretch hΦ hη, endPoint_mul_stretch_mul_turn hΦ hη] at ih
    exact ih

/-- A matrix sending `∞` and `0` to the two ends of a frame is nearly diagonal in that frame. -/
theorem nearly_diagonal (n : SL(2, ℝ)) {G : SL(2, ℂ)} (hinf : moebiusAtInfinity G ∞ = endPoint Φ n)
    (hzero : moebiusAtInfinity G ((0 : ℂ) : OnePoint ℂ) =
      endPoint Φ (n * rotation (Real.pi / 2))) :
    ‖((Φ n)⁻¹ * G) 1 0‖ ≤ η * ‖((Φ n)⁻¹ * G) 0 0‖ ∧
      ‖((Φ n)⁻¹ * G) 0 1‖ ≤ 10 * η * ‖((Φ n)⁻¹ * G) 1 1‖ := by
  set J := rotation (Real.pi / 2)
  have H := hΦ n (n * J) (by
    rw [inv_mul_cancel_left]; exact (size_rotation_le _).trans (by norm_num))
  rw [inv_mul_cancel_left] at H
  set g := (Φ n)⁻¹ * G with hg
  constructor
  · have e : tip g = tip (lower (endCoord Φ n)) := by
      rw [hg, ← moebiusAtInfinity_tip, show tip G = endPoint Φ n from hinf, endPoint,
        moebiusAtInfinity_tip, inv_mul_cancel_left]
    obtain ⟨l00, l01, l10, l11⟩ := lower_apply (endCoord Φ n)
    rw [tip_eq_ite, tip_eq_ite, l00, l10] at e
    have hw := norm_endCoord_le hΦ hη n
    by_cases hc : g 1 0 = 0
    · rw [hc, norm_zero]; exact mul_nonneg H.nonneg (norm_nonneg _)
    · by_cases hu : endCoord Φ n = 0
      · simp [hc, hu] at e
      · rw [if_neg hc, if_neg hu, OnePoint.coe_eq_coe, div_eq_div_iff hc hu, one_mul] at e
        rw [← e, norm_mul, mul_comm η]
        exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  · have e : moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) =
        tip ((Φ n)⁻¹ * Φ (n * J) * lower (endCoord Φ (n * J))) := by
      rw [hg, ← moebiusAtInfinity_mul, hzero, endPoint, moebiusAtInfinity_tip, mul_assoc]
    have hw := norm_endCoord_le hΦ hη (n * J)
    generalize (Φ n)⁻¹ * Φ (n * J) = h at *
    generalize endCoord Φ (n * J) = w at *
    obtain ⟨s, hs, dU, dV⟩ := exists_col_near H hη hw
    rw [show Real.cos (Real.pi / 2) = 0 from Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero,
      sub_zero] at dU
    rw [show Real.sin (Real.pi / 2) = 1 from Real.sin_pi_div_two, Complex.ofReal_one,
      mul_one] at dV
    set U := (h * lower w) 0 0
    set V := (h * lower w) 1 0
    have hV : 1 / 2 ≤ ‖V‖ := by
      have := norm_sub_norm_le s V
      rw [norm_sub_rev, hs] at this
      linarith
    rw [tip_eq_ite, if_neg (norm_pos_iff.1 (by linarith) : V ≠ 0)] at e
    simp only [moebiusAtInfinity, OnePoint.smul_some_eq_ite, mul_zero, zero_add] at e
    change (if g 1 1 = 0 then (∞ : OnePoint ℂ) else ((g 0 1 / g 1 1 : ℂ) : OnePoint ℂ)) =
      ((U / V : ℂ) : OnePoint ℂ) at e
    by_cases hd : g 1 1 = 0
    · rw [if_pos hd] at e
      exact absurd e (OnePoint.infty_ne_coe _)
    · rw [if_neg hd, OnePoint.coe_eq_coe] at e
      have e' : g 0 1 / g 1 1 = U / V := e
      have := congrArg norm e'
      rw [norm_div, norm_div, div_eq_iff (norm_ne_zero_iff.2 hd)] at this
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [H.nonneg]

/-- The points of a geodesic with both ends on the curve are near frames of the map. -/
theorem exists_frame_near (k : SL(2, ℝ)) {G : SL(2, ℂ)}
    (hinf : moebiusAtInfinity G ∞ = endPoint Φ k)
    (hzero : moebiusAtInfinity G ((0 : ℂ) : OnePoint ℂ) =
      endPoint Φ (k * rotation (Real.pi / 2))) (s : ℝ) :
    ∃ n : SL(2, ℝ), size ((Φ n)⁻¹ * (G * axisShift s)) ≤ 7 := by
  set m : ℤ → SL(2, ℝ) := fun i => k * stretch ^ i
  have hends : ∀ i, ‖((Φ (m i))⁻¹ * G) 1 0‖ ≤ η * ‖((Φ (m i))⁻¹ * G) 0 0‖ ∧
      ‖((Φ (m i))⁻¹ * G) 0 1‖ ≤ 10 * η * ‖((Φ (m i))⁻¹ * G) 1 1‖ := fun i => by
    obtain ⟨e1, e2⟩ := endPoint_zpow hΦ hη k i
    exact nearly_diagonal hΦ hη (m i) (hinf.trans e1.symm) (hzero.trans e2.symm)
  have hη0 : 0 ≤ η := (signNear_step hΦ k 0).nonneg
  have hdet : ∀ i, 9 / 10 ≤ ‖((Φ (m i))⁻¹ * G) 0 0‖ * ‖((Φ (m i))⁻¹ * G) 1 1‖ ∧
      ‖((Φ (m i))⁻¹ * G) 0 0‖ * ‖((Φ (m i))⁻¹ * G) 1 1‖ ≤ 11 / 10 := fun i => by
    obtain ⟨h1, h2⟩ := hends i
    generalize (Φ (m i))⁻¹ * G = g at *
    have hd := det_eq_one g
    have a1 := norm_sub_norm_le (g 0 0 * g 1 1) (g 0 1 * g 1 0)
    have a2 := norm_le_norm_add_norm_sub' (g 0 0 * g 1 1 - g 0 1 * g 1 0) (g 0 0 * g 1 1)
    have a3 := norm_sub_le (g 0 0 * g 1 1) (g 0 1 * g 1 0)
    rw [hd, norm_one, norm_mul, norm_mul] at a1 a3
    have a4 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    have hPQ : 0 ≤ ‖g 0 0‖ * ‖g 1 1‖ := by positivity
    constructor <;> nlinarith [mul_nonneg hη0 hPQ]
  set f : ℤ → ℝ := fun i => ‖((Φ (m i))⁻¹ * G) 0 0‖
  have hpos : ∀ i, 0 < f i := fun i => by
    by_contra h
    have : f i = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    have h9 := (hdet i).1
    simp only [f] at this
    rw [this, zero_mul] at h9
    linarith
  have hstep : ∀ i, f i / 5 ≤ f (i + 1) ∧ f (i + 1) ≤ f i / 3 := fun i => by
    have e : m (i + 1) = m i * stretch := by simp [m, zpow_add_one, mul_assoc]
    have hS := signNear_step hΦ (m i) 0
    have hst : step Φ (m i) 0 = (Φ (m i))⁻¹ * Φ (m (i + 1)) := by simp [step, e]
    have b11 := hS.norm_apply_bounds 1 1
    have b01 := (hS.norm_apply_bounds 0 1).2
    simp [stretch] at b11 b01
    set g := (Φ (m i))⁻¹ * G with hg
    have e2 : (Φ (m (i + 1)))⁻¹ * G = (step Φ (m i) 0)⁻¹ * g := by rw [hst, hg]; group
    have h10 := (hends i).1
    rw [← hg] at h10
    simp only [f]
    rw [e2, ← hg]
    generalize step Φ (m i) 0 = t at *
    have e3 : (t⁻¹ * g) 0 0 = t 1 1 * g 0 0 - t 0 1 * g 1 0 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp
      ring
    rw [e3]
    have a1 := norm_sub_norm_le (t 1 1 * g 0 0) (t 0 1 * g 1 0)
    have a2 := norm_sub_le (t 1 1 * g 0 0) (t 0 1 * g 1 0)
    rw [norm_mul, norm_mul] at a1 a2
    constructor <;>
      nlinarith [norm_nonneg (g 0 0), mul_le_mul b01 h10 (norm_nonneg _) hη0,
        mul_nonneg hη0 (norm_nonneg (g 0 0))]
  obtain ⟨i, hi1, hi2⟩ := exists_index_near hpos (fun i => (hstep i).1) (fun i => (hstep i).2)
    (Real.exp_pos (-(s / 2)))
  refine ⟨m i, ?_⟩
  obtain ⟨h10, h01⟩ := hends i
  obtain ⟨hd1, hd2⟩ := hdet i
  simp only [f] at hi1 hi2
  rw [← mul_assoc]
  generalize (Φ (m i))⁻¹ * G = g at *
  have ha : ∀ r, (g * axisShift s) r 0 = g r 0 * Complex.exp ((s : ℂ) / 2) ∧
      (g * axisShift s) r 1 = g r 1 * Complex.exp (-((s : ℂ) / 2)) := fun r => by
    constructor <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Hyperbolic.GoodPants.coe_axisShift,
        Matrix.mul_apply, Fin.sum_univ_two]
  refine (sq_le_sq₀ (size_nonneg _) (by norm_num)).1 ?_
  rw [size_sq, (ha 0).1, (ha 0).2, (ha 1).1, (ha 1).2]
  simp only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re]
  set E := Real.exp (-(s / 2)) with hE
  have hEi : Real.exp (s / 2) * E = 1 := by rw [hE, ← Real.exp_add]; simp
  have hEp : 0 < Real.exp (s / 2) := Real.exp_pos _
  have x1 : ‖g 0 0‖ * Real.exp (s / 2) ≤ 5 := by
    nlinarith [mul_le_mul_of_nonneg_right hi2 hEp.le]
  have x2 : ‖g 1 1‖ * E ≤ 11 / 10 := by
    nlinarith [mul_le_mul_of_nonneg_left hi1 (norm_nonneg (g 1 1))]
  have x3 : ‖g 1 0‖ * Real.exp (s / 2) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h10 hEp.le]
  have x4 : ‖g 0 1‖ * E ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h01 (Real.exp_pos (-(s / 2))).le]
  have q1 := pow_le_pow_left₀ (by positivity) x1 2
  have q2 := pow_le_pow_left₀ (by positivity) x2 2
  have q3 := pow_le_pow_left₀ (by positivity) x3 2
  have q4 := pow_le_pow_left₀ (by positivity) x4 2
  linarith

/-- The group moves every point of a geodesic spanned by the curve into one compact set. -/
theorem exists_compact_moves_into {K : Set SL(2, ℝ)} {ρ : SL(2, ℝ) → SL(2, ℂ)}
    (hρ : ∀ k ∈ K, ∀ n, SignNear ((Φ (k * n))⁻¹ * ρ k * Φ n) 1 η)
    (hfin : ∀ B, {k ∈ K | size k ≤ B}.Finite)
    (hcc : ∃ B, ∀ m : SL(2, ℝ), ∃ k ∈ K, size (k⁻¹ * m) ≤ B)
    (H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hH : (H : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)) = (fun k => moebius (ρ k)) '' K) :
    ∃ B : Set UpperHalfSpace, IsCompact B ∧ ∀ y,
      (∃ a ∈ limitSet H, ∃ b ∈ limitSet H, visualDist y (toIdealSphere a) (toIdealSphere b) = 1) →
      ∃ γ ∈ H, γ y ∈ B := by
  obtain ⟨B, hB⟩ := hcc
  obtain ⟨C, hC⟩ := exists_size_rel_le hΦ hη B
  refine ⟨Metric.closedBall basePoint ((2 * size (Φ 1) * C * 7) ^ 2), isCompact_closedBall _ _, ?_⟩
  rintro y ⟨a, ha, b, hb, hab⟩
  rw [limitSet_eq hΦ hη hρ hfin ⟨B, hB⟩ H hH] at ha hb
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  have hne : endPoint Φ m ≠ endPoint Φ n := fun h => by
    rw [h, visualDist, dist_self, zero_div] at hab
    exact zero_ne_one hab
  obtain ⟨k, hk1, hk2⟩ := exists_frame_of_ends hΦ hη
    (fun h => hne ((endPoint_eq_iff hΦ hη).2 h).symm)
  obtain ⟨G, hGinf, hG0⟩ : ∃ G : SL(2, ℂ), moebiusAtInfinity G ∞ = endPoint Φ m ∧
      moebiusAtInfinity G ((0 : ℂ) : OnePoint ℂ) = endPoint Φ n := by
    obtain ⟨g, hgi, hgni⟩ := exists_frame_seeing hne
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (2 * Complex.I) (by norm_num : 0 < 2)
    have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
    obtain ⟨T, T00, T01, T10, T11⟩ : ∃ T : SL(2, ℂ), T 0 0 = Complex.I / μ ∧
        T 0 1 = -Complex.I / μ ∧ T 1 0 = 1 / μ ∧ T 1 1 = 1 / μ := by
      refine ⟨⟨!![Complex.I / μ, -Complex.I / μ; 1 / μ, 1 / μ], ?_⟩, by simp⟩
      rw [Matrix.det_fin_two]
      simp
      field_simp
      linear_combination -hμ
    refine ⟨g * T, ?_, ?_⟩
    · rw [← hgi, ← moebiusAtInfinity_mul]
      congr 1
      rw [show moebiusAtInfinity T ∞ = tip T from rfl, tip_eq_ite, T00, T10,
        if_neg (one_div_ne_zero hμ0)]
      congr 1
      field_simp
    · rw [← hgni, ← moebiusAtInfinity_mul]
      congr 1
      simp [moebiusAtInfinity, OnePoint.smul_some_eq_ite, T01, T11, hμ0]
  set p := moebius G⁻¹ y
  have hp : p.z = 0 := by
    refine (visualDist_toIdealSphere_zero_infty p).1 ?_
    rw [visualDist_comm, ← visualDist_idealMap (moebius G), ← toIdealSphere_moebiusAtInfinity,
      ← toIdealSphere_moebiusAtInfinity, hGinf, hG0,
      show moebius G p = y by simp [p, ← IsometryEquiv.mul_apply]]
    exact hab
  obtain ⟨i, hi⟩ := exists_frame_near hΦ hη k (hGinf.trans hk1.symm) (hG0.trans hk2.symm)
    (Real.log p.t)
  obtain ⟨q, hq, hqB⟩ := hB i
  have hγ : moebius (ρ q) ∈ H := by rw [← SetLike.mem_coe, hH]; exact ⟨q, hq, rfl⟩
  refine ⟨(moebius (ρ q))⁻¹, inv_mem hγ, ?_⟩
  have hy : y = (G * axisShift (Real.log p.t : ℝ)) • basePoint := by
    rw [mul_smul]
    have : axisShift (Real.log p.t : ℝ) • basePoint = p := by
      refine UpperHalfSpace.ext ?_ ?_
      · rw [smul_z, hp]
        simp [Hyperbolic.GoodPants.coe_axisShift, basePoint_z]
      · rw [smul_t]
        simp [denom, Hyperbolic.GoodPants.coe_axisShift, basePoint_z, basePoint_t,
          Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
        ring_nf
        rw [← Real.exp_neg, neg_neg, Real.exp_log p.t_pos]
    rw [this]
    simp [p, ← moebius_apply, ← IsometryEquiv.mul_apply]
  rw [← map_inv, moebius_apply, hy, smul_smul, Metric.mem_closedBall, dist_comm]
  set g := (ρ q)⁻¹ * (G * axisShift (Real.log p.t : ℝ)) with hg
  have hgle : size g ≤ 2 * size (Φ 1) * C * 7 := by
    have e : g = ((Φ q)⁻¹ * ρ q)⁻¹ * ((Φ q)⁻¹ * Φ i) *
        ((Φ i)⁻¹ * (G * axisShift (Real.log p.t : ℝ))) := by rw [hg]; group
    rw [e]
    refine (size_mul_le _ _).trans (mul_le_mul ((size_mul_le _ _).trans (mul_le_mul ?_
      (hC q i hqB) (size_nonneg _) (by have := size_nonneg (Φ 1); positivity))) hi
      (size_nonneg _) ?_)
    · rw [size_inv]; exact size_rho_rel_le hη hρ hq
    · exact mul_nonneg (by have := size_nonneg (Φ 1); positivity)
        ((size_nonneg _).trans (hC q i hqB))
  have h1 := normSq_entries_eq g
  have h2 := pow_le_pow_left₀ (size_nonneg g) hgle 2
  simp only [Complex.normSq_eq_norm_sq, ← size_sq] at h1
  have h3 := Real.add_one_le_exp (dist basePoint (g • basePoint))
  have h4 : Real.exp (dist basePoint (g • basePoint)) ≤
      2 * Real.cosh (dist basePoint (g • basePoint)) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-dist basePoint (g • basePoint))]
  linarith

end SurfaceSubgroups.NearlyFuchsian

end
