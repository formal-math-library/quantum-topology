/-
The scalars of the connection along a lift, and the factor of the sewn series.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FieldLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SewnCoefficients
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PuncturedDiscs
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz

/-!
# The scalars along a lift and the factor

The scalar of the connection of the sums of a lift against the sums of a series of connections is
holomorphic in the parameter on a disc, and that of one connection against the orders of a lift
grows at most geometrically.  Radii and bounds depend only on those of the coefficients.  A
holomorphic function `d` with `d 0 = 0` is the logarithmic derivative `z h' / h` of a germ `h`
with `h 0 = 1`, near one up to a multiple of `|z|` which depends only on the bound of `d`.

## Main results

* `FarTopology.ConformalBlocks.exists_connectionScalar_liftSum_bound`.
* `FarTopology.ConformalBlocks.exists_connectionScalar_order_bound`.
* `FarTopology.ConformalBlocks.connectionScalar_eq_glueing`.
* `FarTopology.ConformalBlocks.exists_factor`.
-/

noncomputable section

open Metric Set BordismB
open scoped Manifold Topology

namespace FarTopology.ConformalBlocks

/-- The residue of a product of a series without poles and a series with poles of order at
most `n`. -/
theorem coeff_neg_one_mul_eq_sum {σ ℓ : LaurentSeries ℂ} {n : ℕ}
    (hσ : ∀ j < (0 : ℤ), σ.coeff j = 0) (hℓ : ∀ j < -(n : ℤ), ℓ.coeff j = 0) :
    (σ * ℓ).coeff (-1) = ∑ j ∈ Finset.Icc (-(n : ℤ)) (-1), ℓ.coeff j * σ.coeff (-1 - j) := by
  rw [mul_comm, coeff_mul_eq_sum hℓ hσ, sub_zero]

variable {N K m : ℕ} {S : MarkedSurface}

/-- The sum at zero of a series is its first term. -/
theorem coeff_liftSum_zero (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ) {n : ℕ}
    {i : PointIndex S m} (hℓ : ∀ j < -(n : ℤ), (ℓ 0 i).coeff j = 0) (j : ℤ) :
    (liftSum ℓ n 0 i).coeff j = (ℓ 0 i).coeff j := by
  rw [coeff_liftSum]
  split_ifs with hj
  · exact (hℓ j hj).symm
  · rw [tsum_eq_single 0 fun k hk => by rw [zero_pow hk, zero_mul], pow_zero, one_mul]

/-- The coefficients of the sums are holomorphic and bounded on a small disc. -/
theorem differentiableOn_coeff_liftSum (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ) (n : ℕ)
    {M R r : ℝ} (hR : 1 ≤ R) (hr : r * R ≤ 1 / 2) (i : PointIndex S m)
    (hℓ : ∀ k (j : ℤ), ‖(ℓ k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)) (j : ℤ) :
    DifferentiableOn ℂ (fun t => (liftSum ℓ n t i).coeff j) (ball 0 r) ∧
      ∀ t ∈ ball (0 : ℂ) r, ‖(liftSum ℓ n t i).coeff j‖ ≤ 2 * M * R ^ j.natAbs := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hℓ 0 0)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  simp only [coeff_liftSum]
  by_cases hj : j < -(n : ℤ)
  · simp [if_pos hj]
    exact fun t _ => by positivity
  simp only [if_neg hj]
  refine ⟨?_, fun t ht => ?_⟩
  · refine ((analyticOnNhd_tsum_pow (a := fun k => (ℓ k i).coeff j) (A := M * R ^ j.natAbs)
      hR0 (fun k => ?_) (hr.trans_lt (by norm_num))).1.differentiableOn).congr fun t _ =>
        tsum_congr fun k => mul_comm _ _
    refine (hℓ k j).trans_eq ?_
    rw [pow_add]
    ring
  · have htR : ‖t‖ * R ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le hR0).trans hr
    refine tsum_of_norm_bounded (g := fun k => M * R ^ j.natAbs * (1 / 2) ^ k)
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left
        (M * R ^ j.natAbs)) (fun k => ?_) |>.trans_eq (by norm_num; ring)
    rw [norm_mul, norm_pow]
    calc ‖t‖ ^ k * ‖(ℓ k i).coeff j‖ ≤ ‖t‖ ^ k * (M * R ^ (k + j.natAbs)) :=
          mul_le_mul_of_nonneg_left (hℓ k j) (by positivity)
      _ = M * R ^ j.natAbs * (‖t‖ * R) ^ k := by rw [pow_add, mul_pow]; ring
      _ ≤ M * R ^ j.natAbs * (1 / 2) ^ k := by gcongr

/-- **The scalar of the sums of a lift**: on one disc, whose radius and whose bound depend only on
the coefficients, it is holomorphic, bounded, and at zero the scalar of the first terms. -/
theorem exists_connectionScalar_liftSum_bound (N K : ℕ) (S : MarkedSurface) (m n : ℕ) {M R : ℝ}
    (hR : 1 ≤ R) :
    ∃ r B : ℝ, 0 < r ∧ 0 ≤ B ∧ ∀ ℓ σ : ℕ → PointIndex S m → LaurentSeries ℂ,
      (∀ k i, ∀ j < -(n : ℤ), (ℓ k i).coeff j = 0) →
      (∀ k i, ∀ j < (0 : ℤ), (σ k i).coeff j = 0) →
      (∀ k i (j : ℤ), ‖(ℓ k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)) →
      (∀ k i (j : ℤ), ‖(σ k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)) →
      DifferentiableOn ℂ
          (fun t => connectionScalar N K (liftSum ℓ n t) (liftSum σ 0 t)) (ball 0 r) ∧
        (∀ t ∈ ball (0 : ℂ) r,
          ‖connectionScalar N K (liftSum ℓ n t) (liftSum σ 0 t)‖ ≤ B) ∧
        connectionScalar N K (liftSum ℓ n 0) (liftSum σ 0 0) =
          connectionScalar N K (ℓ 0) (σ 0) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  refine ⟨(2 * R)⁻¹, ‖centralCharge N K / 12‖ * ∑ _i : PointIndex S m,
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (-1), |2 * M| * R ^ j.natAbs *
        (|2 * M| * R ^ (-1 - j).natAbs),
    by positivity, by positivity, fun ℓ σ hℓ hσ hℓb hσb => ?_⟩
  have hr : (2 * R)⁻¹ * R ≤ 1 / 2 := le_of_eq (by field_simp)
  have hl0 : ∀ t i, ∀ j < (0 : ℤ), (liftSum σ 0 t i).coeff j = 0 := fun t i j hj => by
    rw [coeff_liftSum, if_pos (by simpa using hj)]
  have hln : ∀ t i, ∀ j < -(n : ℤ), (liftSum ℓ n t i).coeff j = 0 := fun t i j hj => by
    rw [coeff_liftSum, if_pos hj]
  have e : ∀ t, connectionScalar N K (liftSum ℓ n t) (liftSum σ 0 t) =
      centralCharge N K / 12 * ∑ i, ∑ j ∈ Finset.Icc (-(n : ℤ)) (-1),
        (liftSum ℓ n t i).coeff j * (liftSum σ 0 t i).coeff (-1 - j) := fun t => by
    rw [connectionScalar]
    exact congrArg _ (Finset.sum_congr rfl fun i _ =>
      coeff_neg_one_mul_eq_sum (hl0 t i) (hln t i))
  have hL := fun i j => differentiableOn_coeff_liftSum ℓ n hR hr i (fun k => hℓb k i) j
  have hS := fun i j => differentiableOn_coeff_liftSum σ 0 hR hr i (fun k => hσb k i) j
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · simp only [e]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      (hL i j).1.mul (hS i _).1).const_mul _
  · rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _
      fun j _ => ?_) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul (((hL i j).2 t ht).trans (by gcongr; exact le_abs_self _))
      (((hS i _).2 t ht).trans (by gcongr; exact le_abs_self _)) (norm_nonneg _) (by positivity)
  · rw [e, connectionScalar]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [coeff_neg_one_mul_eq_sum (hσ 0 i) (hℓ 0 i)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [coeff_liftSum_zero ℓ (hℓ 0 i), coeff_liftSum_zero σ (fun j hj => hσ 0 i j (by simpa using hj))]

/-- **The scalars of one connection against the orders of a lift** grow at most geometrically, with
constants which depend only on those of the coefficients. -/
theorem exists_connectionScalar_order_bound (N K : ℕ) (S : MarkedSurface) (m n : ℕ) {M R : ℝ}
    (hR : 1 ≤ R) :
    ∃ B T : ℝ, 0 ≤ B ∧ 1 ≤ T ∧ ∀ (p q : S.points) (r : ℂ)
      (ℓ : ℕ → PointIndex S m → LaurentSeries ℂ) (σ : PointIndex S m → LaurentSeries ℂ),
      IsSewingLift p q r ℓ n M R → (∀ i, ∀ j < (0 : ℤ), (σ i).coeff j = 0) →
      (∀ i (j : ℤ), ‖(σ i).coeff j‖ ≤ M * R ^ j.natAbs) →
      ∀ k, ‖connectionScalar N K (ℓ k) σ‖ ≤ B * T ^ k := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  refine ⟨‖centralCharge N K / 12‖ * ∑ _i : PointIndex S m,
      M * M * ((n + 1 : ℕ) : ℝ) * R ^ (2 * n) * (2 * R), 2 * R ^ 3,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => ?_),
    by linarith [one_le_pow₀ (n := 3) hR], fun p q r ℓ σ hℓ hσ hσb k => ?_⟩
  · have := mul_self_nonneg M
    positivity
  have hM : 0 ≤ M := hℓ.nonneg
  rw [connectionScalar, norm_mul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ => ?_) (norm_nonneg _)
  have hb : ∀ j < -((n + k : ℕ) : ℤ), (ℓ k i).coeff j = 0 := fun j hj => by
    by_cases hp : i = Sum.inl p
    · exact hp ▸ hℓ.left_below k j (by omega)
    by_cases hq : i = Sum.inl q
    · exact hq ▸ hℓ.right_below k j (by omega)
    exact hℓ.poles k i hp hq j (by omega)
  have hg : ∀ j : ℤ, ‖(ℓ k i).coeff j‖ ≤ M * R ^ k * R ^ j.natAbs := fun j =>
    (hℓ.growth k i j).trans_eq (by rw [pow_add, mul_assoc])
  refine (LaurentSeries.norm_coeff_mul_le (a := 0) hR (fun j hj => hσ i j (by simpa using hj)) hb
    (hσb i) hg (-1)).trans ?_
  have hk : ((0 + (n + k) + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * 2 ^ k := by
    have h : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 0 + (n + k) + 1 ≤ (n + 1) * 2 ^ k := by
      calc 0 + (n + k) + 1 ≤ (n + 1) * (k + 1) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ h
    exact_mod_cast h2
  simp only [Int.natAbs_neg, Int.natAbs_one, pow_one, zero_add]
  calc M * (M * R ^ k) * ((n + k + 1 : ℕ) : ℝ) * R ^ (2 * (n + k)) * (2 * R)
      ≤ M * (M * R ^ k) * (((n + 1 : ℕ) : ℝ) * 2 ^ k) * R ^ (2 * (n + k)) * (2 * R) := by
        gcongr
        simpa using hk
    _ = M * M * ((n + 1 : ℕ) : ℝ) * R ^ (2 * n) * (2 * R) * (2 * R ^ 3) ^ k := by
        rw [mul_add, pow_add, mul_pow, ← pow_mul]
        ring

/-- Without poles at the branches only the points of the glued surface meet the scalar. -/
theorem connectionScalar_eq_glueing {S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q g S') (N K : ℕ) {ℓ σ : PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ b, ∀ j < (0 : ℤ), (ℓ (Sum.inl (cond b q p))).coeff j = 0)
    (hσ : ∀ b, ∀ j < (0 : ℤ), (σ (Sum.inl (cond b q p))).coeff j = 0) :
    connectionScalar N K ℓ σ = connectionScalar N K (fun i => ℓ (glueingPointIndex G i))
      (fun i => σ (glueingPointIndex G i)) := by
  have hz : ∀ b, (σ (Sum.inl (cond b q p)) * ℓ (Sum.inl (cond b q p))).coeff (-1) = 0 :=
    fun b => LaurentSeries.coeff_mul_eq_zero_of_lt (a := 0) (b := 0) (hσ b) (hℓ b) (by norm_num)
  rw [connectionScalar, connectionScalar,
    ← Equiv.sum_comp (branchPointEquiv G) fun i => (σ i * ℓ i).coeff (-1),
    Fintype.sum_option, Fintype.sum_option]
  have hp := hz false
  have hq := hz true
  simp only [branchPointEquiv, Equiv.ofBijective_apply, branchIndex, cond_false, cond_true] at hp hq ⊢
  rw [hp, hq, zero_add, zero_add]

/-- **The factor.**  A holomorphic `d` with `d 0 = 0` is `z h' / h` for a germ with `h 0 = 1`, and
`|h z - 1| ≤ 2 B |z| / r` near zero when `|d| ≤ B` on the disc of radius `r`. -/
theorem exists_factor {d : ℂ → ℂ} {r B : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ d (ball 0 r))
    (h0 : d 0 = 0) (hB : ∀ z ∈ ball (0 : ℂ) r, ‖d z‖ ≤ B) :
    ∃ h : ℂ → ℂ, IsSewingFactor h ∧ ∀ z ∈ ball (0 : ℂ) (min r (r / (B + 1))),
      h z ≠ 0 ∧ ‖h z - 1‖ ≤ 2 * (B / r) * ‖z‖ ∧ HasDerivAt h (dslope d 0 z * h z) z := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (mem_ball_self hr))
  have hds : DifferentiableOn ℂ (dslope d 0) (ball 0 r) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).2 hd
  have hle : ∀ z ∈ ball (0 : ℂ) r, ‖dslope d 0 z‖ ≤ B / r := fun z hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hd
      (fun w hw => by rw [h0]; exact mem_closedBall_zero_iff.2 (hB w hw)) hz
  obtain ⟨P, hP⟩ := hds.isExactOn_ball
  set G : ℂ → ℂ := fun z => P z - P 0
  have hG : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt G (dslope d 0 z) z := fun z hz =>
    (hP z hz).sub_const _
  have hexp : ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt (fun w => Complex.exp (G w)) (dslope d 0 z * Complex.exp (G z)) z := fun z hz =>
    (hG z hz).cexp.congr_deriv (mul_comm _ _)
  refine ⟨fun z => Complex.exp (G z), ⟨?_, by simp [G]⟩, fun z hz => ?_⟩
  · exact DifferentiableOn.analyticAt
      (fun z hz => (hexp z hz).differentiableAt.differentiableWithinAt) (ball_mem_nhds 0 hr)
  have hz' : ‖z‖ < r ∧ ‖z‖ < r / (B + 1) := lt_min_iff.1 (mem_ball_zero_iff.1 hz)
  have hGz : ‖G z‖ ≤ B / r * ‖z‖ := by
    have h := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hG w hw).hasDerivWithinAt) hle (mem_ball_self hr) (mem_ball_zero_iff.2 hz'.1)
    simpa [G] using h
  have hG1 : ‖G z‖ ≤ 1 := hGz.trans <| by
    rw [div_mul_eq_mul_div, div_le_one hr]
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < B + 1)).1 hz'.2
    nlinarith [norm_nonneg z]
  refine ⟨Complex.exp_ne_zero _, (Complex.norm_exp_sub_one_le hG1).trans ?_,
    hexp z (mem_ball_zero_iff.2 hz'.1)⟩
  linarith

end FarTopology.ConformalBlocks

end
