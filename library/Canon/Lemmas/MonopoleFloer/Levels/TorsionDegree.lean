/-
The degrees of solutions near the field, in torsion classes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree

/-!
# Small degrees in torsion classes

For a large perturbation we consider solutions of the monopole equations that are near the vacuum,
up to a bounded integral.  If the class of the spin-c structure is torsion, then their degrees are
small against the perturbation.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_abs_degree_le`
-/

open scoped ContDiff Manifold Matrix
open FarTopology.InstantonClosed (symmOps)
open Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.LargeField Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The functional is bounded by the curvature and its integral. -/
private theorem exists_abs_chernSimonsDirac_le_rpow {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u))
    (hf : HasFlatConnection he u) : ∃ C, 0 ≤ C ∧ ∀ a : Y → Fin 3 → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → ∀ R ≥ 0, ∀ E ≥ 0,
        (∀ y k, |starCurvature he u a y k| ≤ R) →
        ∫ y, ∑ k, |starCurvature he u a y k| ∂frameVolume e ≤ E →
          |chernSimonsDirac he u (a, 0)| ≤ C * (1 + R ^ (2 / 3 : ℝ) * E ^ (4 / 3 : ℝ)) := by
  obtain ⟨a₀, ha₀, h0⟩ := hf
  obtain ⟨C, hC⟩ := FlowAsymptotics.exists_abs_integral_mul_frameCurl_le he
  refine ⟨|chernSimonsDirac he u (a₀, 0)| + |C|, by positivity, fun a ha R hR0 E hE0 hR hE => ?_⟩
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a - a₀) := ha.sub ha₀
  have h1 := chernSimonsDirac_add_smul hu ha₀ hb 1
  have h2 (k : Fin 3) (y : Y) : frameCurl he (fun k y => (a - a₀) y k) k y =
      starCurvature he u a y k := by
    rw [frameCurl_sub ha ha₀, h0]
    exact sub_zero _
  have h3 := hC (fun k y => (a - a₀) y k) (contMDiff_pi_space.1 hb) R E
    (fun k y => (h2 k y).symm ▸ hR y k) (by simpa only [h2] using hE)
  rw [one_smul, add_sub_cancel, h0] at h1
  simp only [Pi.zero_apply, dotProduct_zero, integral_zero, mul_zero, add_zero, one_pow] at h1
  have h4 : 0 ≤ R ^ (2 / 3 : ℝ) * E ^ (4 / 3 : ℝ) := by positivity
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self C) h4
  have h6 := mul_nonneg (abs_nonneg (chernSimonsDirac he u (a₀, 0))) h4
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  rw [mul_assoc] at h3
  linarith [abs_nonneg C, abs_nonneg (∫ y, ∑ k, (a - a₀) y k *
    frameCurl he (fun k y => (a - a₀) y k) k y ∂frameVolume e)]

namespace DataPath

variable [ConnectedSpace Y] (P : DataPath Y)

/-- The functional is bounded by the curvature and its integral, with one constant for the times in
a compact set. -/
private theorem exists_abs_chernSimonsDirac_le_rpow
    (hf : HasFlatConnection (P.isLocalFrameOn 0) (P.datum 0).field) {M : Set ℝ} (hM : IsCompact M) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ M, ∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      ∀ R ≥ 0, ∀ E ≥ 0,
        (∀ y, ∑ k, |starCurvature (P.isLocalFrameOn t) (P.datum t).field a y k| ≤ R) →
        ∫ y, ∑ k, |starCurvature (P.isLocalFrameOn t) (P.datum t).field a y k|
          ∂frameVolume (P.frame t) ≤ E →
        |chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (a, 0)| ≤
          C * (1 + R ^ (2 / 3 : ℝ) * E ^ (4 / 3 : ℝ)) := by
  obtain ⟨L, hL⟩ := P.exists_isComparable hM
  obtain ⟨C, hC0, hC⟩ := FurtherProofs.MonopoleKnot.exists_abs_chernSimonsDirac_le_rpow
    (he := P.isLocalFrameOn 0) (SeibergWitten.contMDiff_direction _ _ (P.datum 0).contMDiff_field
      (P.datum 0).field_ne_zero) hf
  set A := 9 * L ^ 2
  set c := (ENNReal.ofReal ((Fintype.card (Fin 3)).factorial • L ^ Fintype.card (Fin 3))).toReal
  have hA : 0 ≤ A := by positivity
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hq : 0 ≤ A ^ (2 / 3 : ℝ) * (3 * A * c) ^ (4 / 3 : ℝ) := by positivity
  refine ⟨C * (1 + A ^ (2 / 3 : ℝ) * (3 * A * c) ^ (4 / 3 : ℝ)), by positivity,
    fun t ht a ha R hR0 E hE0 hR hE => ?_⟩
  have hdir : SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field =
      SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field :=
    funext fun y => (direction_datum 0 y).trans (direction_datum t y).symm
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn 0)
  obtain ⟨e, he', hpos⟩ := e
  obtain rfl : e = P.frame 0 := he
  rw [← FlowAsymptotics.chernSimonsDirac_mulVec ⟨_, P.isLocalFrameOn t, fun y =>
    (orientation_eq_of_det_frameMatrix_pos _ he' _ (P.det_frameMatrix_pos t 0 y)).trans (hpos y)⟩
      ⟨_, he', hpos⟩ hdir ha]
  set S : Y → ℝ := fun y => ∑ k, |starCurvature (P.isLocalFrameOn t) (P.datum t).field a y k|
  have hS : Continuous S := continuous_finsetSum _ fun k _ =>
    (((isSmoothFunctionFamily_starCurvature (SeibergWitten.contMDiff_direction _ _
      (P.datum t).contMDiff_field (P.datum t).field_ne_zero) (isSmoothFunctionFamily_const ha)
        k).contMDiff 0).continuous).abs
  have hS0 (y : Y) : 0 ≤ S y := Finset.sum_nonneg fun k _ => abs_nonneg _
  have h1 (y : Y) (k : Fin 3) : |starCurvature he' (P.datum 0).field
      (fun y => frameMatrix (P.isLocalFrameOn t) (P.frame 0) y *ᵥ a y) y k| ≤ A * S y :=
    FlowAsymptotics.abs_starCurvature_mulVec_le (P.isLocalFrameOn t) he' hdir
      ((hL t ht).matrix_symm_le y) ha (fun k => Finset.single_le_sum
        (f := fun k => |starCurvature (P.isLocalFrameOn t) (P.datum t).field a y k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ k)) k
  have h2 : ∫ y, S y ∂frameVolume (P.frame 0) ≤ c * ∫ y, S y ∂frameVolume (P.frame t) := by
    refine (integral_mono_measure (FlowAsymptotics.frameVolume_le_smul he' (P.isLocalFrameOn t)
      (hL t ht).matrix_le) (ae_of_all _ hS0) ?_).trans_eq (integral_smul_measure _ _)
    exact (integrable_frameVolume (P.isLocalFrameOn t) hS).smul_measure ENNReal.ofReal_ne_top
  refine (hC _ (FlowAsymptotics.contMDiff_mulVec _ he' ha) (A * R) (by positivity) (3 * A * c * E)
    (by positivity) (fun y k => (h1 y k).trans (mul_le_mul_of_nonneg_left (hR y) hA)) ?_).trans ?_
  · refine (integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun k _ =>
      abs_nonneg _) ((integrable_frameVolume he' hS).const_mul (3 * A)) (ae_of_all _ fun y =>
        (Finset.sum_le_sum fun k _ => h1 y k).trans_eq (by simp; ring))).trans ?_
    rw [integral_const_mul, mul_assoc (3 * A)]
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hE hc)) (by positivity)
  · rw [mul_assoc C, Real.mul_rpow hA hR0, Real.mul_rpow (by positivity) hE0, mul_mul_mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have h3 : 0 ≤ R ^ (2 / 3 : ℝ) * E ^ (4 / 3 : ℝ) := by positivity
    nlinarith

private theorem abs_le_abs_mul (x : ℝ) : |x| ≤ |2 * Real.pi ^ 2 * x| := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2)]
  exact le_mul_of_one_le_left (abs_nonneg x) (by nlinarith [Real.pi_gt_three])

private theorem mul_rpow_le {A ε r : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hr : 0 < r)
    (h : (A / ε) ^ 24 ≤ r) : A * r ^ (23 / 24 : ℝ) ≤ ε * r := by
  have h1 : A ≤ ε * r ^ (1 / 24 : ℝ) := by
    rw [← div_le_iff₀' hε]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 24 ≠ 0)).1
      (h.trans_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hr]
  norm_num

/-- **Solutions near the field have small degrees**, for a torsion class. -/
theorem exists_abs_degree_le (hf : HasFlatConnection (P.isLocalFrameOn 0) (P.datum 0).field)
    {v : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v) {M : Set ℝ} (hM : IsCompact M)
    (hvol : ∃ C, ∀ t ∈ M, ∀ ε > 0,
      (frameVolume (P.frame t)).real {y | √(v t y ⬝ᵥ v t y) ≤ ε} ≤ C * ε ^ 2) (B : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C > 0, ∀ t ∈ M, ∀ r ≥ C, ∀ (P' : DataPath Y) τ, P'.frame τ = P.frame t →
      P'.direction = P.direction → ∀ x, IsSmoothField x →
      IsPath (P'.isLocalFrameOn τ) (P'.datum τ).field (v t) 0 r (fun _ => (x.1, (√r)⁻¹ • x.2)) →
      ∫ y, r * ‖LargeField.spinorVector (SeibergWitten.direction (P'.isLocalFrameOn τ)
        (P'.datum τ).field y) (((√r)⁻¹ • x.2) y) - v t y‖ ∂frameVolume (P'.frame τ) ≤ B →
      ∀ T ∈ symmOps _, ‖T - (P'.datum τ).zeroPart x‖ ≤ 1 → ∀ m, (P'.datum τ).HasFlow T m →
        |(m : ℝ)| ≤ ε * r := by
  obtain ⟨D, hD0, hD⟩ := P.exists_abs_chernSimonsDirac_add_le_of_zeros hM hv
    (b := fun _ _ => 0) contMDiff_const hvol
  obtain ⟨C, hC0, hC⟩ := P.exists_abs_chernSimonsDirac_le_rpow hf hM
  have hn (t : ℝ) := SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero
  have hn1 (t : ℝ) (y : Y) := dotProduct_direction_self (P.isLocalFrameOn t) (P.datum t).field
    ((P.datum t).field_ne_zero y)
  obtain ⟨κ, hκ, h1⟩ := exists_norm_sq_spinor_le_sqrt_family
    ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩ hn hn1 hM hv (b := fun _ _ => 0)
      contMDiff_const
  obtain ⟨V, hV0, hV⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hv
  set K := 3 * (3 * V + κ)
  have hK : 0 ≤ K := by positivity
  have hB : 0 ≤ 3 * |B| := by positivity
  set A := D * (|B| + 1) + C * (1 + K ^ (2 / 3 : ℝ) * (3 * |B|) ^ (4 / 3 : ℝ))
  have hA : 0 ≤ A := by positivity
  obtain ⟨F, hF⟩ : ∃ F, F = (A / ε) ^ 24 := ⟨_, rfl⟩
  have hAε : 0 ≤ A / ε := by positivity
  have hF0 : 0 ≤ F := hF ▸ pow_nonneg hAε 24
  refine ⟨1 + D + F, by positivity, fun t ht r hr P' τ hfr hd x hx hxp hxB T hT hTZ m hm => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hrF : F ≤ r := by linarith
  have h2 := hD t ht r (by linarith) P' τ hfr hd x hx hxp T hT hTZ m hm
  have h3 : |chernSimonsDirac (P'.isLocalFrameOn τ) (P'.datum τ).field (x.1, 0)| ≤
      C * (1 + (K * r) ^ (2 / 3 : ℝ) * (3 * |B|) ^ (4 / 3 : ℝ)) := by
    have hu : (P'.datum τ).field = (P.datum t).field := by
      change (fun y => ∑ k, P'.direction y k • P'.frame τ k y) = _
      rw [hfr, hd]
      rfl
    have key (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (y : Y) → TangentSpace (𝓡 3) y) (h2 : e = P.frame t) (h3 : u = (P.datum t).field)
        (hx : IsPath he u (v t) 0 r (fun _ => (x.1, (√r)⁻¹ • x.2)))
        (hxB : ∫ y, r * ‖LargeField.spinorVector (SeibergWitten.direction he u y)
          (((√r)⁻¹ • x.2) y) - v t y‖ ∂frameVolume e ≤ B) :
        |chernSimonsDirac he u (x.1, 0)| ≤
          C * (1 + (K * r) ^ (2 / 3 : ℝ) * (3 * |B|) ^ (4 / 3 : ℝ)) := by
      subst h2 h3
      obtain ⟨hxs, hF, -⟩ := isPath_const_iff.1 hx
      have h4 (y : Y) : ∑ k, |starCurvature he (P.datum t).field x.1 y k| ≤
          3 * (r * ‖LargeField.spinorVector (SeibergWitten.direction he (P.datum t).field y)
            (((√r)⁻¹ • x.2) y) - v t y‖) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (nsmul_eq_mul _ _)
        rw [hF, Pi.zero_apply, Pi.zero_apply, add_zero, abs_mul, abs_of_pos hr0]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (_ - v t y) k) hr0.le
      refine hC t ht x.1 hxs.1 (K * r) (by positivity) (3 * |B|) hB (fun y => (h4 y).trans ?_) ?_
      · obtain ⟨N, hN, -⟩ := exists_slice_le (hn t) hx
        have h5 := h1 t ht r hr1 _ N hx (fun _ => hN) 0 y
        have h6 : √(v t y ⬝ᵥ v t y) ≤ 2 * V := by
          rw [← norm_imQ_eq]
          exact norm_imQ_le_of_abs_le fun k => (norm_le_pi_norm (v t y) k).trans (hV () t ht y)
        have h7 : ‖LargeField.spinorVector (SeibergWitten.direction he (P.datum t).field y)
            (((√r)⁻¹ • x.2) y)‖ ≤ ‖((√r)⁻¹ • x.2) y‖ ^ 2 :=
          (pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun k => abs_spinorVector_le (hn1 t y) _ k
        have h8 : κ * r ^ (-(1 / 3) : ℝ) ≤ κ := mul_le_of_le_one_right hκ.le
          (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by norm_num))
        have h9 := mul_le_mul_of_nonneg_left ((norm_sub_le (LargeField.spinorVector
          (SeibergWitten.direction he (P.datum t).field y) (((√r)⁻¹ • x.2) y)) (v t y)).trans
            (add_le_add (h7.trans (h5.trans (add_le_add h6 h8))) (hV () t ht y))) hr0.le
        linarith
      · have hc : Continuous fun y => r * ‖LargeField.spinorVector (SeibergWitten.direction he
            (P.datum t).field y) (((√r)⁻¹ • x.2) y) - v t y‖ :=
          (((continuous_pi fun k => ((isSmoothFunctionFamily_spinorVector (hn t)
            (isSmoothFunctionFamily_const hxs.2) k).contMDiff 0).continuous).sub
              (hv.contMDiff t).continuous).norm).const_mul r
        refine (integral_mono_of_nonneg (ae_of_all _ fun y => Finset.sum_nonneg fun k _ =>
          abs_nonneg _) ((integrable_frameVolume he hc).const_mul 3) (ae_of_all _ h4)).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hxB.trans (le_abs_self B)) (by norm_num)
    exact key _ (P'.isLocalFrameOn τ) _ hfr hu hxp hxB
  have h4 : r ^ (2 / 3 : ℝ) ≤ r ^ (23 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have h5 : 1 ≤ r ^ (23 / 24 : ℝ) := Real.one_le_rpow hr1 (by norm_num)
  have h6 := mul_rpow_le hA hε hr0 (hF ▸ hrF)
  refine le_trans ?_ h6
  rw [Real.mul_rpow hK hr0.le] at h3
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (hxB.trans (le_abs_self B)) 1) (by positivity : 0 ≤ r ^ (23 / 24 : ℝ))) hD0.le
  have h8 : 1 + K ^ (2 / 3 : ℝ) * r ^ (2 / 3 : ℝ) * (3 * |B|) ^ (4 / 3 : ℝ) ≤
      (1 + K ^ (2 / 3 : ℝ) * (3 * |B|) ^ (4 / 3 : ℝ)) * r ^ (23 / 24 : ℝ) := by
    have h9 := mul_le_mul_of_nonneg_left h4
      (by positivity : 0 ≤ K ^ (2 / 3 : ℝ) * (3 * |B|) ^ (4 / 3 : ℝ))
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 hC0
  have h10 := abs_le_abs_mul m
  have h11 := abs_sub (chernSimonsDirac (P'.isLocalFrameOn τ) (P'.datum τ).field (x.1, 0) +
    2 * Real.pi ^ 2 * m) (chernSimonsDirac (P'.isLocalFrameOn τ) (P'.datum τ).field (x.1, 0))
  rw [add_sub_cancel_left] at h11
  linarith

end DataPath

end FurtherProofs.MonopoleKnot
