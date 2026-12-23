import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# Squeezing the band about the filled sutures

The flow along which the suture function grows exponentially near the sutures keeps the sets of a
piece and carries a narrow band onto a wide one. So a band rim can be read in any narrower band.

## Main results

* `Canon.Sutured.Piece.exists_bandSqueeze`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A diffeomorphism that keeps the height and the signs, fixes the sutures and multiplies the
suture function of the narrow band on the edge by the factor `exp T`, onto the wide one. -/
private theorem exists_stretch (P : Piece N) {δ T : ℝ} (hδ : δ ≤ 1) (hT : 0 ≤ T) :
    ∃ Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, (∀ x, P.height (Ψ x) = P.height x) ∧
      (∀ x, P.sign x = 0 → Ψ x = x) ∧
      (∀ x, 0 < P.sign (Ψ x) ↔ 0 < P.sign x) ∧ (∀ x, P.sign (Ψ x) = 0 ↔ P.sign x = 0) ∧
      ∀ x, P.height x = 0 → (|P.sign (Ψ x)| ≤ δ ↔ |P.sign x| * Real.exp T ≤ δ) ∧
        (|P.sign (Ψ x)| ≤ δ → P.sign (Ψ x) = P.sign x * Real.exp T) := by
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, P.sign y) :=
    P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign
  have hB : IsCompact {x | P.height x = 0 ∧ |P.sign x| ≤ 1} :=
    P.isCompact_edge.inter_right (isClosed_le P.continuous_sign.abs continuous_const)
  obtain ⟨X, C, V, hX, hC, hX0, hV, hBV, -, hXG⟩ :=
    exists_field_mfderiv_eq isOpen_univ hG.contMDiffOn hB (subset_univ _)
      (fun x hx => P.transverse x hx.1 hx.2) ((0, 1) : ℝ × ℝ)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hV.isClosed_compl hB.isClosed (disjoint_left.2 fun x hx hxB => hx (hBV hxB))
  set Y : (y : N) → TangentSpace (𝓡 3) y := fun y => (χ y * P.sign y) • X y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N) :=
    (χ.contMDiff.mul P.contMDiff_sign).smul_section hX
  have hY0 : ∀ y ∉ C, Y y = 0 := fun y hy => by
    simp only [Y, hX0 y hy]
    exact smul_zero _
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hC hY0
  have hsm := contMDiff_flow_of_eq_zero hY h0 hint hC hY0
  have hYG : ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) y (Y y) =
      ((0 : ℝ), χ y * P.sign y) := fun y => by
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, P.sign y)) y) _ _).trans ?_
    by_cases hy : y ∈ V
    · rw [hXG y hy]
      exact Prod.ext (mul_zero _) (mul_one _)
    · rw [hχ0.self_of_nhdsSet y hy, zero_mul]
      exact (zero_smul ℝ _).trans Prod.mk_zero_zero.symm
  have hder : ∀ x t, HasDerivAt (fun τ => (P.height (Φ τ x), P.sign (Φ τ x)))
      ((0 : ℝ), χ (Φ t x) * P.sign (Φ t x)) t := fun x t =>
    hasDerivAt_map_curve (hint x) ((hG _).mdifferentiableAt (by simp)) (hYG _)
  have hh : ∀ x t, P.height (Φ t x) = P.height x := fun x t => by
    have hd : ∀ s, HasDerivAt (fun τ => P.height (Φ τ x)) 0 s := fun s =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hder x s)
    conv_rhs => rw [← h0 x]
    exact is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
      (fun τ => (hd τ).deriv) t 0
  have hs : ∀ x t, HasDerivAt (fun τ => P.sign (Φ τ x)) (χ (Φ t x) * P.sign (Φ t x)) t :=
    fun x t => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder x t)
  have hfix : ∀ x, P.sign x = 0 → ∀ t, Φ t x = x := fun x hx t =>
    congrFun (isMIntegralCurve_eq_of_contMDiff (t₀ := (0 : ℝ))
      (fun s => BoundarylessManifold.isInteriorPoint) (hY.of_le (by simp)) (hint x)
      (isMIntegralCurve_const (by simp [Y, hx])) (h0 x)) t
  -- the square of the suture function grows, and at most exponentially
  have hmono : ∀ x, Monotone fun t => P.sign (Φ t x) ^ 2 := fun x =>
    monotone_of_hasDerivAt_nonneg (fun t => (hs x t).pow 2) fun t => by
      simp only [Pi.zero_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      nlinarith [mul_nonneg (hχI (Φ t x)).1 (mul_self_nonneg (P.sign (Φ t x)))]
  have hanti : ∀ x, Antitone fun t => P.sign (Φ t x) ^ 2 * Real.exp (-2 * t) := fun x =>
    antitone_of_hasDerivAt_nonpos
      (fun t => ((hs x t).pow 2).mul ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp) fun t => by
      simp only [Pi.zero_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one,
        id]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hχI (Φ t x)).2)
        (mul_self_nonneg (P.sign (Φ t x)))) (Real.exp_pos (-2 * t)).le]
  -- inside the band the growth is exact
  have hexact : ∀ x, P.height x = 0 → |P.sign (Φ T x)| ≤ δ →
      P.sign (Φ T x) = P.sign x * Real.exp T := fun x hx hle => by
    have hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt
        (fun τ => P.sign (Φ τ x) * Real.exp (-τ)) 0 t := fun t ht => by
      have hband : Φ t x ∈ {x | P.height x = 0 ∧ |P.sign x| ≤ 1} :=
        ⟨(hh x t).trans hx, (sq_le_sq.1 (hmono x ht.2)).trans (hle.trans hδ)⟩
      have h := (hs x t).mul (hasDerivAt_neg t).exp
      rw [hχ1.self_of_nhdsSet _ hband] at h
      exact h.congr_deriv (by ring)
    have hc := constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) T (right_mem_Icc.2 hT)
    simp only [h0, neg_zero, Real.exp_zero, mul_one] at hc
    rw [← hc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hsign : ∀ x, P.sign x ≠ 0 → 0 < P.sign (Φ T x) * P.sign x := fun x hx => by
    by_contra! hle
    have hne : ∀ t ∈ Icc (0 : ℝ) T, P.sign (Φ t x) ≠ 0 := fun t ht h => by
      have := hmono x ht.1
      simp only [h0, h] at this
      nlinarith [mul_self_pos.2 hx]
    have hcont : ContinuousOn (fun t => P.sign (Φ t x)) (Icc (0 : ℝ) T) := fun t _ =>
      (hs x t).continuousAt.continuousWithinAt
    have h0mem : (0 : ℝ) ∈ uIcc (P.sign (Φ 0 x)) (P.sign (Φ T x)) := by
      rw [h0, mem_uIcc]
      rcases lt_or_gt_of_ne hx with h | h
      · exact .inl ⟨h.le, nonneg_of_mul_nonneg_left (a := P.sign (Φ T x)) (b := -P.sign x)
          (by linarith) (neg_pos.2 h)⟩
      · exact .inr ⟨nonpos_of_mul_nonpos_left hle h, h.le⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_uIcc
      (f := fun t => P.sign (Φ t x)) (a := 0) (b := T) (by rwa [uIcc_of_le hT]) h0mem
    exact hne t (by rwa [uIcc_of_le hT] at ht) ht0
  have hzero : ∀ x, P.sign (Φ T x) = 0 ↔ P.sign x = 0 := fun x =>
    ⟨fun h => by_contra fun hx => by simpa [h] using hsign x hx, fun h => by rw [hfix x h, h]⟩
  have hΦt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) := fun t =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨{ toEquiv := ⟨Φ T, Φ (-T), fun x => by rw [← hadd, neg_add_cancel, h0],
              fun x => by rw [← hadd, add_neg_cancel, h0]⟩
            contMDiff_toFun := hΦt T
            contMDiff_invFun := hΦt (-T) }, fun x => hh x T, fun x hx => hfix x hx T,
    fun x => ?_, hzero, fun x hx => ⟨⟨fun h => ?_, fun h => ?_⟩, hexact x hx⟩⟩
  · show 0 < P.sign (Φ T x) ↔ 0 < P.sign x
    rcases eq_or_ne (P.sign x) 0 with h | h
    · rw [(hzero x).2 h, h]
    · exact ⟨fun h' => pos_of_mul_pos_right (hsign x h) h'.le,
        fun h' => pos_of_mul_pos_left (hsign x h) h'.le⟩
  · change |P.sign (Φ T x)| ≤ δ at h
    rwa [← abs_of_pos (Real.exp_pos T), ← abs_mul, ← hexact x hx h]
  · show |P.sign (Φ T x)| ≤ δ
    have h1 := hanti x hT
    simp only [h0, mul_zero, Real.exp_zero, mul_one] at h1
    have h2 : P.sign (Φ T x) ^ 2 ≤ (|P.sign x| * Real.exp T) ^ 2 := by
      rw [mul_pow, sq_abs]
      have he : Real.exp T ^ 2 * Real.exp (-2 * T) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        simp
      calc P.sign (Φ T x) ^ 2
          = Real.exp T ^ 2 * (P.sign (Φ T x) ^ 2 * Real.exp (-2 * T)) := by
            rw [mul_left_comm, he, mul_one]
        _ ≤ Real.exp T ^ 2 * P.sign x ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = _ := mul_comm _ _
    exact ((sq_le_sq.1 h2).trans_eq (abs_of_nonneg (by positivity))).trans h

/-- A band rim is read in a narrower band after a diffeomorphism that keeps the sets of the
piece. -/
theorem exists_bandSqueeze {δ r : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hb : P.HasBandRimOfWidth φ δ)
    (hr : r ∈ Ioc 0 δ) :
    ∃ Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, P.HasSameSets (P.comap Ψ) ∧
      P.HasBandRimOfWidth (φ ∘ Ψ) r := by
  have hq : 1 ≤ δ / r := (one_le_div hr.1).2 hr.2
  have hq0 : 0 < δ / r := one_pos.trans_le hq
  obtain ⟨Ψ, hh, hfix, hpos, hzero, hband⟩ :=
    P.exists_stretch (T := Real.log (δ / r)) hδ.2 (Real.log_nonneg hq)
  rw [Real.exp_log hq0] at hband
  have hfill : Ψ ⁻¹' P.filled = P.filled := Set.ext fun x => by
    constructor <;> intro hx
    · rwa [mem_preimage, hfix x ((hzero x).1 (P.filled_subset hx).2)] at hx
    · rwa [mem_preimage, hfix x (P.filled_subset hx).2]
  have hS : P.HasSameSets (P.comap Ψ) := by
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_, hfill⟩
    · show 0 ≤ P.height (Ψ x) ↔ 0 ≤ P.height x
      rw [hh]
    · show P.height (Ψ x) = 0 ∧ 0 ≤ P.sign (Ψ x) ↔ P.height x = 0 ∧ 0 ≤ P.sign x
      rw [hh, le_iff_lt_or_eq, le_iff_lt_or_eq]
      exact and_congr_right' (or_congr (hpos x) (eq_comm.trans ((hzero x).trans eq_comm)))
    · show P.height (Ψ x) = 0 ∧ P.sign (Ψ x) ≤ 0 ↔ P.height x = 0 ∧ P.sign x ≤ 0
      rw [hh, ← not_lt, ← not_lt (a := (0 : ℝ)) (b := P.sign x), hpos]
  have hle : ∀ x, P.height x = 0 → (|P.sign (Ψ x)| ≤ δ ↔ |P.sign x| ≤ r) := fun x hx => by
    rw [(hband x hx).1, ← mul_div_assoc, div_le_iff₀ hr.1, mul_comm δ,
      mul_le_mul_iff_of_pos_right hδ.1]
  have hpre : {z ∈ P.edge | |P.sign z| ≤ r} = Ψ ⁻¹' {z ∈ P.edge | |P.sign z| ≤ δ} :=
    Set.ext fun x => by
      show P.height x = 0 ∧ |P.sign x| ≤ r ↔ P.height (Ψ x) = 0 ∧ |P.sign (Ψ x)| ≤ δ
      rw [hh]
      exact and_congr_right fun hx => (hle x hx).symm
  refine ⟨Ψ, hS, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨θ, hθm, hθc, h1, h2, hθ⟩ := hb.1 x hx
    have hmaps : MapsTo (fun s => δ / r * s) (Icc (-r) r) (Icc (-δ) δ) := fun s hs => by
      have he : δ / r * r = δ := div_mul_cancel₀ δ hr.1.ne'
      constructor <;> nlinarith [hs.1, hs.2]
    refine ⟨fun s => θ (δ / r * s), fun a ha b hb' hab => hθm (hmaps ha) (hmaps hb') (by
      nlinarith), hθc.comp (by fun_prop) hmaps, ?_, ?_, fun y hy => ?_⟩
    · show Circle.exp (θ (δ / r * -r)) ≠ 1
      rwa [mul_neg, div_mul_cancel₀ δ hr.1.ne']
    · show Circle.exp (θ (δ / r * r)) ≠ 1
      rwa [div_mul_cancel₀ δ hr.1.ne']
    · rw [hpre, connectedComponentIn_preimage Ψ, hfix x (P.filled_subset hx).2] at hy
      have hyB := connectedComponentIn_subset _ _ hy
      have hy0 : P.height y = 0 := (hh y).symm.trans hyB.1
      rw [comp_apply, hθ (Ψ y) hy, (hband y hy0).2 hyB.2, mul_comm]
  · obtain ⟨z, hz, hzy⟩ :=
      hb.2 _ (isParallelToFilled_comap.1 (hS.isParallelToFilled_iff.2 hx))
    refine ⟨z, hz, ?_⟩
    rwa [hpre, connectedComponentIn_preimage Ψ, hfix z (P.filled_subset hz).2]

end Canon.Sutured.Piece

end
