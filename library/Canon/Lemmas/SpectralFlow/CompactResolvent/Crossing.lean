/-
A simple crossing in a line of self-adjoint operators with compact resolvent.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Invariance

/-!
# A simple crossing

Let the kernel of a self-adjoint operator `T` with compact resolvent be spanned by one vector
`p` and let `Q` be a perturbation with `⟪Q p, j p⟫ > 0`.  An eigenvector of `T + ε Q` for a
small eigenvalue `μ` is close to a multiple of `p`, and pairing its equation with `p` shows that
`μ` has the sign of `ε`.  So one eigenvalue passes zero upwards.

## Main results

* `SpectralFlow.CompactResolvent.exists_sign_eigenvalue`: small eigenvalues have the sign of `ε`.
* `SpectralFlow.CompactResolvent.eventually_isSpectralFlow_crossing`: the flow across is one.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

namespace CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T Q : X →L[ℝ] 𝓗} {p : X}

/-- Near a one-dimensional kernel with positive derivative the small eigenvalues of `T + ε Q`
have the sign of `ε`. -/
theorem exists_sign_eigenvalue (h : CompactResolvent j T) (hp : T p = 0)
    (hker : ∀ a, T a = 0 → ∃ c : ℝ, a = c • p) (hκ : 0 < ⟪Q p, j p⟫) :
    ∃ δ > 0, ∀ ε μ : ℝ, |ε| ≤ δ → |μ| ≤ δ → ∀ a, a ≠ 0 → T a + ε • Q a = μ • j a →
      (0 < ε → 0 < μ) ∧ (ε < 0 → μ < 0) ∧ (ε = 0 → μ = 0) := by
  set κ := ⟪Q p, j p⟫
  have hp0 : p ≠ 0 := fun h0 => by simp [κ, h0] at hκ
  set n := ⟪j p, j p⟫
  have hn : 0 < n :=
    real_inner_self_pos.2 fun h0 => hp0 (h.injective (h0.trans (map_zero j).symm))
  set K : X →L[ℝ] 𝓗 := (innerSL ℝ (j p) ∘L j).smulRight (j p)
  have hKa : ∀ a, K a = ⟪j p, j a⟫ • j p := fun a => rfl
  have hTK : CompactResolvent j (T + K) :=
    h.add ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (j p) ∘L j)).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (j p))) fun a b => by
        rw [hKa, hKa, real_inner_smul_left, real_inner_smul_right, real_inner_comm (j p) (j a)]
        ring
  have hinj : Function.Injective (T + K - (0 : ℝ) • j) := by
    rw [zero_smul, sub_zero]
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    rw [_root_.add_apply, hKa] at ha
    have h1 := congrArg (fun v => ⟪v, j p⟫) ha
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, h.symm, hp, inner_zero_right,
      zero_add] at h1
    have h2 : ⟪j p, j a⟫ = 0 := (mul_eq_zero.1 h1).resolve_right hn.ne'
    rw [h2, zero_smul, add_zero] at ha
    obtain ⟨c, rfl⟩ := hker a ha
    rw [map_smul, real_inner_smul_right] at h2
    rw [(mul_eq_zero.1 h2).resolve_right hn.ne', zero_smul]
  set e := equivOfBijective (hTK.bijective_of_injective hinj)
  set C := ‖(e.symm : 𝓗 →L[ℝ] X)‖
  set η := min (1 / 2) (κ / (4 * (‖Q‖ * ‖j p‖ * ‖p‖ + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηκ : 4 * η * (‖Q‖ * ‖j p‖ * ‖p‖) < κ := by
    have h' : η * (4 * (‖Q‖ * ‖j p‖ * ‖p‖ + 1)) ≤ κ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨η / (C * (‖j‖ + ‖Q‖) + 1), by positivity, fun ε μ hε hμ a ha0 ha => ?_⟩
  set α := ⟪j p, j a⟫ / n with hα
  set r := a - α • p with hr
  have hperp : ⟪j p, j r⟫ = 0 := by
    rw [hr, map_sub, map_smul, inner_sub_right, real_inner_smul_right, hα, div_mul_cancel₀ _ hn.ne',
      sub_self]
  have her : e r = μ • j a - ε • Q a := by
    simp only [e, equivOfBijective_apply, zero_smul, sub_zero, _root_.add_apply, hKa, hperp,
      add_zero]
    rw [hr, map_sub, map_smul, hp, smul_zero, sub_zero, ← ha]
    abel
  have hrn : ‖r‖ ≤ η * ‖a‖ := by
    calc ‖r‖ = ‖(e.symm : 𝓗 →L[ℝ] X) (e r)‖ := by simp
      _ ≤ C * ‖e r‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (η / (C * (‖j‖ + ‖Q‖) + 1) * (‖j‖ + ‖Q‖) * ‖a‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [her]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add, add_mul,
            mul_assoc, mul_assoc]
          exact add_le_add (mul_le_mul hμ (j.le_opNorm a) (norm_nonneg _) (by positivity))
            (mul_le_mul hε (Q.le_opNorm a) (norm_nonneg _) (by positivity))
      _ = η * (C * (‖j‖ + ‖Q‖) / (C * (‖j‖ + ‖Q‖) + 1)) * ‖a‖ := by ring
      _ ≤ η * ‖a‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη0.le ?_) (norm_nonneg _)
          rw [div_le_one (by positivity)]
          linarith
  have han : ‖a‖ ≤ 2 * |α| * ‖p‖ := by
    have h1 : ‖a‖ ≤ ‖α • p‖ + ‖r‖ :=
      (norm_add_le (α • p) r).trans' (by rw [hr, add_sub_cancel])
    rw [norm_smul, Real.norm_eq_abs] at h1
    nlinarith [norm_nonneg a]
  have hα0 : α ≠ 0 := fun h0 => by
    rw [h0, abs_zero, mul_zero, zero_mul] at han
    exact ha0 (norm_le_zero_iff.1 han)
  have hpair : μ * (α * n) = ε * (α * κ + ⟪Q r, j p⟫) := by
    have h1 := congrArg (fun v => ⟪v, j p⟫) ha
    simp only [inner_add_left, real_inner_smul_left, h.symm, hp, inner_zero_right, zero_add] at h1
    have h2 : α * κ + ⟪Q r, j p⟫ = ⟪Q a, j p⟫ := by
      rw [hr, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
      ring
    rw [h2, hα, div_mul_cancel₀ _ hn.ne', real_inner_comm (j a) (j p), ← h1]
  have hbound : |⟪Q r, j p⟫| < κ * |α| := by
    calc |⟪Q r, j p⟫| ≤ ‖Q r‖ * ‖j p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Q‖ * (η * (2 * |α| * ‖p‖)) * ‖j p‖ := by
          refine mul_le_mul_of_nonneg_right ((Q.le_opNorm r).trans (mul_le_mul_of_nonneg_left
            (hrn.trans (mul_le_mul_of_nonneg_left han hη0.le)) (norm_nonneg _))) (norm_nonneg _)
      _ = 2 * η * (‖Q‖ * ‖j p‖ * ‖p‖) * |α| := by ring
      _ < κ * |α| := by
          refine mul_lt_mul_of_pos_right ?_ (abs_pos.2 hα0)
          linarith [show (0 : ℝ) ≤ η * (‖Q‖ * ‖j p‖ * ‖p‖) by positivity]
  have hpos : 0 < α * (α * κ + ⟪Q r, j p⟫) := by
    have h1 : |α * ⟪Q r, j p⟫| < κ * (α * α) := by
      rw [abs_mul, ← abs_mul_abs_self α]
      nlinarith [abs_pos.2 hα0]
    nlinarith [neg_abs_le (α * ⟪Q r, j p⟫)]
  have hμε : μ * (α * α * n) = ε * (α * (α * κ + ⟪Q r, j p⟫)) := by linear_combination α * hpair
  have hαn : 0 < α * α * n := mul_pos (mul_self_pos.2 hα0) hn
  refine ⟨fun hε0 => ?_, fun hε0 => ?_, fun hε0 => ?_⟩
  · exact pos_of_mul_pos_left (hμε ▸ mul_pos hε0 hpos) hαn.le
  · exact neg_of_mul_neg_left (hμε ▸ mul_neg_of_neg_of_pos hε0 hpos) hαn.le
  · rw [hε0, zero_mul] at hμε
    exact (mul_eq_zero.1 hμε).resolve_right hαn.ne'

/-- **One eigenvalue passes zero upwards** along a short line through an operator with a
one-dimensional kernel and positive derivative there. -/
theorem eventually_isSpectralFlow_crossing (hreg : ∀ t : ℝ, CompactResolvent j (T + t • Q))
    (hp : T p = 0) (hker : ∀ a, T a = 0 → ∃ c : ℝ, a = c • p) (hκ : 0 < ⟪Q p, j p⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSpectralFlow (fun t => toPMap j (T + ((2 * t - 1) * ε) • Q)) 0 1 1 := by
  have h : CompactResolvent j T := by simpa using hreg 0
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hκ
  obtain ⟨δ, hδ, hsign⟩ := h.exists_sign_eigenvalue hp hker hκ
  obtain ⟨a, ha, haδ, h1, h2⟩ := h.exists_pos_level hδ
  -- the eigenvalues in the window for a small parameter
  have heig : ∀ ε μ : ℝ, |ε| ≤ δ → μ ∈ Icc (-a) a →
      ¬ Function.Injective (T + ε • Q - μ • j) →
      (0 < ε → 0 < μ) ∧ (ε < 0 → μ < 0) ∧ (ε = 0 → μ = 0) := by
    intro ε μ hε hμ hni
    obtain ⟨b, hb0, hb⟩ := not_not.1 (mt injective_sub_smul_iff.2 hni)
    exact hsign ε μ hε ((abs_le.2 hμ).trans haδ.le) b hb0 (by simpa using hb)
  have hT1 : eigenCount (toPMap j T) (Icc (-a) a) = 1 := by
    unfold eigenCount
    rw [spectralSubspace_eq_of_subset (toPMap j T)
      (singleton_subset_iff.2 (show (0 : ℝ) ∈ Icc (-a) a from ⟨by linarith, ha.le⟩))
      (fun μ hμ hne => (eigenspace_toPMap_eq_bot_iff h.injective).2 (by_contra fun hni => hne
        ((heig 0 μ (by simp [hδ.le]) hμ (by simpa using hni)).2.2 rfl))),
      ← Icc_self (0 : ℝ), spectralSubspace_Icc_self, eigenspace_toPMap h.injective]
    have hk : LinearMap.ker ((T : X →ₗ[ℝ] 𝓗) - (0 : ℝ) • (j : X →ₗ[ℝ] 𝓗)) = ℝ ∙ p := by
      ext b
      simp only [zero_smul, sub_zero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        Submodule.mem_span_singleton]
      exact ⟨fun hb => (hker b hb).imp fun c hc => hc.symm, fun ⟨c, hc⟩ => by simp [← hc, hp]⟩
    rw [hk, Submodule.map_span, image_singleton, finrank_span_singleton]
    exact fun h0 => hp0 (h.injective (h0.trans (map_zero j).symm))
  have hlim : Tendsto (fun s : ℝ => T + s • Q) (𝓝 0) (𝓝 T) := by
    have hc : Continuous fun s : ℝ => T + s • Q := by fun_prop
    simpa using hc.tendsto 0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((h.eventually_injective hlim h1).and (h.eventually_injective hlim h2)).and
      (h.eventually_eigenCount_eq hlim (Eventually.of_forall hreg) h2 h1))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hδ)] with ε hε
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, |(2 * t - 1) * ε| ≤ ε := fun t ht => by
    rw [abs_mul, abs_of_pos hε.1]
    exact mul_le_of_le_one_left hε.1.le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hgood := fun t ht => hball (y := (2 * t - 1) * ε)
    (by rw [Real.dist_eq, sub_zero]; exact (hs t ht).trans_lt (hε.2.trans_le (min_le_left _ _)))
  have hgap : IsGapLevel (fun t => toPMap j (T + ((2 * t - 1) * ε) • Q)) 0 1 a :=
    isGapLevel ha (by fun_prop) (fun t _ => hreg _) fun t ht => (hgood t ht).1
  have hεδ : |ε| ≤ δ ∧ |(-ε)| ≤ δ := by
    rw [abs_neg, and_self, abs_of_pos hε.1]
    exact hε.2.le.trans (min_le_right _ _)
  have hplus : eigenCount (toPMap j (T + ε • Q)) (Icc 0 a) = 1 := by
    have hε1 := (hgood 1 (by simp)).2
    norm_num at hε1
    rw [← hT1, ← hε1]
    exact (congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W) (spectralSubspace_eq_of_subset _
      (Icc_subset_Icc (by linarith) le_rfl) fun μ hμ hn =>
        (eigenspace_toPMap_eq_bot_iff h.injective).2 (by_contra fun hni =>
          hn ⟨((heig ε μ hεδ.1 hμ hni).1 hε.1).le, hμ.2⟩))).symm
  have hminus : eigenCount (toPMap j (T + (-ε) • Q)) (Icc 0 a) = 0 := by
    have hbot : spectralSubspace (toPMap j (T + (-ε) • Q)) (Icc 0 a) = ⊥ :=
      iSup₂_eq_bot.2 fun μ hμ =>
        (eigenspace_toPMap_eq_bot_iff h.injective).2 (by_contra fun hni =>
          absurd ((heig (-ε) μ hεδ.2 ⟨by linarith [hμ.1], hμ.2⟩ hni).2.1 (by linarith [hε.1]))
            (not_lt.2 hμ.1))
    rw [eigenCount, hbot, finrank_bot]
  have := hgap.isSpectralFlow zero_le_one
  norm_num [← neg_smul, hplus, hminus] at this
  simpa [hplus, hminus] using this

end CompactResolvent

end SpectralFlow
