/-
Zeros of a family of maps near the boundary of a half space.
-/
import Canon.Lemmas.Manifold.SignedZeros.Product
import Canon.Lemmas.Manifold.SignedZeros.Restrict

/-!
# Zeros that leave a half space

A family of maps of a half space vanishes at the time zero at a boundary point, where its derivative
is invertible.  Then one zero enters or leaves the half space at this time.

## Main results

* `SignedZeros.hasZeroNumber_affine`: the zeros of an affine map.
* `SignedZeros.eventually_hasZeroNumber_halfSpace`: a zero that leaves a half space.
-/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The number of zeros of an affine map. -/
theorem hasZeroNumber_affine {T : E →L[ℝ] E} (hT : T.det ≠ 0) {V : Set E} (hV : IsOpen V) (z : E)
    [Decidable (z ∈ V)] : HasZeroNumber (fun _ => OpenPartialHomeomorph.refl E) V
      (fun x => T (x - z)) (if z ∈ V then (SignType.sign T.det : ℤ) else 0) := by
  have hinj (x : E) : T x = 0 ↔ x = 0 :=
    map_eq_zero_iff T (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero T hT).injective
  have h0 : V ∩ (fun x => T (x - z)) ⁻¹' {0} = V ∩ {z} := by
    ext x
    exact and_congr_right fun _ => (hinj _).trans sub_eq_zero
  have hd (x : E) : HasFDerivAt (fun x => T (x - z)) T x :=
    T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
  have hj (x : E) : jacobianSign (fun _ => OpenPartialHomeomorph.refl E) (fun x => T (x - z)) x =
      SignType.sign T.det := congrArg (fun L : E →L[ℝ] E => (SignType.sign L.det : ℤ)) (hd x).fderiv
  have h := isOrientedAtlas_refl.hasZeroNumber_of_regular hV (f := fun x => T (x - z))
    (h0 ▸ ((finite_singleton z).subset inter_subset_right).isCompact) fun x _ _ =>
      ⟨.of_forall fun y => (T.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt,
        jacobianSign_ne_zero_iff.2 (ne_of_eq_of_ne (congrArg ContinuousLinearMap.det (hd x).fderiv)
          hT)⟩
  convert h using 1
  rw [count, h0]
  split_ifs with hz
  · rw [inter_eq_right.2 (singleton_subset_iff.2 hz), finsum_mem_singleton, hj]
  · rw [inter_singleton_eq_empty.2 hz, finsum_mem_empty]

/-- **A zero that leaves a half space**: the map `F (s, ·)` is `T (x - s z)` up to smaller terms. -/
theorem eventually_hasZeroNumber_halfSpace {F : ℝ × E → E} {T : E →L[ℝ] E} (hT : T.det ≠ 0) {z : E}
    {l : E →L[ℝ] ℝ} (hF0 : F 0 = 0)
    (hF : HasFDerivWithinAt F (T.comp (.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight z))
      {q | 0 ≤ l q.2} 0)
    (hFc : ∀ᶠ q in 𝓝 (0 : ℝ × E), 0 < l q.2 → ContinuousAt (fun x => F (q.1, x)) q.2)
    (hz : l z ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      HasZeroNumber (fun _ => OpenPartialHomeomorph.refl E) {x | ‖x‖ < δ ∧ 0 < l x}
        (fun x => F (s, x)) (if 0 < s * l z then (SignType.sign T.det : ℤ) else 0) := by
  classical
  let L := ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero T hT
  obtain ⟨K, hK, hKL⟩ : ∃ K > 0, ∀ x, ‖x‖ ≤ K * ‖T x‖ := by
    refine ⟨‖(L.symm : E →L[ℝ] E)‖ + 1, by positivity, fun x => ?_⟩
    have h1 := (L.symm : E →L[ℝ] E).le_opNorm (T x)
    have h2 : (L.symm : E →L[ℝ] E) (T x) = x := L.symm_apply_apply x
    rw [h2] at h1
    nlinarith [norm_nonneg (T x)]
  -- the zeros are near `s z`
  obtain ⟨μ, hμ, hμz⟩ : ∃ μ > 0, ‖l‖ * μ ≤ |l z| / 2 := by
    refine ⟨|l z| / 2 / (‖l‖ + 1), by positivity, ?_⟩
    rw [mul_div_left_comm]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by simp))
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, K * ε ≤ 1 / 2 ∧ K * ε * (1 + ‖z‖) ≤ μ / 2 := by
    refine ⟨min (1 / (2 * K)) (μ / (2 * K * (1 + ‖z‖))), by positivity, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le).trans_eq ?_
      field_simp
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le)
        (by positivity)).trans_eq ?_
      field_simp
  have h1 : ∀ᶠ q in 𝓝 (0 : ℝ × E), 0 < l q.2 → ‖F q - T (q.2 - q.1 • z)‖ ≤ ε * ‖q‖ := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hF.isLittleO.def hε)] with q hq hq0
    simpa [hF0] using hq hq0.le
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hFc)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ'
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < δ₀ ∧ |s| * (‖z‖ + μ) < δ := by
    have h3 : Tendsto (fun s : ℝ => (|s|, |s| * (‖z‖ + μ))) (𝓝 0) (𝓝 (0, 0)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h3.eventually ((gt_mem_nhds hδ₀).prod_nhds (gt_mem_nhds hδ'.1))
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with s ⟨hs, hs'⟩ hs0
  let V : Set E := {x | ‖x‖ < δ ∧ 0 < l x}
  have hV : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const l.continuous)
  have hball {x : E} (hx : x ∈ V) : (s, x) ∈ ball (0 : ℝ × E) δ₀ :=
    mem_ball_zero_iff.2 (max_lt hs (hx.1.trans hδ'.2))
  let H (θ : ℝ) (x : E) : E := T (x - s • z) + θ • (F (s, x) - T (x - s • z))
  have hH : ContinuousOn (fun q : ℝ × E => H q.1 q.2) {q | q.2 ∈ V} := by
    have h3 : ContinuousOn (fun x => F (s, x)) V := fun x hx =>
      ((hδ _ (hball hx)).2 hx.2).continuousWithinAt
    have h4 : ContinuousOn (fun q : ℝ × E => F (s, q.2)) {q | q.2 ∈ V} :=
      h3.comp continuousOn_snd fun q hq => hq
    have h5 : Continuous fun q : ℝ × E => T (q.2 - s • z) := T.continuous.comp (by fun_prop)
    exact h5.continuousOn.add (continuousOn_fst.smul (h4.sub h5.continuousOn))
  have hz0 {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {x : E} (hx : x ∈ V) (h0 : H θ x = 0) :
      ‖x - s • z‖ ≤ |s| * μ := by
    have h3 : ‖T (x - s • z)‖ ≤ ε * ‖(s, x)‖ := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans ((hδ _ (hball hx)).1 hx.2)
    have h4 : ‖x‖ ≤ |s| * ‖z‖ + ‖x - s • z‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul]
      simpa using norm_add_le (s • z) (x - s • z)
    have h5 : ‖(s, x)‖ ≤ |s| + ‖x‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg x)) (le_add_of_nonneg_left (abs_nonneg s))
    have h6 := (hKL (x - s • z)).trans (mul_le_mul_of_nonneg_left (h3.trans
      (mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right h4 |s|)) hε.le)) hK.le)
    nlinarith [norm_nonneg (x - s • z), abs_nonneg s]
  have hl {x : E} (hx : ‖x - s • z‖ ≤ |s| * μ) : |l x - s * l z| ≤ |s * l z| / 2 := by
    have h3 := l.le_opNorm (x - s • z)
    rw [map_sub, map_smul, smul_eq_mul, Real.norm_eq_abs] at h3
    rw [abs_mul]
    nlinarith [norm_nonneg l, abs_nonneg s, mul_le_mul_of_nonneg_left hx (norm_nonneg l)]
  have hlz : 0 < |s * l z| := abs_pos.2 (mul_ne_zero hs0 hz)
  have hzV : s • z ∈ V ↔ 0 < s * l z := by
    refine ⟨fun h => by simpa using h.2, fun h => ⟨?_, by simpa using h⟩⟩
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg s]
  let Q : Set E := closedBall (s • z) (|s| * μ) ∩ {x | |s * l z| / 2 ≤ l x}
  have hQ : IsCompact Q := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const l.continuous)
  have hQV : Q ⊆ V := fun x hx => by
    refine ⟨?_, (half_pos hlz).trans_le hx.2⟩
    have h3 := norm_add_le (s • z) (x - s • z)
    rw [add_sub_cancel, norm_smul, Real.norm_eq_abs] at h3
    have h4 := mem_closedBall_iff_norm.1 hx.1
    linarith
  have h3 := isOrientedAtlas_refl.hasZeroNumber_of_homotopy (Ω := {q | q.2 ∈ V}) (F := H)
    (hV.preimage continuous_snd) hH ?_ ((hasZeroNumber_affine hT hV (s • z)).congr fun x _ => ?_)
  · rw [if_congr hzV rfl rfl] at h3
    exact h3.congr fun x _ => by simp [H]
  · have h4 := ContinuousOn.preimage_isClosed_of_isClosed
      (hH.mono fun q (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Q) => hQV hq.2)
      (isClosed_Icc.prod hQ.isClosed) isClosed_singleton (t := {0})
    convert (isCompact_Icc.prod hQ).of_isClosed_subset h4 inter_subset_left using 1
    ext q
    refine ⟨fun ⟨h5, h6, h7⟩ => ⟨⟨h6, ?_⟩, h7⟩, fun h => ⟨hQV h.1.2, h.1.1, h.2⟩⟩
    have h8 := hz0 h6 h5 h7
    have h9 := abs_le.1 (hl h8)
    refine ⟨mem_closedBall_iff_norm.2 h8, ?_⟩
    have h10 : 0 < l q.2 := h5.2
    show |s * l z| / 2 ≤ l q.2
    rcases abs_choice (s * l z) with h11 | h11 <;> linarith
  · simp [H]

end SignedZeros
