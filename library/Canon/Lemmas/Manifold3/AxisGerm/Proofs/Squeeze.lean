import Mathlib.Analysis.Complex.Basic

/-!
# Cutting off a bounded homeomorphism of the infinite cylinder

A homeomorphism of `ℂ × ℝ` that is the identity from the radius one on and moves points a bounded
distance agrees on a given slab with one of compact support.

Route: the map `p ↦ p / (1 + |t|)`, where `t` is the height of `p`, takes space to a slab and the
cylinder to a bounded part of it.  There the homeomorphism moves points the less, the nearer they
are to the boundary of the slab, so the identity extends it.

## Main results

* `Manifold3.AxisGerm.exists_compactSupport_eqOn`
-/

noncomputable section

open Set Filter Topology

namespace Manifold3.AxisGerm

/-- The point `p` moved into the slab of height one. -/
def squeeze (p : ℂ × ℝ) : ℂ × ℝ :=
  (1 + |p.2|)⁻¹ • p

/-- The point `q` of the slab of height one moved back. -/
def stretch (q : ℂ × ℝ) : ℂ × ℝ :=
  (1 - |q.2|)⁻¹ • q

theorem one_sub_abs_squeeze (p : ℂ × ℝ) : 1 - |(squeeze p).2| = (1 + |p.2|)⁻¹ := by
  have h : 0 < 1 + |p.2| := by positivity
  rw [squeeze, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h)]
  field_simp
  ring

theorem stretch_squeeze (p : ℂ × ℝ) : stretch (squeeze p) = p := by
  rw [stretch, one_sub_abs_squeeze, squeeze, inv_inv, smul_inv_smul₀ (by positivity)]

theorem one_add_abs_stretch {q : ℂ × ℝ} (hq : |q.2| < 1) : 1 + |(stretch q).2| = (1 - |q.2|)⁻¹ := by
  have h : 0 < 1 - |q.2| := sub_pos.2 hq
  rw [stretch, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h)]
  field_simp
  ring

theorem squeeze_stretch {q : ℂ × ℝ} (hq : |q.2| < 1) : squeeze (stretch q) = q := by
  rw [squeeze, one_add_abs_stretch hq, stretch, inv_inv, smul_inv_smul₀ (sub_pos.2 hq).ne']

/-- Squeezing shrinks the distance of two points near the axis the more, the higher they are. -/
theorem norm_squeeze_sub_le {p p' : ℂ × ℝ} {C : ℝ} (h : ‖p' - p‖ ≤ C) (hp : ‖p.1‖ ≤ 1) :
    ‖squeeze p' - squeeze p‖ ≤ (C + C * (1 + C)) * (1 + |p.2|)⁻¹ := by
  have hC := (norm_nonneg _).trans h
  have h1 : 0 < 1 + |p.2| := by positivity
  have h1' : 0 < 1 + |p'.2| := by positivity
  have e : squeeze p' - squeeze p =
      (1 + |p.2|)⁻¹ • (p' - p) + ((1 + |p'.2|)⁻¹ - (1 + |p.2|)⁻¹) • p' := by
    rw [squeeze, squeeze]
    module
  have hd : |(1 + |p'.2|)⁻¹ - (1 + |p.2|)⁻¹| ≤ C * ((1 + |p.2|)⁻¹ * (1 + |p'.2|)⁻¹) := by
    have h2 : (1 + |p'.2|)⁻¹ - (1 + |p.2|)⁻¹ =
        (|p.2| - |p'.2|) * ((1 + |p.2|)⁻¹ * (1 + |p'.2|)⁻¹) := by
      field_simp
      ring
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < (1 + |p.2|)⁻¹ * (1 + |p'.2|)⁻¹)]
    gcongr
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm]
    exact (norm_snd_le (p' - p)).trans h
  have hn : ‖p'‖ ≤ (1 + C) * (1 + |p'.2|) := by
    refine max_le ?_ ?_
    · have h3 : ‖p'.1‖ ≤ ‖p.1‖ + C :=
        (norm_le_norm_add_norm_sub' _ _).trans (by gcongr; exact (norm_fst_le (p' - p)).trans h)
      nlinarith [abs_nonneg p'.2]
    · rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg p'.2]
  calc ‖squeeze p' - squeeze p‖
      ≤ (1 + |p.2|)⁻¹ * C + C * ((1 + |p.2|)⁻¹ * (1 + |p'.2|)⁻¹) * ((1 + C) * (1 + |p'.2|)) := by
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
        · rw [norm_smul, Real.norm_eq_abs]
          gcongr
    _ = (C + C * (1 + C)) * (1 + |p.2|)⁻¹ := by
        field_simp

/-- A map of space read in the slab of height one, extended by the identity. -/
def inSlab (G : ℂ × ℝ → ℂ × ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  if |q.2| < 1 then squeeze (G (stretch q)) else q

theorem inSlab_squeeze (G : ℂ × ℝ → ℂ × ℝ) (p : ℂ × ℝ) : inSlab G (squeeze p) = squeeze (G p) := by
  have h : |(squeeze p).2| < 1 := by
    have := one_sub_abs_squeeze p
    have h' : 0 < (1 + |p.2|)⁻¹ := by positivity
    linarith
  rw [inSlab, if_pos h, stretch_squeeze]

theorem inSlab_inSlab (G G' : ℂ × ℝ → ℂ × ℝ) (h : ∀ p, G' (G p) = p) (q : ℂ × ℝ) :
    inSlab G' (inSlab G q) = q := by
  by_cases hq : |q.2| < 1
  · rw [← squeeze_stretch hq, inSlab_squeeze, inSlab_squeeze, h]
  · rw [inSlab, inSlab, if_neg hq, if_neg hq]

theorem continuous_inSlab {G : ℂ × ℝ → ℂ × ℝ} (hc : Continuous G) {C : ℝ}
    (hG : ∀ p, 1 ≤ ‖p.1‖ → G p = p) (hC : ∀ p, ‖G p - p‖ ≤ C) : Continuous (inSlab G) := by
  have hC₀ := (norm_nonneg _).trans (hC 0)
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  by_cases hq : |q₀.2| < 1
  · have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 q₀, |q.2| < 1 :=
      (continuous_abs.comp continuous_snd).continuousAt.eventually_lt_const hq
    refine ContinuousAt.congr (f := fun q => squeeze (G (stretch q))) ?_
      (h1.mono fun q h => (if_pos h).symm)
    have h2 : Continuous squeeze := ((by fun_prop : Continuous fun p : ℂ × ℝ => 1 + |p.2|).inv₀
      fun p => by positivity).smul continuous_id
    have h3 : ContinuousAt stretch q₀ := ((by fun_prop : Continuous fun q : ℂ × ℝ =>
      1 - |q.2|).continuousAt.inv₀ (sub_pos.2 hq).ne').smul continuousAt_id
    exact (h2.comp hc).continuousAt.comp h3
  · have hb (q : ℂ × ℝ) : dist q (inSlab G q) ≤ (C + C * (1 + C)) * max (1 - |q.2|) 0 := by
      by_cases h : |q.2| < 1
      · obtain ⟨p, rfl⟩ : ∃ p, squeeze p = q := ⟨_, squeeze_stretch h⟩
        rw [inSlab_squeeze, one_sub_abs_squeeze, max_eq_left (by positivity)]
        rcases le_total 1 ‖p.1‖ with hp | hp
        · rw [hG p hp, dist_self]
          positivity
        · rw [dist_comm, dist_eq_norm]
          exact norm_squeeze_sub_le (hC p) hp
      · rw [inSlab, if_neg h, dist_self]
        positivity
    have hl : Tendsto (fun q : ℂ × ℝ => (C + C * (1 + C)) * max (1 - |q.2|) 0) (𝓝 q₀) (𝓝 0) := by
      have : Continuous fun q : ℂ × ℝ => (C + C * (1 + C)) * max (1 - |q.2|) 0 := by fun_prop
      convert this.tendsto q₀
      rw [max_eq_right (sub_nonpos.2 (not_lt.1 hq)), mul_zero]
    have h0 : inSlab G q₀ = q₀ := if_neg hq
    rw [ContinuousAt, h0]
    exact tendsto_id.congr_dist (squeeze_zero (fun _ => dist_nonneg) hb hl)

/-- On a given slab squeezing is a homeomorphism of the whole space that keeps the rays. -/
theorem exists_homeomorph_eq_squeeze {N : ℝ} (hN : 0 ≤ N) : ∃ B : ℂ × ℝ ≃ₜ ℂ × ℝ,
    (∀ p, |p.2| ≤ N → B p = squeeze p) ∧ ∀ p, ∃ r : ℝ, B p = r • p := by
  have hκ : 0 < (1 + N)⁻¹ := by positivity
  have hm (x : ℝ) : 0 < max x (1 + N)⁻¹ := lt_max_of_lt_right hκ
  have h1 (p : ℂ × ℝ) : max (1 - |(max (1 + |p.2|)⁻¹ (1 + N)⁻¹ • p).2|) (1 + N)⁻¹ =
      max (1 + |p.2|)⁻¹ (1 + N)⁻¹ := by
    rw [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos (hm _)]
    rcases le_total |p.2| N with h | h
    · rw [max_eq_left (by gcongr : (1 + N)⁻¹ ≤ (1 + |p.2|)⁻¹)]
      have : 1 - (1 + |p.2|)⁻¹ * |p.2| = (1 + |p.2|)⁻¹ := by
        field_simp
        ring
      rw [this, max_eq_left (by gcongr)]
    · rw [max_eq_right (by gcongr : (1 + |p.2|)⁻¹ ≤ (1 + N)⁻¹), max_eq_right]
      have : 1 = (1 + N)⁻¹ * (1 + N) := by field_simp
      nlinarith
  have h2 (q : ℂ × ℝ) : max (1 + |((max (1 - |q.2|) (1 + N)⁻¹)⁻¹ • q).2|)⁻¹ (1 + N)⁻¹ =
      max (1 - |q.2|) (1 + N)⁻¹ := by
    rw [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (hm _))]
    rcases le_total (1 + N)⁻¹ (1 - |q.2|) with h | h
    · have h' := hκ.trans_le h
      rw [max_eq_left h]
      have : (1 + (1 - |q.2|)⁻¹ * |q.2|)⁻¹ = 1 - |q.2| := by
        field_simp
        ring
      rw [this, max_eq_left h]
    · have : (1 + N) * (1 - |q.2|) ≤ 1 := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))
      rw [max_eq_right h, inv_inv, max_eq_right]
      exact inv_anti₀ (by positivity) (by linarith)
  refine ⟨{ toFun := fun p => max (1 + |p.2|)⁻¹ (1 + N)⁻¹ • p
            invFun := fun q => (max (1 - |q.2|) (1 + N)⁻¹)⁻¹ • q
            left_inv := fun p => by
              simp only [h1]
              exact inv_smul_smul₀ (hm _).ne' p
            right_inv := fun q => by
              simp only [h2]
              exact smul_inv_smul₀ (hm _).ne' q
            continuous_toFun := (((by fun_prop : Continuous fun p : ℂ × ℝ => 1 + |p.2|).inv₀
              fun p => by positivity).max continuous_const).smul continuous_id
            continuous_invFun := (((by fun_prop : Continuous fun q : ℂ × ℝ => 1 - |q.2|).max
              continuous_const).inv₀ fun q => (hm _).ne').smul continuous_id },
    fun p hp => ?_, fun p => ⟨_, rfl⟩⟩
  exact congrArg (· • p) (max_eq_left (by gcongr : (1 + N)⁻¹ ≤ (1 + |p.2|)⁻¹))

/-- A homeomorphism of the infinite cylinder that is the identity from the radius one on and moves
points a bounded distance agrees on a given slab with one of compact support. -/
theorem exists_compactSupport_eqOn {H : ℂ × ℝ ≃ₜ ℂ × ℝ} {C : ℝ} (hH : ∀ p, 1 ≤ ‖p.1‖ → H p = p)
    (hC : ∀ p, ‖H p - p‖ ≤ C) (N : ℝ) :
    ∃ (Ω : ℂ × ℝ ≃ₜ ℂ × ℝ) (R : ℝ), (∀ p, R < ‖p‖ → Ω p = p) ∧
      (∀ p, |p.2| ≤ N → Ω p = H p) ∧
      ((∀ x, H (0, x) = (0, x)) → ∀ x, Ω (0, x) = (0, x)) := by
  have hC₀ := (norm_nonneg _).trans (hC 0)
  let S : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := inSlab H
      invFun := inSlab H.symm
      left_inv := inSlab_inSlab _ _ H.symm_apply_apply
      right_inv := inSlab_inSlab _ _ H.apply_symm_apply
      continuous_toFun := continuous_inSlab H.continuous hH hC
      continuous_invFun := continuous_inSlab H.symm.continuous
        (fun p hp => H.symm_apply_eq.2 (hH p hp).symm) fun p => by
          simpa [norm_sub_rev] using hC (H.symm p) }
  obtain ⟨B, hB, hBr⟩ := exists_homeomorph_eq_squeeze (N := |N| + C) (by positivity)
  obtain ⟨R, hR⟩ := (B.isCompact_preimage.2
    (isCompact_closedBall (0 : ℂ × ℝ) 1)).isBounded.exists_norm_le
  have hS (p : ℂ × ℝ) (hp : 1 < ‖p‖) : S p = p := by
    change inSlab H p = p
    by_cases h : |p.2| < 1
    · have h1 : 1 ≤ ‖p.1‖ := (lt_max_iff.1 hp).elim le_of_lt fun h' => absurd h' (not_lt.2 h.le)
      have h2 : 1 ≤ ‖(stretch p).1‖ := by
        have h3 : 0 < 1 - |p.2| := sub_pos.2 h
        rw [stretch, Prod.smul_fst, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ h3).2 (by linarith [abs_nonneg p.2])) h1
      rw [inSlab, if_pos h, hH _ h2, squeeze_stretch h]
    · exact if_neg h
  refine ⟨B.trans (S.trans B.symm), R, fun p hp => ?_, fun p hp => ?_, fun h x => ?_⟩
  · refine B.symm_apply_eq.2 (hS _ (not_le.1 fun h => ?_))
    exact not_le.2 hp (hR p (mem_closedBall_zero_iff.2 h))
  · refine B.symm_apply_eq.2 ?_
    have h1 : |(H p - p).2| ≤ C := (norm_snd_le _).trans (hC p)
    have h2 := abs_add_le p.2 ((H p - p).2)
    rw [Prod.snd_sub, add_sub_cancel] at h2
    rw [Prod.snd_sub] at h1
    have h3 := hp.trans (le_abs_self N)
    change inSlab H (B p) = B (H p)
    rw [hB p (by linarith), hB (H p) (by linarith), inSlab_squeeze]
  · refine B.symm_apply_eq.2 ?_
    obtain ⟨r, e⟩ := hBr (0, x)
    change inSlab H (B (0, x)) = B (0, x)
    by_cases h' : |(B (0, x)).2| < 1
    · have h1 : stretch (B (0, x)) = (0, (stretch (B (0, x))).2) :=
        Prod.ext (by simp [stretch, e]) rfl
      rw [inSlab, if_pos h', h1, h, ← h1, squeeze_stretch h']
    · exact if_neg h'

end Manifold3.AxisGerm

end
