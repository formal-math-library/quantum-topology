import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.TubeCut
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapNonseparating

/-!
# The surface of a cut side

Cutting a regular side along a meridian disc turns its edge into that edge cut along the rim and
capped at two points: the cut surface stretches, in the chart, onto the two caps less their
centres. So the new edge is connected when the rim does not separate, the new side is again a
regular side, and four times as many homomorphisms to `ℤ/2` live on the old edge.

## Main results

* `Canon.Chartwise.IsHandleCut.isConnected_zeros_diff`
* `Canon.Chartwise.IsHandleCut.isRegularSide`
* `Canon.Chartwise.IsHandleCut.four_mul_homTwoCard_le`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The part of the cylinder's equation that the cut takes away. -/
private def drop (τ s : ℝ) : ℝ :=
  2 * Real.exp 1 * expNegInvGlue (1 - (s / τ) ^ 2)

omit [T2Space N] in
private theorem handleModel_eq (τ : ℝ) (p : ℂ × ℝ) :
    handleModel τ p = 1 - ‖p.1‖ ^ 2 - drop τ p.2 := rfl

private theorem drop_abs (τ s : ℝ) : drop τ |s| = drop τ s := by
  rw [drop, drop, div_pow, div_pow, sq_abs]

private theorem drop_nonneg (τ s : ℝ) : 0 ≤ drop τ s :=
  mul_nonneg (by positivity) (expNegInvGlue.nonneg _)

private theorem drop_of_le {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : τ ≤ |s|) : drop τ s = 0 := by
  have h := handleModel_of_le hτ (p := ((0 : ℂ), s)) hs
  rw [handleModel_eq] at h
  linarith

private theorem drop_lt {τ : ℝ} (hτ : 0 < τ) {a b : ℝ} (hab : |a| < |b|) (ha : |a| < τ) :
    drop τ b < drop τ a := by
  have h1 : (a / τ) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    exact sq_lt_sq.2 (by rwa [abs_of_pos hτ])
  have h2 : 1 - (b / τ) ^ 2 < 1 - (a / τ) ^ 2 := by
    rw [sub_lt_sub_iff_left, div_pow, div_pow]
    exact div_lt_div_of_pos_right (sq_lt_sq.2 hab) (by positivity)
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  by_cases h3 : 1 - (b / τ) ^ 2 ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h3]
    exact expNegInvGlue.pos_of_pos (by linarith)
  · exact DehnLemma.strictMonoOn_expNegInvGlue (le_of_lt (not_le.1 h3))
      (show (0 : ℝ) ≤ 1 - (a / τ) ^ 2 by linarith) h2

private theorem continuous_drop (τ : ℝ) : Continuous (drop τ) :=
  continuous_const.mul ((expNegInvGlue.contDiff (n := 0)).continuous.comp
    (continuous_const.sub ((continuous_id.div_const τ).pow 2)))

/-- The height of the centres of the two caps. -/
private theorem exists_centre {τ : ℝ} (hτ : 0 < τ) :
    ∃ σ ∈ Ioo 0 τ, drop τ σ = 1 ∧ ∀ s, (σ < |s| ↔ drop τ s < 1) ∧ (|s| = σ ↔ drop τ s = 1) := by
  have h0 : drop τ 0 = 2 := by
    have := handleModel_neg (τ := τ) (0 : ℂ)
    simp [drop, expNegInvGlue, mul_assoc, ← Real.exp_add]
  have hτ0 := drop_of_le hτ (abs_of_pos hτ).ge
  have hc := continuous_drop τ
  obtain ⟨σ, hσ, hσ1⟩ := intermediate_value_Ioo' hτ.le hc.continuousOn
    (show (1 : ℝ) ∈ Ioo (drop τ τ) (drop τ 0) by rw [hτ0, h0]; norm_num)
  refine ⟨σ, hσ, hσ1, fun s => ?_⟩
  have habs : |σ| = σ := abs_of_pos hσ.1
  rcases lt_trichotomy |s| σ with hs | hs | hs
  · have := drop_lt hτ (hs.trans_eq habs.symm) (hs.trans hσ.2)
    rw [hσ1] at this
    exact ⟨iff_of_false hs.not_gt this.not_gt, iff_of_false hs.ne this.ne'⟩
  · have : drop τ s = 1 := by rw [← drop_abs, hs, hσ1]
    exact ⟨iff_of_false hs.not_gt this.not_lt, iff_of_true hs this⟩
  · have := drop_lt hτ (habs.trans_lt hs) (habs.trans_lt hσ.2)
    rw [hσ1] at this
    exact ⟨iff_of_true hs this, iff_of_false hs.ne' this.ne⟩

/-- Stretching the cylinder less the unit circle onto the caps less their centres. -/
private def push (τ σ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  let z := p.2 / |p.2| * max |p.2| (σ + |p.2| * (τ - σ) / τ)
  (Real.sqrt (1 - drop τ z) • p.1, z)

/-- The inverse of the stretching. -/
private def pull (τ σ : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (‖p.1‖⁻¹ • p.1, p.2 / |p.2| * min |p.2| ((|p.2| - σ) * τ / (τ - σ)))

section Stretch

variable {τ σ : ℝ} (hσ0 : 0 < σ) (hστ : σ < τ)
include hσ0 hστ

private theorem max_stretch (s : ℝ) :
    (s ≤ τ → max s (σ + s * (τ - σ) / τ) = σ + s * (τ - σ) / τ) ∧
      (τ ≤ s → max s (σ + s * (τ - σ) / τ) = s) := by
  have hτ : 0 < τ := hσ0.trans hστ
  have key : σ + s * (τ - σ) / τ - s = σ * (τ - s) / τ := by field_simp; ring
  refine ⟨fun h => max_eq_right ?_, fun h => max_eq_left ?_⟩
  · have : 0 ≤ σ * (τ - s) / τ := by have := sub_nonneg.2 h; positivity
    linarith
  · have : σ * (τ - s) / τ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ0.le (sub_nonpos.2 h)) hτ.le
    linarith

private theorem min_stretch {s : ℝ} (hs : σ < s) :
    0 < min s ((s - σ) * τ / (τ - σ)) ∧
      max (min s ((s - σ) * τ / (τ - σ))) (σ + min s ((s - σ) * τ / (τ - σ)) * (τ - σ) / τ) = s ∧
      (τ ≤ s → min s ((s - σ) * τ / (τ - σ)) = s) := by
  have hτ : 0 < τ := hσ0.trans hστ
  have hd : 0 < τ - σ := sub_pos.2 hστ
  have key : (s - σ) * τ / (τ - σ) - s = σ * (s - τ) / (τ - σ) := by field_simp; ring
  have hbig : τ ≤ s → min s ((s - σ) * τ / (τ - σ)) = s := fun h => min_eq_left (by
    have : 0 ≤ σ * (s - τ) / (τ - σ) := by have := sub_nonneg.2 h; positivity
    linarith)
  refine ⟨lt_min (hσ0.trans hs) (div_pos (mul_pos (sub_pos.2 hs) hτ) hd), ?_, hbig⟩
  rcases le_total τ s with h | h
  · rw [hbig h, (max_stretch hσ0 hστ s).2 h]
  · have : σ * (s - τ) / (τ - σ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hσ0.le (sub_nonpos.2 h)) hd.le
    rw [min_eq_right (by linarith), (max_stretch hσ0 hστ _).1 (by linarith)]
    field_simp
    ring

end Stretch

private theorem sign_mul_abs {z : ℝ} (hz : z ≠ 0) : z / |z| * |z| = z :=
  div_mul_cancel₀ z (abs_ne_zero.2 hz)

private theorem abs_sign_mul {z r : ℝ} (hz : z ≠ 0) (hr : 0 < r) :
    |z / |z| * r| = r ∧ z / |z| * r / |z / |z| * r| = z / |z| := by
  have h1 : |z / |z| * r| = r := by
    rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hz), one_mul, abs_of_pos hr]
  exact ⟨h1, by rw [h1, mul_div_assoc, div_self hr.ne', mul_one]⟩

namespace IsHandleCut

variable {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The cut edge lies in the old edge and the slab. -/
theorem zeros_subset (hc : IsHandleCut h e τ h₁) :
    {x | h₁ x = 0} ⊆ {x | h x = 0} ∪ e '' slab τ := fun x hx => by
  by_cases hs : x ∈ e '' slab τ
  exacts [.inr hs, .inl ((hc.eq_zero_iff x hs).1 hx)]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The cut edge is compact. -/
theorem isCompact_zeros (hc : IsHandleCut h e τ h₁) (hz : IsCompact {x | h x = 0}) :
    IsCompact {x | h₁ x = 0} :=
  (hz.union ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset))
    ).of_isClosed_subset (isClosed_eq hc.contMDiff.continuous continuous_const) hc.zeros_subset

omit [IsManifold (𝓡 3) ∞ N] in
/-- The new edge is the old one cut along the rim and capped at two points. -/
theorem exists_cutCap (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e) :
    ∃ (c : C(Circle × ℝ, {x // h x = 0})) (hco : IsOpenEmbedding c)
      (j : C(Collar.rest c, {x // h₁ x = 0})) (p q : {x // h₁ x = 0}),
      IsOpenEmbedding j ∧ p ≠ q ∧ range j = {p, q}ᶜ ∧
      Tendsto (fun z => j (Collar.side hco (J := Ioi 0) (by simp) z)) (towardWall (Ioi 0)) (𝓝 p) ∧
      Tendsto (fun z => j (Collar.side hco (J := Iio 0) (by simp) z)) (towardWall (Iio 0)) (𝓝 q) ∧
      (∀ x : {x // h x = 0}, x ∈ Collar.rest c ↔
        (x : N) ∉ (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) ∧
      (p : N) ∈ e '' slab τ ∧ (q : N) ∈ e '' slab τ ∧
      ∀ x : Collar.rest c, (x.1 : N) ∈ e '' slab τ ∧ (j x : N) ∈ e '' slab τ ∨
        (x.1 : N) ∉ e '' slab τ ∧ (j x : N) = x.1 := by
  classical
  have hτ := hc.pos
  obtain ⟨σ, ⟨hσ0, hστ⟩, hσ1, hσs⟩ := exists_centre hτ
  have hslab : ∀ {p : ℂ × ℝ}, ‖p.1‖ ≤ 1 → |p.2| ≤ τ → p ∈ slab τ := fun {p} h1 h2 =>
    ⟨mem_closedBall_zero_iff.2 (by linarith), abs_le.1 h2⟩
  -- zeros of the old and the new function in the chart
  have hold : ∀ p ∈ e.source, p ∉ slab τ → ‖p.1‖ = 1 → τ < |p.2| := fun p _ hp h1 =>
    not_le.1 fun h2 => hp (hslab h1.le h2)
  have hnew : ∀ p ∈ e.source, h₁ (e p) = 0 → ‖p.1‖ ^ 2 = 1 - drop τ p.2 := fun p hp h0 => by
    have := (hc.eq_zero_iff_chart p hp).1 h0
    rw [handleModel_eq] at this
    linarith
  have hnewne : ∀ p ∈ e.source, h₁ (e p) = 0 → p.1 ≠ 0 → σ < |p.2| := fun p hp h0 hne =>
    (hσs p.2).1.2 (by nlinarith [hnew p hp h0, norm_pos_iff.2 hne])
  -- the stretching and its inverse in the chart
  have hpush : ∀ p ∈ e.source, ‖p.1‖ = 1 → p.2 ≠ 0 →
      push τ σ p ∈ e.source ∧ h₁ (e (push τ σ p)) = 0 ∧ (push τ σ p).1 ≠ 0 ∧
      pull τ σ (push τ σ p) = p ∧ (τ ≤ |p.2| → push τ σ p = p) ∧
      (p ∈ slab τ → push τ σ p ∈ slab τ) := by
    intro p hp h1 h2
    set r := max |p.2| (σ + |p.2| * (τ - σ) / τ)
    have ha : 0 < |p.2| := abs_pos.2 h2
    have hσr : σ < r := lt_of_lt_of_le (lt_add_of_pos_right _
      (div_pos (mul_pos ha (sub_pos.2 hστ)) hτ)) (le_max_right _ _)
    obtain ⟨hr, hrs⟩ := abs_sign_mul h2 (hσ0.trans hσr)
    have hpu : push τ σ p = (Real.sqrt (1 - drop τ (p.2 / |p.2| * r)) • p.1, p.2 / |p.2| * r) := rfl
    have hD : drop τ (p.2 / |p.2| * r) < 1 := (hσs _).1.1 (hr.symm ▸ hσr)
    have hn : ‖(push τ σ p).1‖ = Real.sqrt (1 - drop τ (p.2 / |p.2| * r)) := by
      rw [hpu, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), h1, mul_one]
    have hid : τ ≤ |p.2| → push τ σ p = p := fun hle => by
      have e1 : r = |p.2| := (max_stretch hσ0 hστ _).2 hle
      rw [hpu, e1, sign_mul_abs h2, drop_of_le hτ hle, sub_zero, Real.sqrt_one, one_smul]
    have hsl : |p.2| ≤ τ → push τ σ p ∈ slab τ := fun hle => by
      refine hslab ?_ ?_
      · rw [hn]
        exact Real.sqrt_le_one.2 (by linarith [drop_nonneg τ (p.2 / |p.2| * r)])
      · change |p.2 / (|p.2|) * r| ≤ τ
        rw [hr, show r = σ + |p.2| * (τ - σ) / τ from (max_stretch hσ0 hστ _).1 hle,
          mul_div_assoc, ← le_sub_iff_add_le', ← mul_div_assoc, div_le_iff₀ hτ]
        nlinarith
    have hps : push τ σ p ∈ e.source := by
      rcases le_total |p.2| τ with hle | hle
      exacts [hc.slab_subset (hsl hle), (hid hle).symm ▸ hp]
    refine ⟨hps, ?_, ?_, ?_, hid, fun hs => hsl (abs_le.2 hs.2)⟩
    · rw [hc.eq_zero_iff_chart _ hps, handleModel_eq, hn, Real.sq_sqrt (by linarith)]
      change 1 - (1 - drop τ (p.2 / |p.2| * r)) - drop τ (p.2 / |p.2| * r) = 0
      ring
    · rw [← norm_ne_zero_iff, hn]
      exact (Real.sqrt_pos.2 (by linarith)).ne'
    · refine Prod.ext ?_ ?_
      · change ‖(push τ σ p).1‖⁻¹ • (push τ σ p).1 = p.1
        rw [hn, hpu, inv_smul_smul₀ (Real.sqrt_pos.2 (by linarith)).ne']
      · change p.2 / (|p.2|) * r / |p.2 / (|p.2|) * r| *
          min |p.2 / (|p.2|) * r| ((|p.2 / (|p.2|) * r| - σ) * τ / (τ - σ)) = p.2
        rw [hrs, hr]
        conv_rhs => rw [← sign_mul_abs h2]
        congr 1
        rcases le_total |p.2| τ with hle | hle
        · have e1 : r = σ + |p.2| * (τ - σ) / τ := (max_stretch hσ0 hστ _).1 hle
          have e2 : (r - σ) * τ / (τ - σ) = |p.2| := by
            rw [e1]
            field_simp [hτ.ne', (sub_pos.2 hστ).ne']
            ring
          rw [e2, min_eq_right (le_max_left _ _)]
        · have e1 : r = |p.2| := (max_stretch hσ0 hστ _).2 hle
          rw [e1]
          exact (min_stretch hσ0 hστ (by rwa [e1] at hσr)).2.2 hle
  have hpull : ∀ p ∈ e.source, h₁ (e p) = 0 → p.1 ≠ 0 →
      pull τ σ p ∈ e.source ∧ h (e (pull τ σ p)) = 0 ∧ (pull τ σ p).2 ≠ 0 ∧
      push τ σ (pull τ σ p) = p ∧ (p ∉ slab τ → pull τ σ p = p) := by
    intro p hp h0 hne
    have hn2 := hnew p hp h0
    have hσp := hnewne p hp h0 hne
    have h2 : p.2 ≠ 0 := abs_pos.1 (hσ0.trans hσp)
    obtain ⟨hr0, hrmax, hrbig⟩ := min_stretch hσ0 hστ hσp
    set r := min |p.2| ((|p.2| - σ) * τ / (τ - σ))
    obtain ⟨hr, hrs⟩ := abs_sign_mul h2 hr0
    have hpu : pull τ σ p = (‖p.1‖⁻¹ • p.1, p.2 / |p.2| * r) := rfl
    have hn : ‖(pull τ σ p).1‖ = 1 := by
      rw [hpu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
    have hid : τ ≤ |p.2| → pull τ σ p = p := fun hle => by
      have h1 : ‖p.1‖ = 1 := by
        rw [drop_of_le hτ hle, sub_zero] at hn2
        nlinarith [norm_nonneg p.1]
      rw [hpu, hrbig hle, sign_mul_abs h2, h1, inv_one, one_smul]
    have hps : pull τ σ p ∈ e.source := by
      rcases le_total |p.2| τ with hle | hle
      · refine hc.slab_subset (hslab hn.le ?_)
        change |p.2 / (|p.2|) * r| ≤ τ
        rw [hr]
        exact (min_le_left _ _).trans hle
      · exact (hid hle).symm ▸ hp
    refine ⟨hps, (he.eq_zero_iff _ hps).2 hn, ?_, ?_, fun hs => hid ?_⟩
    · change p.2 / |p.2| * r ≠ 0
      exact mul_ne_zero (div_ne_zero h2 (abs_ne_zero.2 h2)) hr0.ne'
    · refine Prod.ext ?_ ?_
      · change Real.sqrt (1 - drop τ (p.2 / (|p.2|) * r / |p.2 / (|p.2|) * r| *
          max |p.2 / (|p.2|) * r| (σ + |p.2 / (|p.2|) * r| * (τ - σ) / τ))) •
            (‖p.1‖⁻¹ • p.1) = p.1
        rw [hrs, hr, hrmax, sign_mul_abs h2, ← hn2, Real.sqrt_sq (norm_nonneg _), smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]
      · change p.2 / (|p.2|) * r / |p.2 / (|p.2|) * r| *
          max |p.2 / (|p.2|) * r| (σ + |p.2 / (|p.2|) * r| * (τ - σ) / τ) = p.2
        rw [hrs, hr, hrmax, sign_mul_abs h2]
    · by_contra hlt
      refine hs (hslab ?_ (not_le.1 hlt).le)
      nlinarith [norm_nonneg p.1, drop_nonneg τ p.2]
  -- the centres
  have hcent : ∀ t : ℝ, |t| = σ → ((0 : ℂ), t) ∈ slab τ ∧ h₁ (e (0, t)) = 0 := fun t ht => by
    have hm : ((0 : ℂ), t) ∈ slab τ := hslab (by simp) (ht.trans_le hστ.le)
    refine ⟨hm, (hc.eq_zero_iff_chart _ (hc.slab_subset hm)).2 ?_⟩
    rw [handleModel_eq, (hσs t).2.1 ht]
    simp
  let p : {x // h₁ x = 0} := ⟨e (0, σ), (hcent σ (abs_of_pos hσ0)).2⟩
  let q : {x // h₁ x = 0} := ⟨e (0, -σ), (hcent (-σ) (by rw [abs_neg, abs_of_pos hσ0])).2⟩
  have hsp := hc.slab_subset (hcent σ (abs_of_pos hσ0)).1
  have hsq := hc.slab_subset (hcent (-σ) (by rw [abs_neg, abs_of_pos hσ0])).1
  -- the collar
  have hband : ∀ z : Circle × ℝ, |τ * (z.2 / (1 + |z.2|))| < τ := fun z => by
    rw [abs_mul, abs_of_pos hτ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |z.2|)]
    exact mul_lt_of_lt_one_right hτ ((div_lt_one (by positivity)).2 (by linarith [abs_nonneg z.2]))
  let cp : Circle × ℝ → ℂ × ℝ := fun z => (z.1, τ * (z.2 / (1 + |z.2|)))
  have hcs : ∀ z, cp z ∈ e.source := fun z =>
    hc.slab_subset (hslab (Circle.norm_coe _).le (hband z).le)
  have hcpc : Continuous cp := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_const.mul (continuous_snd.div (by fun_prop) fun z => by positivity))
  let c : C(Circle × ℝ, {x // h x = 0}) :=
    ⟨fun z => ⟨e (cp z), (he.eq_zero_iff _ (hcs z)).2 (Circle.norm_coe _)⟩,
      (e.continuousOn.comp_continuous hcpc hcs).subtype_mk _⟩
  set O : Set N := e '' (e.source ∩ {p | |p.2| < τ})
  have hO : IsOpen O := e.isOpen_image_of_subset_source
    (e.open_source.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left
  have hrange : range c = Subtype.val ⁻¹' O := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨cp z, ⟨hcs z, hband z⟩, congrArg Subtype.val hz⟩
    · rintro ⟨w, ⟨hw, hwt⟩, rfl : e w = x⟩
      have h1 : w.1 ∈ Submonoid.unitSphere ℂ :=
        mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff w hw).1 hx)
      have hpos : 0 < τ - |w.2| := sub_pos.2 hwt
      refine ⟨(⟨w.1, h1⟩, w.2 / (τ - |w.2|)), Subtype.ext (congrArg e (Prod.ext rfl ?_))⟩
      change τ * (w.2 / (τ - |w.2|) / (1 + |w.2 / (τ - |w.2|)|)) = w.2
      rw [abs_div, abs_of_pos hpos]
      field_simp
      ring
  have hcinj : Injective c := fun z z' hzz => by
    have h1 := Prod.ext_iff.1 (e.injOn (hcs z) (hcs z') (congrArg Subtype.val hzz))
    refine Prod.ext (Subtype.ext h1.1) ?_
    have h2 : z.2 / (1 + |z.2|) = z'.2 / (1 + |z'.2|) := mul_left_cancel₀ hτ.ne' h1.2
    rcases le_or_gt 0 z.2 with ha | ha <;> rcases le_or_gt 0 z'.2 with hb | hb <;>
      simp only [abs_of_nonneg, abs_of_neg, ha, hb] at h2 <;>
      rw [div_eq_div_iff (by linarith) (by linarith)] at h2 <;> nlinarith
  have hco : IsOpenEmbedding c := by
    refine .of_continuous_injective_isOpenMap c.continuous hcinj fun U hU => ?_
    obtain ⟨U', hU', rfl⟩ := (IsInducing.subtypeVal.prodMap
      (IsInducing.id (X := ℝ))).isOpen_iff.1 hU
    set inv : {x // h x = 0} → ℂ × ℝ :=
      fun x => ((e.symm x.1).1, (e.symm x.1).2 / (τ - |(e.symm x.1).2|))
    have hcv : ∀ z, inv (c z) = ((z.1 : ℂ), z.2) := fun z => by
      change ((e.symm (e (cp z))).1, (e.symm (e (cp z))).2 / (τ - |(e.symm (e (cp z))).2|)) = _
      rw [e.left_inv (hcs z)]
      refine Prod.ext rfl ?_
      change τ * (z.2 / (1 + |z.2|)) / (τ - |τ * (z.2 / (1 + |z.2|))|) = z.2
      have h1 : (0 : ℝ) < 1 + |z.2| := by positivity
      rw [abs_mul, abs_of_pos hτ, abs_div, abs_of_pos h1]
      field_simp
      ring
    have hinv : ContinuousOn inv (range c) := by
      have h1 : ContinuousOn (fun x : {x // h x = 0} => e.symm x.1) (range c) :=
        e.continuousOn_symm.comp continuous_subtype_val.continuousOn
          fun x ⟨z, hz⟩ => hz ▸ e.map_source (hcs z)
      refine h1.fst.prodMk (h1.snd.div (continuousOn_const.sub h1.snd.abs) ?_)
      rintro _ ⟨z, rfl⟩
      change τ - |(e.symm (e (cp z))).2| ≠ 0
      rw [e.left_inv (hcs z)]
      exact (sub_pos.2 (hband z)).ne'
    convert hinv.isOpen_inter_preimage (hrange ▸ hO.preimage continuous_subtype_val) hU' using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨mem_range_self z, ?_⟩
      rw [mem_preimage, hcv]
      exact hz
    · rintro ⟨⟨z, rfl⟩, hz⟩
      rw [mem_preimage, hcv] at hz
      exact ⟨z, hz, rfl⟩
  -- the rim and the rest
  have hrest : ∀ x : {x // h x = 0}, x ∈ Collar.rest c ↔
      (x : N) ∉ (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1 :=
    fun x => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨⟨u, s⟩, ⟨-, rfl : s = 0⟩, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u),
        congrArg e (Prod.ext rfl (by simp [cp]))⟩
    · rintro ⟨w, hw, hwx⟩
      exact ⟨(⟨w, hw⟩, 0), ⟨mem_univ _, rfl⟩,
        Subtype.ext ((congrArg e
          (Prod.ext rfl (by simp [cp]) : cp (⟨w, hw⟩, 0) = (w, 0))).trans hwx)⟩
  have hz : ∀ x : {x // h x = 0}, x ∈ Collar.rest c → (x : N) ∈ e.target →
      e.symm x ∈ e.source ∧ ‖(e.symm x).1‖ = 1 ∧ (e.symm x).2 ≠ 0 := fun x hx hxt => by
    have h1 := (he.eq_zero_iff _ (e.map_target hxt)).1 (by rw [e.right_inv hxt]; exact x.2)
    refine ⟨e.map_target hxt, h1, fun h2 => (hrest x).1 hx
      ⟨(e.symm x).1, mem_sphere_zero_iff_norm.2 h1, ?_⟩⟩
    conv_rhs => rw [← e.right_inv hxt]
    exact congrArg e (Prod.ext rfl h2.symm)
  let f : N → N := fun x => if x ∈ e.target then e (push τ σ (e.symm x)) else x
  let g : N → N := fun y => if y ∈ e.target then e (pull τ σ (e.symm y)) else y
  have hf : ∀ x : {x // h x = 0}, x ∈ Collar.rest c →
      h₁ (f x) = 0 ∧ f x ≠ p ∧ f x ≠ q ∧ g (f x) = x ∧
      ((x : N) ∈ e '' slab τ ∧ f x ∈ e '' slab τ ∨ (x : N) ∉ e '' slab τ ∧ f x = x) := by
    intro x hx
    by_cases hxt : (x : N) ∈ e.target
    · obtain ⟨hs, h1, h2⟩ := hz x hx hxt
      obtain ⟨hps, h0, hne, hpp, hid, hsl⟩ := hpush _ hs h1 h2
      have hfx : f x = e (push τ σ (e.symm x)) := if_pos hxt
      refine ⟨hfx ▸ h0, fun hfp => hne ?_, fun hfq => hne ?_, ?_, ?_⟩
      · exact congrArg Prod.fst (e.injOn hps hsp (hfx.symm.trans hfp))
      · exact congrArg Prod.fst (e.injOn hps hsq (hfx.symm.trans hfq))
      · rw [hfx]
        change (if _ then _ else _) = _
        rw [if_pos (e.map_source hps), e.left_inv hps, hpp, e.right_inv hxt]
      · by_cases hsx : e.symm x ∈ slab τ
        · exact .inl ⟨⟨_, hsx, e.right_inv hxt⟩, hfx ▸ mem_image_of_mem e (hsl hsx)⟩
        · refine .inr ⟨fun ⟨w, hw, hwx⟩ => hsx ?_, ?_⟩
          · rw [← hwx, e.left_inv (hc.slab_subset hw)]
            exact hw
          · rw [hfx, hid (hold _ hs hsx h1).le, e.right_inv hxt]
    · have hns : (x : N) ∉ e '' slab τ := fun ⟨w, hw, hwx⟩ =>
        hxt (hwx ▸ e.map_source (hc.slab_subset hw))
      have hfx : f x = x := if_neg hxt
      refine ⟨?_, fun hfp => hxt ?_, fun hfq => hxt ?_, ?_, .inr ⟨hns, hfx⟩⟩
      · rw [hfx, hc.eq_zero_iff _ hns]
        exact x.2
      · exact (hfx.symm.trans hfp : (x : N) = p) ▸ e.map_source hsp
      · exact (hfx.symm.trans hfq : (x : N) = q) ▸ e.map_source hsq
      · rw [hfx]
        exact if_neg hxt
  have hne0 : ∀ y : {x // h₁ x = 0}, y ∈ ({p, q}ᶜ : Set _) → (y : N) ∈ e.target →
      (e.symm y).1 ≠ 0 := fun y hy hyt h0 => by
    have h1 := hnew _ (e.map_target hyt) (by rw [e.right_inv hyt]; exact y.2)
    rw [h0, norm_zero] at h1
    have h2 : |(e.symm y).2| = σ := (hσs _).2.2 (by linarith)
    refine hy ?_
    rcases (abs_eq hσ0.le).1 h2 with h3 | h3
    · exact .inl (Subtype.ext ((e.right_inv hyt).symm.trans (congrArg e (Prod.ext h0 h3))))
    · exact .inr (Subtype.ext ((e.right_inv hyt).symm.trans (congrArg e (Prod.ext h0 h3))))
  have hg : ∀ y : {x // h₁ x = 0}, y ∈ ({p, q}ᶜ : Set _) →
      h (g y) = 0 ∧ g y ∉ ((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) ∧ f (g y) = y := by
    intro y hy
    by_cases hyt : (y : N) ∈ e.target
    · obtain ⟨hps, h0, hne, hpp, -⟩ := hpull _ (e.map_target hyt)
        (by rw [e.right_inv hyt]; exact y.2) (hne0 y hy hyt)
      have hgy : g y = e (pull τ σ (e.symm y)) := if_pos hyt
      refine ⟨hgy ▸ h0, ?_, ?_⟩
      · rintro ⟨w, hw, hwy⟩
        exact hne (congrArg Prod.snd
          (e.injOn
            (hc.slab_subset (hslab (mem_sphere_zero_iff_norm.1 hw).le (by simpa using hτ.le)))
            hps (hwy.trans hgy))).symm
      · rw [hgy]
        change (if _ then _ else _) = _
        rw [if_pos (e.map_source hps), e.left_inv hps, hpp, e.right_inv hyt]
    · have hgy : g y = y := if_neg hyt
      have hns : (y : N) ∉ e '' slab τ := fun ⟨w, hw, hwx⟩ =>
        hyt (hwx ▸ e.map_source (hc.slab_subset hw))
      refine ⟨hgy.symm ▸ (hc.eq_zero_iff _ hns).1 y.2, fun ⟨w, hw, hwy⟩ => hyt ?_,
        hgy.symm ▸ if_neg hyt⟩
      exact (hwy.trans hgy) ▸ e.map_source (hc.slab_subset
        (hslab (mem_sphere_zero_iff_norm.1 hw).le (by simpa using hτ.le)))
  have hclosed : IsClosed (e '' slab τ) :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset)).isClosed
  have hfc : Continuous fun x : Collar.rest c => f x.1 := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hxt : (x.1 : N) ∈ e.target
    · obtain ⟨hs, h1, h2⟩ := hz x.1 x.2 hxt
      have hv : ContinuousAt (fun x : Collar.rest c => e.symm (x.1 : N)) x :=
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hxt)).comp
          (f := fun x : Collar.rest c => (x.1 : N)) (by fun_prop)
      have hp' : ContinuousAt (push τ σ) (e.symm x.1) := by
        have hz' : ContinuousAt (fun p : ℂ × ℝ => p.2 / |p.2| *
            max |p.2| (σ + |p.2| * (τ - σ) / τ)) (e.symm x.1) :=
          (continuousAt_snd.div continuousAt_snd.abs (abs_ne_zero.2 h2)).mul (by fun_prop)
        exact ContinuousAt.prodMk (((continuousAt_const.sub
          ((continuous_drop τ).continuousAt.comp hz')).sqrt).smul continuousAt_fst) hz'
      refine ((e.continuousAt (hpush _ hs h1 h2).1).comp
        (f := fun x : Collar.rest c => push τ σ (e.symm (x.1 : N))) 
        (hp'.comp (f := fun x : Collar.rest c => e.symm (x.1 : N)) hv)
        ).congr_of_eventuallyEq ?_
      filter_upwards [(e.open_target.preimage (by fun_prop :
        Continuous fun x : Collar.rest c => (x.1 : N))).mem_nhds hxt] with y hy
      exact if_pos hy
    · have hns : (x.1 : N) ∉ e '' slab τ := fun ⟨w, hw, hwx⟩ =>
        hxt (hwx ▸ e.map_source (hc.slab_subset hw))
      refine (show ContinuousAt (fun x : Collar.rest c => (x.1 : N)) x by fun_prop
        ).congr_of_eventuallyEq ?_
      filter_upwards [(hclosed.isOpen_compl.preimage (by fun_prop :
        Continuous fun x : Collar.rest c => (x.1 : N))).mem_nhds hns] with y hy
      exact ((hf y.1 y.2).2.2.2.2.resolve_left fun h' => hy h'.1).2
  have hgc : Continuous fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => g y.1 := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hyt : (y.1 : N) ∈ e.target
    · have hne := hne0 y.1 y.2 hyt
      have h0 : h₁ (e (e.symm y.1)) = 0 := by rw [e.right_inv hyt]; exact y.1.2
      have h2 : (e.symm y.1).2 ≠ 0 :=
        abs_pos.1 (hσ0.trans (hnewne _ (e.map_target hyt) h0 hne))
      have hv : ContinuousAt (fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => e.symm (y.1 : N)) y :=
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hyt)).comp
          (f := fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => (y.1 : N)) (by fun_prop)
      have hp' : ContinuousAt (pull τ σ) (e.symm y.1) :=
        ((continuousAt_fst.norm.inv₀ (norm_ne_zero_iff.2 hne)).smul continuousAt_fst).prodMk
          ((continuousAt_snd.div continuousAt_snd.abs (abs_ne_zero.2 h2)).mul (by fun_prop))
      refine ((e.continuousAt (hpull _ (e.map_target hyt) h0 hne).1).comp
        (f := fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => pull τ σ (e.symm (y.1 : N)))
        (hp'.comp (f := fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => e.symm (y.1 : N)) hv)
        ).congr_of_eventuallyEq ?_
      filter_upwards [(e.open_target.preimage (by fun_prop :
        Continuous fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => (y.1 : N))).mem_nhds hyt] with z hz
      exact if_pos hz
    · have hns : (y.1 : N) ∉ e '' slab τ := fun ⟨w, hw, hwx⟩ =>
        hyt (hwx ▸ e.map_source (hc.slab_subset hw))
      refine (show ContinuousAt (fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => (y.1 : N)) y by
        fun_prop).congr_of_eventuallyEq ?_
      filter_upwards [(hclosed.isOpen_compl.preimage (by fun_prop :
        Continuous fun y : ({p, q}ᶜ : Set {x // h₁ x = 0}) => (y.1 : N))).mem_nhds hns] with z hz
      change (if _ then _ else _) = _
      split_ifs with hzt
      · obtain ⟨-, -, -, -, hid⟩ := hpull _ (e.map_target hzt)
          (by rw [e.right_inv hzt]; exact z.1.2) (hne0 z.1 z.2 hzt)
        rw [hid fun h' => hz ⟨_, h', e.right_inv hzt⟩, e.right_inv hzt]
      · rfl
  have hfm : ∀ x : Collar.rest c,
      (⟨f x.1, (hf x.1 x.2).1⟩ : {x // h₁ x = 0}) ∈ ({p, q}ᶜ : Set {x // h₁ x = 0}) := by
    rintro x (h' | h')
    exacts [(hf x.1 x.2).2.1 (congrArg Subtype.val h'),
      (hf x.1 x.2).2.2.1 (congrArg Subtype.val h')]
  have hgm : ∀ y : ({p, q}ᶜ : Set {x // h₁ x = 0}),
      (⟨g y.1, (hg y.1 y.2).1⟩ : {x // h x = 0}) ∈ Collar.rest c :=
    fun y => (hrest _).2 (hg y.1 y.2).2.1
  let H : Collar.rest c ≃ₜ ({p, q}ᶜ : Set {x // h₁ x = 0}) :=
    { toFun := fun x => ⟨⟨f x.1, (hf x.1 x.2).1⟩, hfm x⟩
      invFun := fun y => ⟨⟨g y.1, (hg y.1 y.2).1⟩, hgm y⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (hf x.1 x.2).2.2.2.1)
      right_inv := fun y => Subtype.ext (Subtype.ext (hg y.1 y.2).2.2)
      continuous_toFun := (hfc.subtype_mk fun x => (hf x.1 x.2).1).subtype_mk hfm
      continuous_invFun := (hgc.subtype_mk fun y => (hg y.1 y.2).1).subtype_mk hgm }
  let j : C(Collar.rest c, {x // h₁ x = 0}) :=
    ⟨fun x => (H x).1, continuous_subtype_val.comp H.continuous⟩
  -- either side runs into its centre
  have htend : ∀ (J : Set ℝ) (hJ : (0 : ℝ) ∉ J) (t : ℝ), |t| = σ → (∀ s ∈ J, s / |s| = t / σ) →
      ∀ y : {x // h₁ x = 0}, (y : N) = e (0, t) →
      Tendsto (fun z => j (Collar.side hco hJ z)) (towardWall J) (𝓝 y) := by
    intro J hJ t ht hsign y hy
    refine tendsto_subtype_rng.2 ?_
    rw [hy]
    let G : ℝ → ℝ := fun s => t / σ * max |τ * (s / (1 + |s|))|
      (σ + |τ * (s / (1 + |s|))| * (τ - σ) / τ)
    have hG : Continuous G := continuous_const.mul (by
      have h1 : Continuous fun s : ℝ => τ * (s / (1 + |s|)) :=
        continuous_const.mul (continuous_id.div (by fun_prop) fun s => by positivity)
      fun_prop)
    have hG0 : G 0 = t := by simp [G, max_eq_right hσ0.le, hσ0.ne']
    have hpu : ∀ z : Circle × J,
        push τ σ (cp (z.1, z.2)) = (Real.sqrt (1 - drop τ (G z.2)) • (z.1 : ℂ), G z.2) :=
        fun z => by
      have hs0 : (z.2 : ℝ) ≠ 0 := fun h' => hJ (h' ▸ z.2.2)
      have e1 : τ * ((z.2 : ℝ) / (1 + |(z.2 : ℝ)|)) / |τ * ((z.2 : ℝ) / (1 + |(z.2 : ℝ)|))| =
          t / σ := by
        rw [abs_mul, abs_of_pos hτ, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |(z.2 : ℝ)|),
          mul_div_mul_left _ _ hτ.ne', div_div_div_cancel_right₀ (by positivity), hsign _ z.2.2]
      simp only [push, cp, G, e1]
    have hlim : Tendsto (fun z : Circle × J => push τ σ (cp (z.1, z.2))) (towardWall J)
        (𝓝 (0, t)) := by
      simp only [hpu]
      have h2 : Tendsto (fun z : Circle × J => G z.2) (towardWall J) (𝓝 t) :=
        ((hG.tendsto' 0 t hG0).comp tendsto_comap)
      refine Tendsto.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_) h2
      simp only [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h3 : Continuous fun s => Real.sqrt (1 - drop τ s) :=
        (continuous_const.sub (continuous_drop τ)).sqrt
      refine (h3.tendsto' t 0 ?_).comp h2
      rw [(hσs t).2.1 ht, sub_self, Real.sqrt_zero]
    refine ((e.continuousAt (hc.slab_subset (hcent t ht).1)).tendsto.comp hlim).congr fun z => ?_
    change e (push τ σ (cp (z.1, z.2))) = f (e (cp (z.1, z.2)))
    simp only [f, if_pos (e.map_source (hcs _)), e.left_inv (hcs _)]
  refine ⟨c, hco, j, p, q,
    (Set.toFinite {p, q}).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding,
    fun hpq => ?_, ?_, htend _ _ σ (abs_of_pos hσ0) (fun s hs => ?_) p rfl,
    htend _ _ (-σ) (by rw [abs_neg, abs_of_pos hσ0]) (fun s hs => ?_) q rfl, hrest,
    mem_image_of_mem e (hcent σ (abs_of_pos hσ0)).1,
    mem_image_of_mem e (hcent (-σ) (by rw [abs_neg, abs_of_pos hσ0])).1,
    fun x => (hf x.1 x.2).2.2.2.2⟩
  · have := congrArg Prod.snd (e.injOn hsp hsq (congrArg Subtype.val hpq))
    simp only at this
    linarith
  · exact (range_comp Subtype.val H).trans
      (by rw [H.surjective.range_eq, image_univ, Subtype.range_coe])
  · rw [abs_of_pos (show (0 : ℝ) < s from hs), div_self (ne_of_gt (show (0 : ℝ) < s from hs)),
      div_self hσ0.ne']
  · rw [abs_of_neg (show s < (0 : ℝ) from hs), div_neg,
      div_self (ne_of_lt (show s < (0 : ℝ) from hs)),
      neg_div, div_self hσ0.ne']

omit [IsManifold (𝓡 3) ∞ N] in
/-- The cut edge less a closed set off the slab is connected if the old edge less that set and
the rim is. -/
theorem isConnected_zeros_diff (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e) {Z : Set N}
    (hZ : IsClosed Z) (hZs : Disjoint Z (e '' slab τ))
    (hconn : IsConnected ({x | h x = 0} \ (((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) ∪ Z))) :
    IsConnected ({x | h₁ x = 0} \ Z) := by
  obtain ⟨c, hco, j, p, q, -, -, hr, hp, hq, hrest, hps, hqs, hj⟩ := hc.exists_cutCap he
  set A : Set {x // h₁ x = 0} := Subtype.val ⁻¹' Zᶜ
  set R : Set (Collar.rest c) := {x | (x.1 : N) ∉ Z}
  have hR : IsConnected R := by
    have hval : IsInducing fun x : Collar.rest c => (x.1 : N) :=
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
    refine ⟨?_, hval.isPreconnected_image.1 ?_⟩
    · obtain ⟨y, hy, hyn⟩ := hconn.nonempty
      exact ⟨⟨⟨y, hy⟩, (hrest _).2 fun h' => hyn (.inl h')⟩, fun h' => hyn (.inr h')⟩
    · rw [show (fun x : Collar.rest c => (x.1 : N)) '' R =
          {x | h x = 0} \ (((fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1) ∪ Z) by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.1.2, fun h' => h'.elim ((hrest _).1 x.2) hx⟩
        · rintro ⟨hy, hyn⟩
          exact ⟨⟨⟨y, hy⟩, (hrest _).2 fun h' => hyn (.inl h')⟩, fun h' => hyn (.inr h'), rfl⟩]
      exact hconn.isPreconnected
  have hZ' : ∀ x : Collar.rest c, (x.1 : N) ∉ Z ↔ (j x : N) ∉ Z := fun x => by
    rcases hj x with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact iff_of_true (disjoint_right.1 hZs h1) (disjoint_right.1 hZs h2)
    · rw [h2]
  have himg : j '' R ⊆ A := image_subset_iff.2 fun x hx => (hZ' x).1 hx
  -- the centres are limits of points of the band, which lie off the set
  have hlim : ∀ (J : Set ℝ) (hJ : (0 : ℝ) ∉ J), (towardWall J).NeBot → ∀ r : {x // h₁ x = 0},
      (r : N) ∉ Z → IsClosed Z →
      Tendsto (fun z => j (Collar.side hco hJ z)) (towardWall J) (𝓝 r) → r ∈ closure (j '' R) :=
    fun J hJ hne r hrZ hZ hr' => mem_closure_of_tendsto hr'
      ((hr'.eventually ((hZ.isOpen_compl.preimage continuous_subtype_val).mem_nhds hrZ)).mono
        fun z hz => mem_image_of_mem j ((hZ' _).2 hz))
  have hsub : A ⊆ closure (j '' R) := fun y hy => by
    by_cases hyr : y ∈ range j
    · obtain ⟨x, rfl⟩ := hyr
      exact subset_closure (mem_image_of_mem j ((hZ' x).2 hy))
    · rw [hr, mem_compl_iff, not_not] at hyr
      have hne : ∀ {J : Set ℝ}, (0 : ℝ) ∈ closure J → (towardWall J).NeBot := fun {J} h0 => by
        refine comap_neBot fun t ht => ?_
        obtain ⟨s, hs, hsJ⟩ := mem_closure_iff_nhds.1 h0 t ht
        exact ⟨(1, ⟨s, hsJ⟩), hs⟩
      rcases hyr with h' | h' <;> rw [h'] at hy ⊢
      · exact hlim _ _ (hne (by simp [closure_Ioi])) p hy hZ hp
      · exact hlim _ _ (hne (by simp [closure_Iio])) q hy hZ hq
  have hA : IsConnected A := (hR.image j j.continuous.continuousOn).subset_closure himg hsub
  have := hA.image Subtype.val continuous_subtype_val.continuousOn
  rwa [show Subtype.val '' A = {x | h₁ x = 0} \ Z by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨x.2, hx⟩, fun ⟨h0, hy⟩ => ⟨⟨y, h0⟩, hy, rfl⟩⟩] at this

omit [IsManifold (𝓡 3) ∞ N] in
/-- If the rim does not separate, the cut edge is connected. -/
theorem isConnected_zeros (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hconn : IsConnected ({x | h x = 0} \ (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1)) :
    IsConnected {x | h₁ x = 0} := by
  simpa using hc.isConnected_zeros_diff he isClosed_empty (empty_disjoint _) (by simpa using hconn)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The cut side is a regular side. -/
theorem isRegularSide (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e) (hh : IsRegularSide h)
    (hconn : IsConnected ({x | h x = 0} \ (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1)) :
    IsRegularSide h₁ := by
  have hS := hc.isConnected_zeros he hconn
  have hcl₁ : IsClosed {x | 0 ≤ h₁ x} := isClosed_le continuous_const hc.contMDiff.continuous
  refine ⟨hc.contMDiff, hc.regular, ?_, hS, ?_⟩
  · exact hh.isCompact.of_isClosed_subset hcl₁ fun x hx => hc.nonneg_of_nonneg he hx
  refine ⟨hS.nonempty.mono fun x (hx : h₁ x = 0) => hx.ge, isPreconnected_closed_iff.2 ?_⟩
  rintro t t' ht ht' hcov ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
  by_contra hemp
  have hdis : ∀ x, 0 ≤ h₁ x → x ∈ t → x ∉ t' := fun x h0 h1 h2 => hemp ⟨x, h0, h1, h2⟩
  have key : ∀ t t' : Set N, IsClosed t → IsClosed t' → {x | 0 ≤ h₁ x} ⊆ t ∪ t' →
      (∀ x, 0 ≤ h₁ x → x ∈ t → x ∉ t') → {x | h₁ x = 0} ⊆ t → ∀ b, 0 ≤ h₁ b → b ∉ t' := by
    intro t t' ht ht' hcov hdis hSt b hb hbt
    have hA : {x | 0 ≤ h₁ x} ∩ t' = {x | 0 < h₁ x} ∩ tᶜ := by
      ext x
      refine ⟨fun ⟨h0, h2⟩ => ⟨(show 0 ≤ h₁ x from h0).lt_of_ne' fun he0 =>
        hdis x h0 (hSt he0) h2, fun h1 => hdis x h0 h1 h2⟩, fun ⟨h0, h1⟩ => ⟨le_of_lt (α := ℝ) h0,
        (hcov (le_of_lt (α := ℝ) h0)).resolve_left h1⟩⟩
    have hclop : IsClopen ({x | 0 ≤ h₁ x} ∩ t') :=
      ⟨hcl₁.inter ht', hA ▸ (isOpen_lt continuous_const hc.contMDiff.continuous).inter
        ht.isOpen_compl⟩
    have hsub := hh.isConnected.isPreconnected.subset_isClopen hclop
      ⟨b, (hc.pos_of_pos he (hA.subset ⟨hb, hbt⟩).1).le, hb, hbt⟩
    obtain ⟨y, hy⟩ := hh.isConnected_zeros.nonempty
    exact (hc.pos_of_pos he (hA.subset (hsub (show 0 ≤ h y from hy.ge))).1).ne' hy
  by_cases hSt : {x | h₁ x = 0} ⊆ t
  · exact key t t' ht ht' hcov hdis hSt b hb hbt
  · refine key t' t ht' ht (hcov.trans_eq (union_comm _ _)) (fun x h0 h1 h2 => hdis x h0 h2 h1) ?_
      a ha hat
    refine isPreconnected_iff_subset_of_disjoint_closed.1 hS.isPreconnected t t' ht ht'
      (fun x (hx : h₁ x = 0) => hcov hx.ge) ?_ |>.resolve_left hSt
    exact eq_empty_of_forall_notMem fun x ⟨hx, h1, h2⟩ => hdis x (show h₁ x = 0 from hx).ge h1 h2

/-- Four times as many homomorphisms to `ℤ/2` live on the old edge. -/
theorem four_mul_homTwoCard_le (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hh : IsRegularSide h)
    (hconn : IsConnected ({x | h x = 0} \ (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1)) :
    4 * homTwoCard {x // h₁ x = 0} ≤ homTwoCard {x // h x = 0} := by
  have hz : IsCompact {x | h x = 0} := hh.isCompact.of_isClosed_subset
    (isClosed_eq hh.contMDiff.continuous continuous_const) fun x (hx : h x = 0) => hx.ge
  have hz₁ := hc.isCompact_zeros hz
  have hX := isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hz
  have hY := isTopologicalManifoldWithBoundary_zeros hc.contMDiff hc.regular hz₁
  have hb := manifoldBoundary_zeros_eq_empty hc.contMDiff hc.regular
  obtain ⟨c, hco, j, p, q, hjo, hne, hr, hp, hq, -⟩ := hc.exists_cutCap he
  have hint : ∀ y : {x // h₁ x = 0}, y ∈ manifoldInterior 2 {x // h₁ x = 0} := fun y =>
    (compl_empty_iff.1 hb).symm ▸ mem_univ y
  have : CompactSpace {x // h x = 0} := isCompact_iff_compactSpace.1 hz
  have : LocallyPathConnectedSpace {x // h x = 0} := hX.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace {x // h₁ x = 0} := hY.locallyPathConnectedSpace
  have : ConnectedSpace {x // h x = 0} := Subtype.connectedSpace hh.isConnected_zeros
  have : ConnectedSpace {x // h₁ x = 0} :=
    Subtype.connectedSpace (hc.isConnected_zeros he hconn)
  have : PathConnectedSpace {x // h x = 0} := .of_locallyPathConnectedSpace
  have : PathConnectedSpace {x // h₁ x = 0} := .of_locallyPathConnectedSpace
  exact IsCutAndCap.four_mul_homTwoCard_le
    (⟨hjo, hne, hint p, hint q, hr, hp, hq⟩ : IsCutAndCap hco j p q) hX hY hb

end IsHandleCut

end Canon.Chartwise
