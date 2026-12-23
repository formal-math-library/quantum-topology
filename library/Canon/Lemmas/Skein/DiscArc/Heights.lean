/-
Vertical bands over arcs of the plane: the core and the heights.
-/
import Canon.Lemmas.Skein.DiscArc.Zone

/-!
# Vertical bands: the core and the heights

A planar band is *vertical* when its plane coordinates do not depend on the variable across the
band.  If moreover its core `t ↦ g (t, 0)` is injective, the band is the vertical band over an
embedded regular arc, with a height function which increases across the band; its heights can
then be replaced by the standard heights `σ t + ε s`.

## Main statements

* `Skein.DiscArc.IsPlanarBand.strictMonoOn_slice`, `Skein.DiscArc.IsPlanarBand.derivWithin_snd_pos`:
  the height of a vertical planar band increases across the band, with positive derivative.
* `Skein.DiscArc.IsPlanarBand.derivWithin_core_ne_zero`: the core of a vertical planar band is a
  regular curve.
* `Skein.DiscArc.isPlanarPath_heights`: the straight path from the heights of a vertical planar
  band over an embedded arc to the standard heights is a planar path.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set

noncomputable section

namespace Skein.DiscArc

variable {K : Set (EuclideanSpace ℝ (Fin 2))} {P Q : EuclideanSpace ℝ (Fin 2)}
  {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ → ℝ}

/-- The core of a planar band is smooth. -/
theorem IsPlanarBand.contDiffOn_core (hb : IsPlanarBand K P Q g z) :
    ContDiffOn ℝ ∞ (fun t => g (t, 0)) (Icc 0 1) :=
  hb.contDiffOn_fst.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t ht =>
    ⟨ht, by norm_num, by norm_num⟩

/-- The height of a vertical planar band increases strictly across the band. -/
theorem IsPlanarBand.strictMonoOn_slice (hb : IsPlanarBand K P Q g z)
    (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun s => z (t, s)) (Icc (-1) 1) := by
  have hcz := hb.contDiffOn_snd.continuousOn
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun s => z (t, s)) (Icc (-1) 1) := by
    intro t ht s hs s' hs' h
    have e := hb.injOn (t, s) ⟨ht, hs⟩ (t, s') ⟨ht, hs'⟩
      ((hvert (t, s) ⟨ht, hs⟩).trans (hvert (t, s') ⟨ht, hs'⟩).symm) h
    exact congrArg Prod.snd e
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the difference of the heights of the two edges is continuous and does not vanish
  have hd : ContinuousOn (fun t => z (t, 1) - z (t, -1)) (Icc 0 1) :=
    (hcz.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, h1⟩).sub
      (hcz.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => ⟨ht, hm1⟩)
  have hpos : 0 < z (t, 1) - z (t, -1) := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 : 0 < z (0, 1) - z (0, -1) :=
      sub_pos.2 (hb.strictMonoOn_start hm1 h1 (by norm_num))
    have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
    obtain ⟨t₀, ht₀, e⟩ := intermediate_value_Icc' ht.1 (hd.mono hsub) ⟨hneg, h0.le⟩
    have e' := hinj t₀ (hsub ht₀) h1 hm1 (sub_eq_zero.1 e)
    norm_num at e'
  have hc : ContinuousOn (fun s => z (t, s)) (Icc (-1) 1) :=
    hcz.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨ht, hs⟩
  exact hc.strictMonoOn_of_injOn_Icc (by norm_num) (by linarith) (hinj t ht)

/-- The derivative across the band of the height of a vertical planar band is positive. -/
theorem IsPlanarBand.derivWithin_snd_pos (hb : IsPlanarBand K P Q g z)
    (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0)) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    0 < derivWithin (fun s => z (p.1, s)) (Icc (-1) 1) p.2 := by
  refine lt_of_le_of_ne (hb.strictMonoOn_slice hvert hp.1).monotoneOn.derivWithin_nonneg
    fun h0 => ?_
  have hG : DifferentiableWithinAt ℝ g bandRect p :=
    hb.contDiffOn_fst.differentiableOn (by simp) p hp
  have hZ : DifferentiableWithinAt ℝ z bandRect p :=
    hb.contDiffOn_snd.differentiableOn (by simp) p hp
  have e1 : fderivWithin ℝ g bandRect p (0, 1) = 0 := by
    have hc : EqOn (fun s => g (p.1, s)) (fun _ => g (p.1, 0)) (Icc (-1) 1) := fun s hs =>
      hvert (p.1, s) ⟨hp.1, hs⟩
    rw [fderivWithin_bandRect_apply hp hG, derivWithin_congr hc (hc hp.2),
      derivWithin_fun_const]
    simp
  have e2 : fderivWithin ℝ z bandRect p (0, 1) = 0 := by
    rw [fderivWithin_bandRect_apply hp hZ, ← h0]
    simp
  have e := hb.immersion p hp (0, 1) e1 e2
  simp at e

/-- The derivative along the band of the plane coordinates of a vertical planar band is the
velocity of its core. -/
theorem IsPlanarBand.derivWithin_fst_eq (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0)) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    derivWithin (fun t => g (t, p.2)) (Icc 0 1) p.1 =
      derivWithin (fun t => g (t, 0)) (Icc 0 1) p.1 :=
  derivWithin_congr (fun t ht => hvert (t, p.2) ⟨ht, hp.2⟩) (hvert p hp)

/-- The core of a vertical planar band is a regular curve. -/
theorem IsPlanarBand.derivWithin_core_ne_zero (hb : IsPlanarBand K P Q g z)
    (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun t => g (t, 0)) (Icc 0 1) t ≠ 0 := by
  intro h0
  have hp : ((t, 0) : ℝ × ℝ) ∈ bandRect := ⟨ht, by norm_num, by norm_num⟩
  have hG : DifferentiableWithinAt ℝ g bandRect (t, 0) :=
    hb.contDiffOn_fst.differentiableOn (by simp) _ hp
  have hZ : DifferentiableWithinAt ℝ z bandRect (t, 0) :=
    hb.contDiffOn_snd.differentiableOn (by simp) _ hp
  have hpos := hb.derivWithin_snd_pos hvert hp
  have hc : EqOn (fun s => g (t, s)) (fun _ => g (t, 0)) (Icc (-1) 1) := fun s hs =>
    hvert (t, s) ⟨ht, hs⟩
  have e1 : fderivWithin ℝ g bandRect (t, 0)
      (derivWithin (fun s => z (t, s)) (Icc (-1) 1) 0,
        -derivWithin (fun t' => z (t', 0)) (Icc 0 1) t) = 0 := by
    rw [fderivWithin_bandRect_apply hp hG, h0, derivWithin_congr hc (hc hp.2),
      derivWithin_fun_const]
    simp
  have e2 : fderivWithin ℝ z bandRect (t, 0)
      (derivWithin (fun s => z (t, s)) (Icc (-1) 1) 0,
        -derivWithin (fun t' => z (t', 0)) (Icc 0 1) t) = 0 := by
    rw [fderivWithin_bandRect_apply hp hZ]
    simp only [smul_eq_mul]
    ring
  have e := hb.immersion _ hp _ e1 e2
  rw [Prod.mk_eq_zero] at e
  exact hpos.ne' e.1

/-- **The heights of a vertical band over an embedded arc can be made standard.**  The straight
path from the height function of the band to the heights `σ t + ε s` is a planar path, with the
same plane coordinates.  When the order of the heights of the two ends matters, the slope `σ`
has the sign of the difference of the heights of the ends. -/
theorem isPlanarPath_heights {ord : Prop} {σ ε : ℝ} (hb : IsPlanarBand K P Q g z)
    (hvert : ∀ p ∈ bandRect, g p = g (p.1, 0)) (hinj : InjOn (fun t => g (t, 0)) (Icc 0 1))
    (hε : 0 < ε) (hσ : 2 * ε < |σ|)
    (hord : ord → (∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, z (0, s) ≠ z (1, s')) ∧
      0 < σ * (z (1, 0) - z (0, 0))) :
    IsPlanarPath K P Q ord (fun _ => g)
      (fun u p => (1 - u) * z p + u * (σ * p.1 + ε * p.2)) := by
  have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ => σ * p.1 + ε * p.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  -- the heights of the path increase strictly across the band
  have hmono : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun s => (1 - u) * z (t, s) + u * (σ * t + ε * s)) (Icc (-1) 1) := by
    intro u hu t ht s hs s' hs' hss'
    have h1 := hb.strictMonoOn_slice hvert ht hs hs' hss'
    have h2 : 0 < ε * (s' - s) := mul_pos hε (sub_pos.2 hss')
    have h3 : 0 ≤ (1 - u) * (z (t, s') - z (t, s)) :=
      mul_nonneg (by linarith [hu.2]) (by linarith)
    have h4 : 0 ≤ u * (ε * (s' - s)) := mul_nonneg hu.1 h2.le
    change (1 - u) * z (t, s) + u * (σ * t + ε * s) < (1 - u) * z (t, s') + u * (σ * t + ε * s')
    rcases hu.2.eq_or_lt with rfl | hu1
    · nlinarith
    · have h5 : 0 < (1 - u) * (z (t, s') - z (t, s)) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
  refine ⟨hb.contDiffOn_fst.comp contDiff_snd.contDiffOn fun q hq => hq.2, ?_, fun u hu => ?_,
    fun ho u hu s hs s' hs' => ?_⟩
  · exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul
      (hb.contDiffOn_snd.comp contDiff_snd.contDiffOn fun q hq => hq.2)).add
      (contDiff_fst.mul (hlin.comp contDiff_snd)).contDiffOn
  · have hZu : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (1 - u) * z p + u * (σ * p.1 + ε * p.2))
        bandRect :=
      (contDiffOn_const.mul hb.contDiffOn_snd).add (contDiff_const.mul hlin).contDiffOn
    refine ⟨hb.contDiffOn_fst, hZu, fun p hp q hq h1 h2 => ?_, fun p hp v h1 h2 => ?_, hb.mem,
      hb.start, hb.finish, ?_, ?_⟩
    · obtain ⟨t, s⟩ := p
      obtain ⟨t', s'⟩ := q
      have e1 : t = t' := hinj hp.1 hq.1 ((hvert _ hp).symm.trans (h1.trans (hvert _ hq)))
      subst e1
      exact Prod.ext rfl ((hmono u hu t hp.1).injOn hp.2 hq.2 h2)
    · have hG : DifferentiableWithinAt ℝ g bandRect p :=
        hb.contDiffOn_fst.differentiableOn (by simp) p hp
      have hZ : DifferentiableWithinAt ℝ z bandRect p :=
        hb.contDiffOn_snd.differentiableOn (by simp) p hp
      have hc : EqOn (fun s => g (p.1, s)) (fun _ => g (p.1, 0)) (Icc (-1) 1) := fun s hs =>
        hvert (p.1, s) ⟨hp.1, hs⟩
      rw [fderivWithin_bandRect_apply hp hG, derivWithin_congr hc (hc hp.2),
        derivWithin_fun_const, IsPlanarBand.derivWithin_fst_eq hvert hp] at h1
      have hv1 : v.1 = 0 := by
        have h1' : v.1 • derivWithin (fun t => g (t, 0)) (Icc 0 1) p.1 = 0 := by
          simpa using h1
        exact (smul_eq_zero.1 h1').resolve_right (hb.derivWithin_core_ne_zero hvert hp.1)
      have hs : HasDerivWithinAt (fun s => (1 - u) * z (p.1, s) + u * (σ * p.1 + ε * s))
          ((1 - u) * fderivWithin ℝ z bandRect p (0, 1) + u * (ε * 1)) (Icc (-1) 1) p.2 :=
        ((hasDerivWithinAt_bandRect_snd hp hZ).const_mul (1 - u)).add
          ((((hasDerivAt_id p.2).const_mul ε).const_add (σ * p.1)).const_mul u).hasDerivWithinAt
      have hpos : 0 < (1 - u) * fderivWithin ℝ z bandRect p (0, 1) + u * (ε * 1) := by
        have h3 := hb.derivWithin_snd_pos hvert hp
        rw [(hasDerivWithinAt_bandRect_snd hp hZ).derivWithin
          (uniqueDiffOn_Icc (by norm_num) p.2 hp.2)] at h3
        rcases hu.2.eq_or_lt with rfl | hu1
        · simpa using hε
        · have h5 : 0 < (1 - u) * fderivWithin ℝ z bandRect p (0, 1) :=
            mul_pos (by linarith) h3
          have h6 : 0 ≤ u * (ε * 1) := mul_nonneg hu.1 (by linarith)
          linarith
      rw [fderivWithin_bandRect_apply hp (hZu.differentiableOn (by simp) p hp), hv1, zero_smul,
        zero_add, hs.derivWithin (uniqueDiffOn_Icc (by norm_num) p.2 hp.2), smul_eq_mul] at h2
      exact Prod.ext hv1 ((mul_eq_zero.1 h2).resolve_right hpos.ne')
    · exact hmono u hu 0 ⟨le_rfl, zero_le_one⟩
    · exact hmono u hu 1 ⟨zero_le_one, le_rfl⟩
  · obtain ⟨hne, hsign⟩ := hord ho
    have hcz := hb.contDiffOn_snd.continuousOn
    -- the difference of the heights of the two ends has the sign of the slope
    have hdiff : 0 < σ * (z (1, s') - z (0, s)) := by
      by_contra hneg
      rw [not_lt] at hneg
      have hτ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, τ * r ∈ Icc (-1 : ℝ) 1 := by
        intro τ hτ r hr
        constructor <;> nlinarith [hτ.1, hτ.2, hr.1, hr.2]
      have hf : ContinuousOn (fun τ : ℝ => σ * (z (1, τ * s') - z (0, τ * s))) (Icc 0 1) :=
        continuousOn_const.mul
          ((hcz.comp (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
            fun τ hτ' => ⟨⟨zero_le_one, le_rfl⟩, hτ τ hτ' s' hs'⟩).sub
          (hcz.comp (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
            fun τ hτ' => ⟨⟨le_rfl, zero_le_one⟩, hτ τ hτ' s hs⟩))
      obtain ⟨τ, hτ', e⟩ := intermediate_value_Icc' zero_le_one hf
        ⟨by simpa using hneg, by simpa using hsign.le⟩
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        simp at hσ
        linarith
      exact hne (τ * s) (hτ τ hτ' s hs) (τ * s') (hτ τ hτ' s' hs')
        (sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hσ0)).symm
    have hstep : 0 < σ * (σ + ε * (s' - s)) := by
      have h1 : |σ * (ε * (s' - s))| ≤ |σ| * (2 * ε) := by
        rw [abs_mul, abs_mul, abs_of_pos hε]
        have h2 : |s' - s| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg σ)
      have h3 : |σ| * (2 * ε) < |σ| * |σ| := mul_lt_mul_of_pos_left hσ (by linarith)
      have h4 : |σ| * |σ| = σ * σ := abs_mul_abs_self σ
      have h5 := (abs_le.1 h1).1
      nlinarith
    intro h
    have h' : (1 - u) * (σ * (z (1, s') - z (0, s))) + u * (σ * (σ + ε * (s' - s))) = 0 := by
      simp only at h
      linear_combination -σ * h
    rcases hu.2.eq_or_lt with rfl | hu1
    · simp at h'
      rcases h' with h' | h'
      · rw [h'] at hstep
        simp at hstep
      · rw [h'] at hstep
        simp at hstep
    · have h5 : 0 < (1 - u) * (σ * (z (1, s') - z (0, s))) := mul_pos (by linarith) hdiff
      have h6 : 0 ≤ u * (σ * (σ + ε * (s' - s))) := mul_nonneg hu.1 hstep.le
      linarith

end Skein.DiscArc
