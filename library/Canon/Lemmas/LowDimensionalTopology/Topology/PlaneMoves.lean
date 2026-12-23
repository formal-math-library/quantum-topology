/-
Compactly supported isotopies of the plane that straighten an embedded disc.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.MovedWithin
import Canon.Lemmas.Jordan.PushAcross
import Canon.Lemmas.Topology.CircleIsotopy
import Canon.Lemmas.Topology.DiscPush

/-!
# Moves of the plane

The homeomorphisms of the plane moved within a round disc push the centre to any point of the
open disc and shrink a smaller disc radially.  A disc embedded in the plane is carried by one of
them onto the unit disc, the parametrisation becoming the identity or the reflection: Schoenflies
gives the image, an isotopy of the circle to the identity or the inversion extends the
parametrisation to a homeomorphism with compact support, and the Alexander trick makes both
isotopic to the identity.

## Main results

* `LowDimensionalTopology.exists_isMovedWithin_centre`.
* `LowDimensionalTopology.exists_isMovedWithin_shrink`.
* `LowDimensionalTopology.exists_isMovedWithin_straighten`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Topology Filter
open scoped unitInterval ComplexConjugate

namespace LowDimensionalTopology

/-- A point of the open unit disc is reached from the centre by a move within the disc. -/
theorem exists_isMovedWithin_centre {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ G, IsMovedWithin (closedBall 0 1) G ∧ G 0 = a := by
  let f : I → ℂ → ℂ := fun t z => z + ((max 0 (1 - ‖z‖) : ℝ) : ℂ) * ((t : ℝ) * a)
  have hc : Continuous fun p : I × ℂ => f p.1 p.2 := by fun_prop
  have hin : ∀ (t : I) (z : ℂ), ‖z‖ ≤ 1 → f t z = DiscPush.cone ((t : ℝ) * a) z := fun t z hz => by
    simp only [f, DiscPush.cone, max_eq_right (sub_nonneg.2 hz)]
  have hout : ∀ (t : I) (z : ℂ), 1 ≤ ‖z‖ → f t z = z := fun t z hz => by
    simp [f, max_eq_left (sub_nonpos.2 hz)]
  have hta : ∀ t : I, ‖((t : ℝ) : ℂ) * a‖ < 1 := fun t => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg a) t.2.2).trans_lt ha
  have hb : ∀ t, Bijective (f t) := fun t => by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
      · exact DiscPush.cone_injective (hta t) (by rwa [hin t z hz, hin t w hw] at h)
      · rw [hin t z hz, hout t w hw.le] at h
        exact absurd (h ▸ DiscPush.norm_cone_le (hta t).le hz) hw.not_ge
      · rw [hout t z hz.le, hin t w hw] at h
        exact absurd (h.symm ▸ DiscPush.norm_cone_le (hta t).le hw) hz.not_ge
      · rwa [hout t z hz.le, hout t w hw.le] at h
    · rcases le_or_gt ‖w‖ 1 with hw | hw
      · obtain ⟨z, hz, he⟩ := DiscPush.exists_cone_eq ((t : ℝ) * a) hw
        exact ⟨z, (hin t z hz).trans he⟩
      · exact ⟨w, hout t w hw.le⟩
  obtain ⟨G, hG, hG'⟩ := exists_isMovedWithin_of_bijective hc hb (fun z => by simp [f])
    (isCompact_closedBall (0 : ℂ) 1) Subset.rfl
    fun t z hz => hout t z (le_of_lt (by simpa using hz))
  exact ⟨G, hG, (hG' 0).trans (by simp [f])⟩

/-- The factor of the radial shrinking by `c`. -/
noncomputable def shrinkFactor (c s : ℝ) : ℝ :=
  min 1 (2 - c - (2 - 2 * c) / max 1 s)

/-- The factor is `c` up to the radius one and one from the radius two on, and increases. -/
theorem shrinkFactor_facts {c : ℝ} (hc1 : c ≤ 1) :
    (∀ s ≤ 1, shrinkFactor c s = c) ∧ (∀ s, 2 ≤ s → shrinkFactor c s = 1) ∧
      (∀ s, c ≤ shrinkFactor c s) ∧ Monotone (shrinkFactor c) ∧ Continuous (shrinkFactor c) := by
  unfold shrinkFactor
  have hne : ∀ s : ℝ, max 1 s ≠ 0 := fun s =>
    (zero_lt_one.trans_le (le_max_left 1 s)).ne'
  have hle : ∀ s ≤ (1 : ℝ), min 1 (2 - c - (2 - 2 * c) / max 1 s) = c := fun s hs => by
    rw [max_eq_left hs, div_one, show 2 - c - (2 - 2 * c) = c by ring, min_eq_right hc1]
  have hmono : Monotone fun s : ℝ => min 1 (2 - c - (2 - 2 * c) / max 1 s) := fun s u h =>
    min_le_min le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left (by linarith)
      (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max le_rfl h)) _)
  refine ⟨hle, fun s hs => ?_, fun s => ?_, hmono,
    continuous_const.min (continuous_const.sub (continuous_const.div (by fun_prop) hne))⟩
  · refine min_eq_left ?_
    rw [max_eq_right (by linarith)]
    have : (2 - 2 * c) / s ≤ 1 - c := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · rcases le_total s 1 with h | h
    · exact (hle s h).ge
    · exact (hle 1 le_rfl).ge.trans (hmono h)

/-- The unit disc is shrunk radially by a move within the disc of radius two. -/
theorem exists_isMovedWithin_shrink {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ G, IsMovedWithin (closedBall (0 : ℂ) 2) G ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → G z = ρ • z := by
  let c : I → ℝ := fun t => 1 + t * (ρ - 1)
  have hcpos : ∀ t, 0 < c t ∧ c t ≤ 1 := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    exact ⟨by show 0 < 1 + (t : ℝ) * (ρ - 1); nlinarith,
      by show 1 + (t : ℝ) * (ρ - 1) ≤ 1; nlinarith⟩
  let m : I → ℝ → ℝ := fun t => shrinkFactor (c t)
  have hm := fun t => shrinkFactor_facts (hcpos t).2
  let f : I → ℂ → ℂ := fun t z => m t ‖z‖ • z
  have hcc : Continuous fun p : I × ℂ => f p.1 p.2 := by
    show Continuous fun p : I × ℂ =>
      min 1 (2 - c p.1 - (2 - 2 * c p.1) / max 1 ‖p.2‖) • p.2
    exact (continuous_const.min (((continuous_const.sub (by fun_prop))).sub
      ((by fun_prop : Continuous fun p : I × ℂ => 2 - 2 * c p.1).div (by fun_prop)
        fun p => (zero_lt_one.trans_le (le_max_left _ _)).ne'))).smul continuous_snd
  have hmpos : ∀ t s, 0 < m t s := fun t s => (hcpos t).1.trans_le ((hm t).2.2.1 s)
  have hstrict : ∀ t, StrictMonoOn (fun s => m t s * s) (Ici 0) := fun t s hs u hu h =>
    (mul_le_mul_of_nonneg_right ((hm t).2.2.2.1 h.le) (mem_Ici.1 hs)).trans_lt
      (mul_lt_mul_of_pos_left h (hmpos t u))
  have hnorm : ∀ t z, ‖f t z‖ = m t ‖z‖ * ‖z‖ := fun t z => by
    rw [norm_smul, Real.norm_of_nonneg (hmpos t _).le]
  have hb : ∀ t, Bijective (f t) := fun t => by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · have hn : ‖z‖ = ‖w‖ := (hstrict t).injOn (norm_nonneg z) (norm_nonneg w)
        (by simpa only [hnorm] using congrArg norm h)
      have h' : m t ‖z‖ • z = m t ‖w‖ • w := h
      rw [hn] at h'
      exact smul_right_injective ℂ (hmpos t _).ne' h'
    · have hc0 := (hcpos t).1
      have hS : ‖w‖ ≤ (fun s => m t s * s) (‖w‖ / c t) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hm t).2.2.1 _) (by positivity))
        rw [mul_div_cancel₀ _ hc0.ne']
      obtain ⟨s, ⟨hs, -⟩, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ ‖w‖ / c t by positivity)
        ((hm t).2.2.2.2.mul continuous_id).continuousOn
        (show ‖w‖ ∈ Icc ((fun s => m t s * s) 0) ((fun s => m t s * s) (‖w‖ / c t)) from
          ⟨by simp, hS⟩)
      refine ⟨(m t s)⁻¹ • w, ?_⟩
      have hn : ‖(m t s)⁻¹ • w‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hmpos t s).le), ← he]
        exact inv_mul_cancel_left₀ (hmpos t s).ne' s
      show m t ‖(m t s)⁻¹ • w‖ • (m t s)⁻¹ • w = w
      rw [hn, smul_smul, mul_inv_cancel₀ (hmpos t s).ne', one_smul]
  have hc0' : c 0 = 1 := by simp [c]
  obtain ⟨G, hG, hG'⟩ := exists_isMovedWithin_of_bijective hcc hb
    (fun z => by simp [f, m, shrinkFactor, hc0']; norm_num)
    (isCompact_closedBall (0 : ℂ) 2) Subset.rfl
    (fun t z hz => by
      show shrinkFactor (c t) ‖z‖ • z = z
      rw [(hm t).2.1 ‖z‖ (le_of_lt (by simpa using hz)), one_smul])
  refine ⟨G, hG, fun z hz => ?_⟩
  rw [hG']
  show shrinkFactor (c 1) ‖z‖ • z = ρ • z
  rw [(hm 1).1 ‖z‖ hz]
  simp [c]

/-- The Alexander trick in a round disc about the origin. -/
theorem isMovedWithin_of_forall_le_norm {R : ℝ} (hR : 0 < R) (G : ℂ ≃ₜ ℂ)
    (hG : ∀ z, R ≤ ‖z‖ → G z = z) : IsMovedWithin (closedBall 0 R) G := by
  let dil : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero R hR.ne'
  have hdil : ∀ z, ‖dil.symm z‖ = R⁻¹ * ‖z‖ := fun z => by
    show ‖R⁻¹ • z‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
  obtain ⟨Ψ, hc, h0, h1, hfix⟩ := Jordan.exists_isotopy_of_forall_one_le_norm
    (dil.trans (G.trans dil.symm)) fun z hz => by
      show dil.symm (G (dil z)) = z
      rw [hG _ ?_, dil.symm_apply_apply]
      show R ≤ ‖R • z‖
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact le_mul_of_one_le_right hR.le hz
  refine ⟨fun t => dil.symm.trans ((Ψ t).trans dil), closedBall 0 R, isCompact_closedBall 0 R,
    Subset.rfl, dil.continuous.comp (hc.comp (continuous_fst.prodMk
      (dil.symm.continuous.comp continuous_snd))), ?_, ?_, fun t x hx => ?_⟩
  · ext z
    simp [h0]
  · ext z
    simp [h1]
  · have hx' : R < ‖x‖ := by simpa using hx
    show dil (Ψ t (dil.symm x)) = x
    rw [hfix t _ ?_, dil.apply_symm_apply]
    rw [hdil, ← div_eq_inv_mul, le_div_iff₀ hR, one_mul]
    exact hx'.le

/-- A homeomorphism of the closed disc is, up to the reflection, the restriction of a
homeomorphism of the plane fixed off the disc of radius two. -/
theorem exists_extension_closedBall {h : ℂ → ℂ} (hc : ContinuousOn h (closedBall 0 1))
    (hi : InjOn h (closedBall 0 1)) (himg : h '' ball 0 1 = ball 0 1) :
    ∃ (G : ℂ ≃ₜ ℂ) (r : ℂ → ℂ), (r = id ∨ r = conj) ∧ (∀ z, 2 ≤ ‖z‖ → G z = z) ∧
      ∀ z, ‖z‖ ≤ 1 → G (r z) = h z := by
  classical
  have hcl : h '' closedBall 0 1 = closedBall 0 1 := by
    rw [Jordan.image_closedBall_eq_closure hc, himg, closure_ball (0 : ℂ) one_ne_zero]
  have hsph : h '' sphere 0 1 = sphere 0 1 := by
    rw [← closedBall_sdiff_ball, image_sdiff_of_injOn hi ball_subset_closedBall, hcl, himg]
  have hmem : ∀ u : Circle, h u ∈ sphere (0 : ℂ) 1 := fun u =>
    hsph ▸ mem_image_of_mem h (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))
  let θ₀ : Circle → Circle := fun u => ⟨h u, hmem u⟩
  have hθc : Continuous θ₀ := Continuous.subtype_mk (hc.comp_continuous continuous_subtype_val
    fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le) _
  have hθb : Bijective θ₀ := by
    refine ⟨fun u v e => Circle.ext (hi (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le) (congrArg Subtype.val e)), fun v => ?_⟩
    obtain ⟨u, hu, he⟩ := (hsph.symm ▸ v.2 : (v : ℂ) ∈ h '' sphere 0 1)
    exact ⟨⟨u, hu⟩, Circle.ext he⟩
  let θ : Circle ≃ₜ Circle := hθc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective θ₀ hθb)
  obtain ⟨ε, hε, Γ, hΓc, hΓb, hΓ0, hΓ1⟩ := Circle.exists_isotopy_zpow θ
  -- the reflection
  let r : ℂ → ℂ := if ε = 1 then id else conj
  have hr : r = id ∨ r = conj := by
    rcases hε with rfl | rfl <;> simp [r]
  have hrn : ∀ z, ‖r z‖ = ‖z‖ := fun z => by
    rcases hr with e | e <;> simp [e]
  have hrc : Continuous r := by
    rcases hr with e | e <;> rw [e]
    exacts [continuous_id, Complex.continuous_conj]
  have hrr : ∀ z, r (r z) = z := fun z => by
    rcases hr with e | e <;> simp [e]
  have hru : ∀ u : Circle, r u = ((u ^ ε : Circle) : ℂ) := fun u => by
    rcases hε with rfl | rfl
    · simp [r]
    · simp only [r, if_neg (show ¬ (-1 : ℤ) = 1 by norm_num), zpow_neg_one, Circle.coe_inv]
      exact (Complex.inv_eq_conj (Circle.norm_coe u)).symm
  have hεε : ∀ u : Circle, (u ^ ε) ^ ε = u := fun u => by
    rcases hε with rfl | rfl <;> simp
  let o : ℂ → ℂ := fun z => (‖z‖ : ℂ) *
    Γ (projIcc 0 1 zero_le_one (‖z‖ - 1)) (Jordan.dir z ^ ε)
  let f : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then h (r z) else o z
  have honorm : ∀ z, ‖o z‖ = ‖z‖ := fun z => by
    simp only [o, norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
  have hne : ∀ {z : ℂ}, 1 ≤ ‖z‖ → z ≠ 0 := fun hz => norm_pos_iff.1 (zero_lt_one.trans_le hz)
  have hdir : ∀ {z : ℂ}, z ≠ 0 → z = (‖z‖ : ℂ) * Jordan.dir z := fun {z} hz => by
    rw [Jordan.coe_dir hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]
  have hedge : ∀ z, ‖z‖ = 1 → h (r z) = o z := fun z hz => by
    have hz' := hdir (hne hz.ge)
    rw [hz, Complex.ofReal_one, one_mul] at hz'
    simp only [o, hz, sub_self, projIcc_left, Complex.ofReal_one, one_mul]
    rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hΓ0]
    show h (r z) = h ((Jordan.dir z ^ ε : Circle) : ℂ)
    conv_lhs => rw [hz', hru]
  have hfix : ∀ z, 2 ≤ ‖z‖ → f z = z := fun z hz => by
    simp only [f, if_neg (show ¬ ‖z‖ ≤ 1 by linarith), o]
    rw [projIcc_of_right_le zero_le_one (by linarith),
      show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, hΓ1, hεε]
    exact (hdir (hne (by linarith))).symm
  have hfc : Continuous f := by
    refine continuous_if_le continuous_norm continuous_const ?_ ?_ hedge
    · exact hc.comp hrc.continuousOn fun z hz => mem_closedBall_zero_iff.2 ((hrn z).le.trans hz)
    · refine ContinuousOn.mono ?_ fun z (hz : (1 : ℝ) ≤ ‖z‖) => hne hz
      exact (by fun_prop : Continuous fun z : ℂ => (‖z‖ : ℂ)).continuousOn.mul
        (continuous_subtype_val.comp_continuousOn (hΓc.comp_continuousOn
          (((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
              (by fun_prop)).continuousOn.prodMk
            ((continuous_zpow ε).comp_continuousOn Jordan.continuousOn_dir))))
  have hfn : ∀ z, (‖z‖ ≤ 1 → ‖f z‖ ≤ 1) ∧ (1 < ‖z‖ → ‖f z‖ = ‖z‖) := fun z => by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · simp only [f, if_pos hz]
      exact mem_closedBall_zero_iff.1 (hcl ▸ mem_image_of_mem h
        (mem_closedBall_zero_iff.2 ((hrn z).le.trans hz)))
    · simp only [f, if_neg hz.not_ge]
      exact honorm z
  have hfb : Bijective f := by
    refine ⟨fun z w e => ?_, fun w => ?_⟩
    · rcases le_or_gt ‖z‖ 1 with hz | hz <;> rcases le_or_gt ‖w‖ 1 with hw | hw
      · simp only [f, if_pos hz, if_pos hw] at e
        have e' := hi (mem_closedBall_zero_iff.2 ((hrn z).le.trans hz))
          (mem_closedBall_zero_iff.2 ((hrn w).le.trans hw)) e
        simpa only [hrr] using congrArg r e'
      · exact absurd ((hfn w).2 hw) (by linarith [(hfn z).1 hz, congrArg norm e])
      · exact absurd ((hfn z).2 hz) (by linarith [(hfn w).1 hw, congrArg norm e])
      · have hn : ‖z‖ = ‖w‖ := by rw [← (hfn z).2 hz, ← (hfn w).2 hw, e]
        simp only [f, if_neg hz.not_ge, if_neg hw.not_ge, o] at e
        rw [hn] at e
        have h1 := (hΓb _).1 (Circle.ext (mul_left_cancel₀
          (Complex.ofReal_ne_zero.2 (zero_lt_one.trans hw).ne') e))
        have h2 := congrArg (fun u : Circle => u ^ ε) h1
        simp only [hεε] at h2
        rw [hdir (hne hz.le), hdir (hne hw.le), h2, hn]
    · rcases le_or_gt ‖w‖ 1 with hw | hw
      · obtain ⟨z, hz, rfl⟩ :=
          (hcl.symm ▸ mem_closedBall_zero_iff.2 hw : w ∈ h '' closedBall 0 1)
        refine ⟨r z, ?_⟩
        simp only [f, hrn, if_pos (mem_closedBall_zero_iff.1 hz), hrr]
      · obtain ⟨u, hu⟩ := (hΓb (projIcc 0 1 zero_le_one (‖w‖ - 1))).2 (Jordan.dir w)
        refine ⟨(‖w‖ : ℂ) * ((u ^ ε : Circle) : ℂ), ?_⟩
        have hn : ‖(‖w‖ : ℂ) * ((u ^ ε : Circle) : ℂ)‖ = ‖w‖ := by
          rw [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
        simp only [f, hn, if_neg hw.not_ge, o,
          Jordan.dir_ofReal_mul (zero_lt_one.trans hw), hεε, hu]
        exact (hdir (hne hw.le)).symm
  have hf : IsHomeomorph f := isHomeomorph_of_forall_notMem hfc hfb
    (isCompact_closedBall (0 : ℂ) 2) fun z hz => hfix z (le_of_lt (by simpa using hz))
  refine ⟨hf.homeomorph, r, hr, hfix, fun z hz => ?_⟩
  show f (r z) = h z
  simp only [f, hrn, if_pos hz, hrr]

/-- **An embedded disc is straightened by a move of the plane**, up to the reflection. -/
theorem exists_isMovedWithin_straighten {γ : ℂ → ℂ} (hc : ContinuousOn γ (closedBall 0 1))
    (hi : InjOn γ (closedBall 0 1)) (hmaps : MapsTo γ (closedBall 0 1) (ball 0 2)) :
    ∃ (G : ℂ ≃ₜ ℂ) (r : ℂ → ℂ), IsMovedWithin univ G ∧ (r = id ∨ r = conj) ∧
      ∀ z, ‖z‖ ≤ 1 → G (γ z) = r z := by
  obtain ⟨Ψ, hΨfix, hΨimg⟩ := Jordan.exists_homeomorph_image_ball one_pos one_lt_two hc hi hmaps
  obtain ⟨G, r, hr, hGfix, hG⟩ := exists_extension_closedBall (h := Ψ ∘ γ)
    (Ψ.continuous.comp_continuousOn hc) (Ψ.injective.comp_injOn hi)
    (by rw [image_comp, hΨimg])
  refine ⟨Ψ.trans G.symm, r, ((isMovedWithin_of_forall_le_norm two_pos Ψ hΨfix).trans
    (isMovedWithin_of_forall_le_norm two_pos G hGfix).symm).mono (subset_univ _), hr,
    fun z hz => ?_⟩
  show G.symm (Ψ (γ z)) = r z
  exact G.symm_apply_eq.2 (hG z hz).symm

end LowDimensionalTopology
