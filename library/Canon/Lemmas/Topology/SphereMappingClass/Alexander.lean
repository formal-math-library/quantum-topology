/-
Homeomorphisms of the plane that fix the unit circle pointwise.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.SphereMappingClass.Extension

/-!
# Homeomorphisms of the plane that fix the unit circle

A homeomorphism of the plane that fixes every point of the unit circle is isotopic to the
identity on the one-point compactification of the plane.

Such a homeomorphism maps the closed unit disc onto itself and the outside of the disc onto
itself.  So it is the composite of a homeomorphism that is the identity outside the disc and of
one that is the identity on the disc.  The first is isotopic to the identity by the Alexander
trick, `t • k (t⁻¹ • z)`; the second by the same trick at infinity, `s⁻¹ • k (s • z)`, which is
the identity on the disc of radius `s⁻¹`.  Both isotopies are proper uniformly in the time, so
they extend to the point at infinity.

## Main results

* `Homeomorph.one_lt_norm_apply_of_fix_sphere`,
  `Homeomorph.norm_apply_le_one_iff_of_fix_sphere`: a homeomorphism of the plane fixing the
  unit circle pointwise keeps the two sides of the circle.
* `Homeomorph.isotopicB_refl_of_forall_one_le_norm`: a homeomorphism that is the identity
  outside the open unit disc is isotopic to the identity.
* `Homeomorph.isotopicB_refl_of_forall_norm_le_one`: a homeomorphism that is the identity on the
  closed unit disc is isotopic to the identity.
* `Homeomorph.isotopicB_refl_of_fix_sphere`: a homeomorphism that fixes the unit circle pointwise is
  isotopic to the identity.
-/

open Metric Set Filter Topology OnePoint

namespace Homeomorph

/-- The one-point compactification of the identity is the identity. -/
theorem onePointCongr_refl :
    (Homeomorph.refl ℂ).onePointCongr = Homeomorph.refl (OnePoint ℂ) := by
  ext x
  induction x using OnePoint.rec <;> rfl

/-- The one-point compactification of a composite is the composite of the one-point
compactifications. -/
theorem onePointCongr_trans (f g : ℂ ≃ₜ ℂ) :
    (f.trans g).onePointCongr = f.onePointCongr.trans g.onePointCongr := by
  ext x
  induction x using OnePoint.rec <;> rfl

/-- A homeomorphism of the plane that fixes every point of the unit circle maps the outside of
the closed unit disc into itself. -/
theorem one_lt_norm_apply_of_fix_sphere {g : ℂ ≃ₜ ℂ} (hg : ∀ z ∈ sphere (0 : ℂ) 1, g z = z)
    {z : ℂ} (hz : 1 < ‖z‖) : 1 < ‖g z‖ := by
  have hpre : IsPreconnected (g '' (closedBall (0 : ℂ) 1)ᶜ) :=
    (Jordan.isPreconnected_compl_closedBall 0 1).image g g.continuous.continuousOn
  have hsub : g '' (closedBall (0 : ℂ) 1)ᶜ ⊆ ball (0 : ℂ) 1 ∪ (closedBall (0 : ℂ) 1)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    rcases lt_trichotomy ‖g w‖ 1 with h | h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exfalso
      have h1 : g (g w) = g w := hg _ (mem_sphere_zero_iff_norm.2 h)
      rw [g.injective h1] at h
      exact hw.ne' h
    · exact Or.inr (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le])
  have hdisj : Disjoint (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1)ᶜ :=
    disjoint_compl_right.mono_left ball_subset_closedBall
  rcases hpre.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl hdisj hsub with h | h
  · exfalso
    -- the outside of the disc would be bounded
    have hcomp : IsCompact (g.symm '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall 0 1).image g.symm.continuous
    obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
    have hmem : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ R := fun w hw => by
      refine hR w ⟨g w, ball_subset_closedBall (h ⟨w, ?_, rfl⟩), g.symm_apply_apply w⟩
      rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have hnorm : ‖((max R 1 + 1 : ℝ) : ℂ)‖ = max R 1 + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      have := le_max_right R 1
      linarith
    have h1 := hmem ((max R 1 + 1 : ℝ) : ℂ) (by
      rw [hnorm]
      have := le_max_right R 1
      linarith)
    rw [hnorm] at h1
    have := le_max_left R 1
    linarith
  · have h1 := h ⟨z, by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le], rfl⟩
    rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h1

/-- A homeomorphism of the plane that fixes every point of the unit circle maps the closed unit
disc onto itself. -/
theorem norm_apply_le_one_iff_of_fix_sphere {g : ℂ ≃ₜ ℂ}
    (hg : ∀ z ∈ sphere (0 : ℂ) 1, g z = z) (z : ℂ) : ‖g z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  have hg' : ∀ z ∈ sphere (0 : ℂ) 1, g.symm z = z := fun w hw => by
    rw [Homeomorph.symm_apply_eq, hg w hw]
  constructor
  · intro h
    by_contra hz
    exact absurd h (not_le.2 (one_lt_norm_apply_of_fix_sphere hg (not_le.1 hz)))
  · intro h
    by_contra hz
    have h1 := one_lt_norm_apply_of_fix_sphere hg' (not_le.1 hz)
    rw [g.symm_apply_apply] at h1
    exact absurd h (not_le.2 h1)

/-- **The Alexander trick on the one-point compactification.**  A homeomorphism of the plane
that is the identity outside the open unit disc is isotopic to the identity on the one-point
compactification of the plane. -/
theorem isotopicB_refl_of_forall_one_le_norm (k : ℂ ≃ₜ ℂ) (hk : ∀ z, 1 ≤ ‖z‖ → k z = z) :
    k.onePointCongr.IsotopicB (Homeomorph.refl (OnePoint ℂ)) := by
  have hk' : ∀ z, 1 ≤ ‖z‖ → k.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hk z hz]
  -- `k` and its inverse as self-maps of the closed unit disc
  have hmem : ∀ (f : ℂ ≃ₜ ℂ), (∀ z, 1 ≤ ‖z‖ → f z = z) →
      ∀ x : closedBall (0 : ℂ) 1, f x ∈ closedBall (0 : ℂ) 1 := by
    intro f hf x
    rw [mem_closedBall_zero_iff]
    by_contra h
    have h1 := hf _ (not_le.1 h).le
    rw [f.injective h1] at h
    exact h (mem_closedBall_zero_iff.1 x.2)
  let kD : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x => ⟨k x, hmem k hk x⟩
  let kD' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x => ⟨k.symm x, hmem k.symm hk' x⟩
  have hkD : Continuous kD := (k.continuous.comp continuous_subtype_val).subtype_mk _
  have hkD' : Continuous kD' := (k.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hfix : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → kD x = x := fun x hx =>
    Subtype.ext (hk x hx.ge)
  have hfix' : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → kD' x = x := fun x hx =>
    Subtype.ext (hk' x hx.ge)
  have hext : ∀ z : ℂ, AlexanderTrick.ext kD z = k z := fun z => by
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · rw [AlexanderTrick.ext_of_norm_le kD hz]
    · rw [AlexanderTrick.ext_of_one_le hfix hz.le, hk z hz.le]
  -- the two Alexander families are inverse to each other at every time
  have hinv : ∀ (f f' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1),
      (∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → f x = x) →
      (∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → f' x = x) → f ∘ f' = id →
      ∀ (t : ℝ) (z : ℂ), AlexanderTrick.family f (t, AlexanderTrick.family f' (t, z)) = z := by
    intro f f' hf hf' hff t z
    rw [AlexanderTrick.family_comp hf hf', hff]
    rcases eq_or_ne t 0 with rfl | ht
    · rw [AlexanderTrick.family_zero]
    · rw [AlexanderTrick.family_of_ne_zero _ ht, AlexanderTrick.ext_id, smul_smul,
        mul_inv_cancel₀ ht, one_smul]
  have hcomp : kD ∘ kD' = id := funext fun x => Subtype.ext (k.apply_symm_apply _)
  have hcomp' : kD' ∘ kD = id := funext fun x => Subtype.ext (k.symm_apply_apply _)
  have hcont : ∀ f : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1, Continuous f →
      Continuous fun p : unitInterval × ℂ => AlexanderTrick.family f ((p.1 : ℝ), p.2) :=
    fun f hf => (AlexanderTrick.continuous_family hf).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have key := isotopicB_onePointCongr_of_proper (Homeomorph.refl ℂ) k
    ⟨fun p => AlexanderTrick.family kD ((p.1 : ℝ), p.2), hcont kD hkD⟩
    (fun z => AlexanderTrick.family_zero kD z)
    (fun z => (AlexanderTrick.family_one kD z).trans (hext z))
    (fun t => by
      let e : ℂ ≃ₜ ℂ :=
        { toFun := fun z => AlexanderTrick.family kD ((t : ℝ), z)
          invFun := fun z => AlexanderTrick.family kD' ((t : ℝ), z)
          left_inv := fun z => hinv kD' kD hfix' hfix hcomp' t z
          right_inv := fun z => hinv kD kD' hfix hfix' hcomp t z
          continuous_toFun := (hcont kD hkD).comp (Continuous.prodMk_right t)
          continuous_invFun := (hcont kD' hkD').comp (Continuous.prodMk_right t) }
      exact e.isHomeomorph)
    (fun R => ⟨max R 1, fun t z hz => by
      have hz1 : 1 ≤ ‖z‖ := (le_max_right R 1).trans hz.le
      have hfam : AlexanderTrick.family kD ((t : ℝ), z) = z := by
        rcases eq_or_lt_of_le t.2.1 with h0 | h0
        · rw [← h0, AlexanderTrick.family_zero]
        · have hy : 1 ≤ ‖(t : ℝ)⁻¹ • z‖ := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
            calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ (t : ℝ)⁻¹ * ‖z‖ :=
                mul_le_mul ((one_le_inv₀ h0).2 t.2.2) hz1 zero_le_one (inv_nonneg.2 t.2.1)
          rw [AlexanderTrick.family_of_ne_zero kD h0.ne', AlexanderTrick.ext_of_one_le hfix hy,
            smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
      change R < ‖AlexanderTrick.family kD ((t : ℝ), z)‖
      rw [hfam]
      exact (le_max_left R 1).trans_lt hz⟩)
  rw [onePointCongr_refl] at key
  exact key.symm

/-- **The Alexander trick at infinity.**  A homeomorphism of the plane that is the identity on
the closed unit disc is isotopic to the identity on the one-point compactification of the
plane. -/
theorem isotopicB_refl_of_forall_norm_le_one (k : ℂ ≃ₜ ℂ) (hk : ∀ z, ‖z‖ ≤ 1 → k z = z) :
    k.onePointCongr.IsotopicB (Homeomorph.refl (OnePoint ℂ)) := by
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, k z = z := fun z hz =>
    hk z (mem_sphere_zero_iff_norm.1 hz).le
  -- the family `z ↦ s⁻¹ • k (s • z)`, written with the displacement of `k`, at `s = 1 - t`
  let H : unitInterval × ℂ → ℂ := fun p =>
    p.2 + (1 - (p.1 : ℝ))⁻¹ • (k ((1 - (p.1 : ℝ)) • p.2) - (1 - (p.1 : ℝ)) • p.2)
  have hH_ne : ∀ (t : unitInterval) (z : ℂ), 1 - (t : ℝ) ≠ 0 →
      H (t, z) = (1 - (t : ℝ))⁻¹ • k ((1 - (t : ℝ)) • z) := fun t z h => by
    change z + (1 - (t : ℝ))⁻¹ • (k ((1 - (t : ℝ)) • z) - (1 - (t : ℝ)) • z) = _
    rw [smul_sub, smul_smul, inv_mul_cancel₀ h, one_smul]
    abel
  have hH_small : ∀ (t : unitInterval) (z : ℂ), ‖(1 - (t : ℝ)) • z‖ ≤ 1 → H (t, z) = z :=
    fun t z h => by
      change z + (1 - (t : ℝ))⁻¹ • (k ((1 - (t : ℝ)) • z) - (1 - (t : ℝ)) • z) = _
      rw [hk _ h, sub_self, smul_zero, add_zero]
  have hs0 : ∀ t : unitInterval, 0 ≤ 1 - (t : ℝ) := fun t => sub_nonneg.2 t.2.2
  have hs1 : ∀ t : unitInterval, 1 - (t : ℝ) ≤ 1 := fun t => sub_le_self 1 t.2.1
  have hcs : Continuous fun p : unitInterval × ℂ => 1 - (p.1 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have hHc : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, z⟩
    by_cases h : 1 - (t : ℝ) = 0
    · -- near the time `1` the family is the identity
      have hopen : IsOpen {p : unitInterval × ℂ | ‖(1 - (p.1 : ℝ)) • p.2‖ < 1} :=
        isOpen_lt (hcs.smul continuous_snd).norm continuous_const
      have hmem : (t, z) ∈ {p : unitInterval × ℂ | ‖(1 - (p.1 : ℝ)) • p.2‖ < 1} := by
        change ‖(1 - (t : ℝ)) • z‖ < 1
        rw [h, zero_smul, norm_zero]
        exact zero_lt_one
      refine (continuousAt_snd (p := (t, z))).congr ?_
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact (hH_small p.1 p.2 (le_of_lt hp)).symm
    · exact continuousAt_snd.add ((ContinuousAt.inv₀ hcs.continuousAt h).smul
        (((k.continuous.comp (hcs.smul continuous_snd)).sub
          (hcs.smul continuous_snd)).continuousAt))
  -- `k` is proper
  have hproper : ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, M < ‖w‖ → R < ‖k w‖ := by
    intro R
    obtain ⟨M, hM⟩ :=
      ((isCompact_closedBall (0 : ℂ) R).image k.symm.continuous).isBounded.exists_norm_le
    refine ⟨max M 0, le_max_right _ _, fun w hw => ?_⟩
    by_contra hcon
    have h1 := hM w ⟨k w, mem_closedBall_zero_iff.2 (not_lt.1 hcon), k.symm_apply_apply w⟩
    exact absurd ((le_max_left M 0).trans_lt hw) (not_lt.2 h1)
  have key := isotopicB_onePointCongr_of_proper k (Homeomorph.refl ℂ) ⟨H, hHc⟩
    (fun z => by
      change H (0, z) = k z
      have h1 : (1 : ℝ) - ((0 : unitInterval) : ℝ) = 1 := by simp
      rw [hH_ne 0 z (by rw [h1]; exact one_ne_zero), h1, inv_one, one_smul, one_smul])
    (fun z => by
      change H (1, z) = z
      refine hH_small 1 z ?_
      have h1 : (1 : ℝ) - ((1 : unitInterval) : ℝ) = 0 := by simp
      rw [h1, zero_smul, norm_zero]
      exact zero_le_one)
    (fun t => by
      by_cases h : 1 - (t : ℝ) = 0
      · have hid : (fun z => (⟨H, hHc⟩ : C(unitInterval × ℂ, ℂ)) (t, z)) = id := by
          funext z
          refine hH_small t z ?_
          rw [h, zero_smul, norm_zero]
          exact zero_le_one
        rw [hid]
        exact (Homeomorph.refl ℂ).isHomeomorph
      · have hfun : (fun z => (⟨H, hHc⟩ : C(unitInterval × ℂ, ℂ)) (t, z)) =
            (fun z : ℂ => (1 - (t : ℝ))⁻¹ • z) ∘ k ∘ fun z : ℂ => (1 - (t : ℝ)) • z := by
          funext z
          exact hH_ne t z h
        rw [hfun]
        exact (isHomeomorph_smul₀ (inv_ne_zero h)).comp
          (k.isHomeomorph.comp (isHomeomorph_smul₀ h)))
    (fun R => by
      obtain ⟨M, hM0, hM⟩ := hproper (max R 1)
      refine ⟨max (max R 1) (M * max R 1), fun t z hz => ?_⟩
      have hR1 : (1 : ℝ) ≤ max R 1 := le_max_right R 1
      have hzR : max R 1 < ‖z‖ := (le_max_left _ _).trans_lt hz
      have hzM : M * max R 1 < ‖z‖ := (le_max_right _ _).trans_lt hz
      change R < ‖H (t, z)‖
      rcases le_or_gt ‖(1 - (t : ℝ)) • z‖ 1 with hsmall | hbig
      · rw [hH_small t z hsmall]
        exact (le_max_left R 1).trans_lt hzR
      · have hne : 1 - (t : ℝ) ≠ 0 := by
          intro h0
          rw [h0, zero_smul, norm_zero] at hbig
          exact absurd hbig (not_lt.2 zero_le_one)
        have hpos : 0 < 1 - (t : ℝ) := lt_of_le_of_ne (hs0 t) (Ne.symm hne)
        have hinv1 : 1 ≤ (1 - (t : ℝ))⁻¹ := (one_le_inv₀ hpos).2 (hs1 t)
        rw [hH_ne t z hne, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
        rcases le_or_gt (max R 1) (1 - (t : ℝ))⁻¹ with hcase | hcase
        · have h1 : 1 < ‖k ((1 - (t : ℝ)) • z)‖ := one_lt_norm_apply_of_fix_sphere hsph hbig
          calc R ≤ max R 1 := le_max_left R 1
            _ ≤ (1 - (t : ℝ))⁻¹ := hcase
            _ = (1 - (t : ℝ))⁻¹ * 1 := (mul_one _).symm
            _ < (1 - (t : ℝ))⁻¹ * ‖k ((1 - (t : ℝ)) • z)‖ :=
              mul_lt_mul_of_pos_left h1 (inv_pos.2 hpos)
        · have h2 : M < ‖(1 - (t : ℝ)) • z‖ := by
            rw [norm_smul, Real.norm_of_nonneg hpos.le]
            have h3 : 1 < (1 - (t : ℝ)) * max R 1 := by
              have := (inv_lt_iff_one_lt_mul₀ hpos).1 hcase
              linarith
            have h4 : M ≤ M * ((1 - (t : ℝ)) * max R 1) := by
              nlinarith
            calc M ≤ M * ((1 - (t : ℝ)) * max R 1) := h4
              _ = (1 - (t : ℝ)) * (M * max R 1) := by ring
              _ < (1 - (t : ℝ)) * ‖z‖ := mul_lt_mul_of_pos_left hzM hpos
          have h5 := hM _ h2
          calc R ≤ max R 1 := le_max_left R 1
            _ < ‖k ((1 - (t : ℝ)) • z)‖ := h5
            _ = 1 * ‖k ((1 - (t : ℝ)) • z)‖ := (one_mul _).symm
            _ ≤ (1 - (t : ℝ))⁻¹ * ‖k ((1 - (t : ℝ)) • z)‖ :=
              mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _))
  rwa [onePointCongr_refl] at key

/-- **Homeomorphisms of the plane that fix the unit circle.**  A homeomorphism of the plane that
fixes every point of the unit circle is isotopic to the identity on the one-point
compactification of the plane. -/
theorem isotopicB_refl_of_fix_sphere (g : ℂ ≃ₜ ℂ) (hg : ∀ z ∈ sphere (0 : ℂ) 1, g z = z) :
    g.onePointCongr.IsotopicB (Homeomorph.refl (OnePoint ℂ)) := by
  classical
  have hg' : ∀ z ∈ sphere (0 : ℂ) 1, g.symm z = z := fun w hw => by
    rw [Homeomorph.symm_apply_eq, hg w hw]
  -- the part of `g` inside the disc
  let β : ℂ ≃ₜ ℂ :=
    { toFun := fun z => if ‖z‖ ≤ 1 then g z else z
      invFun := fun z => if ‖z‖ ≤ 1 then g.symm z else z
      left_inv := fun z => by
        by_cases hz : ‖z‖ ≤ 1
        · have h1 : ‖g z‖ ≤ 1 := (norm_apply_le_one_iff_of_fix_sphere hg z).2 hz
          simp only [if_pos hz, if_pos h1, g.symm_apply_apply]
        · simp only [if_neg hz]
      right_inv := fun z => by
        by_cases hz : ‖z‖ ≤ 1
        · have h1 : ‖g.symm z‖ ≤ 1 := (norm_apply_le_one_iff_of_fix_sphere hg' z).2 hz
          simp only [if_pos hz, if_pos h1, g.apply_symm_apply]
        · simp only [if_neg hz]
      continuous_toFun := Continuous.if_le g.continuous continuous_id continuous_norm
        continuous_const fun z hz => hg z (mem_sphere_zero_iff_norm.2 hz)
      continuous_invFun := Continuous.if_le g.symm.continuous continuous_id continuous_norm
        continuous_const fun z hz => hg' z (mem_sphere_zero_iff_norm.2 hz) }
  have hβ : ∀ z, β z = if ‖z‖ ≤ 1 then g z else z := fun z => rfl
  have hβs : ∀ z, β.symm z = if ‖z‖ ≤ 1 then g.symm z else z := fun z => rfl
  have hβ1 : ∀ z, 1 ≤ ‖z‖ → β z = z := fun z hz => by
    rw [hβ]
    split_ifs with h
    · exact hg z (mem_sphere_zero_iff_norm.2 (le_antisymm h hz))
    · rfl
  have hα1 : ∀ z, ‖z‖ ≤ 1 → (β.symm.trans g) z = z := fun z hz => by
    change g (β.symm z) = z
    rw [hβs, if_pos hz, g.apply_symm_apply]
  have hgβ : g = β.trans (β.symm.trans g) := by
    ext z
    change g z = g (β.symm (β z))
    rw [β.symm_apply_apply]
  have h1 := (isotopicB_refl_of_forall_one_le_norm β hβ1).trans_homeomorph
    (isotopicB_refl_of_forall_norm_le_one (β.symm.trans g) hα1)
  have h2 : (Homeomorph.refl (OnePoint ℂ)).trans (Homeomorph.refl (OnePoint ℂ)) =
      Homeomorph.refl (OnePoint ℂ) := by
    ext x
    rfl
  rw [h2, ← onePointCongr_trans, ← hgβ] at h1
  exact h1

end Homeomorph
