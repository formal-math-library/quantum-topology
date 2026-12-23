import Canon.Other.Proofs.Lemmas.Knot.Alexander.Recombine
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The halves of a level sphere cut in a box

A level sphere that meets a box in the vertical cylinder is cut by the middle circle into two
discs. Either half, closed off by a standard cap in the box, is again a level sphere: the cap and
the disc have the same rim, and the function of the cap and that of the sphere blend on the
cylinder, where both change sign in the same sense.

## Main results

* `Canon.IsLevelSphere.exists_cappedHalves`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Alexander

/-- The standard cap is a disc whose rim is the circle it closes off. -/
theorem exists_standardCapDisc :
    ∃ g : Canon.planeDisc → ℂ × ℝ, IsEmbedding g ∧ range g = capBelow 0 ∧
      g '' {p | ‖p.1‖ = 1} = cylinder {0} := by
  let ι := Complex.orthonormalBasisOneI.repr
  have hcl : IsClosed (capBelow 0) := by
    have e : capBelow 0 = {p : ℂ × ℝ | p.2 ≤ 0} ∩ {p | ‖p.1‖ ^ 2 = capProfile (0 - p.2)} := rfl
    rw [e]
    exact (isClosed_le continuous_snd continuous_const).inter (isClosed_eq (by fun_prop)
      (contDiff_capProfile.continuous.comp (continuous_const.sub continuous_snd)))
  have hsub : capBelow 0 ⊆ cutBox 0 := fun p hp => by
    obtain ⟨hz, hn⟩ := mem_capBelow_bounds hp
    exact mem_cutBox le_rfl hn (by linarith [hz.1]) (by linarith [hz.2])
  have : CompactSpace (capBelow 0) :=
    isCompact_iff_compactSpace.1 ((isCompact_cutBox 0).of_isClosed_subset hcl hsub)
  let π : capBelow 0 → Canon.planeDisc := fun p => ⟨ι p.1.1, mem_closedBall_zero_iff.2
    ((ι.norm_map _).trans_le (mem_capBelow_bounds p.2).2)⟩
  have hπ : Continuous π :=
    (ι.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have hanti : StrictAntiOn capProfile (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) contDiff_capProfile.continuous.continuousOn
      fun x hx => deriv_capProfile_neg (by simpa using hx)
  have hbij : Bijective π := by
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · have h1 : a.1.1 = b.1.1 := ι.injective (congrArg Subtype.val hab)
      have ha := a.2.1
      have hb := b.2.1
      have h2 := hanti.injOn (mem_Ici.2 (show (0 : ℝ) ≤ 0 - a.1.2 by linarith))
        (mem_Ici.2 (show (0 : ℝ) ≤ 0 - b.1.2 by linarith)) (by rw [← a.2.2, ← b.2.2, h1])
      exact Subtype.ext (Prod.ext h1 (by linarith))
    · have hn : ‖ι.symm q.1‖ ^ 2 ∈ Icc (capProfile 1) (capProfile 0) := by
        rw [capProfile_of_nonpos le_rfl, capProfile_eq_mul, sub_self, zero_mul]
        exact ⟨sq_nonneg _, (sq_le_one_iff₀ (norm_nonneg _)).2
          ((ι.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 q.2))⟩
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' zero_le_one
        contDiff_capProfile.continuous.continuousOn hn
      exact ⟨⟨(ι.symm q.1, -t), by change -t ≤ (0 : ℝ); linarith [ht.1], by simp [hte]⟩,
        Subtype.ext (ι.apply_symm_apply _)⟩
  let eπ := hπ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π hbij)
  refine ⟨Subtype.val ∘ eπ.symm, IsEmbedding.subtypeVal.comp eπ.symm.isEmbedding, ?_, ?_⟩
  · rw [range_comp, eπ.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hn : ‖ι (eπ.symm q).1.1‖ = 1 :=
        (congrArg (fun r : Canon.planeDisc => ‖r.1‖) (eπ.apply_symm_apply q)).trans hq
      rw [ι.norm_map] at hn
      have h := (eπ.symm q).2.2
      rw [hn, one_pow] at h
      exact ⟨hn, le_antisymm (eπ.symm q).2.1
        (not_lt.1 fun (hz : (eπ.symm q).1.2 < 0) => (capProfile_lt_one (by linarith)).ne h.symm)⟩
    · rintro ⟨h1, h2⟩
      have hz : p.2 = 0 := h2
      have hp : p ∈ capBelow 0 := ⟨hz.le, by
        rw [hz, sub_zero, capProfile_of_nonpos le_rfl, h1]; simp⟩
      exact ⟨π ⟨p, hp⟩, (ι.norm_map _).trans h1,
        congrArg Subtype.val (eπ.symm_apply_apply ⟨p, hp⟩)⟩

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {κ : OpenPartialHomeomorph (ℂ × ℝ) N} {ε : ℝ}

/-- One of the two discs of a level sphere cut by the middle circle of a box, closed off by the
cap below it, is a level sphere. -/
theorem isLevelSphere_disc_union_cap (hε : 0 < ε)
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ κ.source)
    (hκ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target) (hbox : cutBox ε ⊆ κ.source)
    {Z D D' : Set N} (hZ : IsLevelSphere Z)
    (hcyl : ∀ p ∈ cutBox ε, κ p ∈ Z ↔ ‖p.1‖ = 1) {a : Canon.planeDisc → N} (ha : IsEmbedding a)
    (haD : range a = D) (har : a '' {p | ‖p.1‖ = 1} = κ '' cylinder {0}) (hD' : IsClosed D')
    (hZD : Z = D ∪ D') (hDD' : D ∩ D' ⊆ κ '' cylinder {0})
    (hDb : ∀ p ∈ cutBox ε, κ p ∈ D ↔ p ∈ cylinder (Icc 0 5)) :
    IsLevelSphere (D ∪ κ '' capBelow 0) := by
  have hcapbox : capBelow 0 ⊆ cutBox ε := fun p hp => by
    obtain ⟨hz, hn⟩ := mem_capBelow_bounds hp
    exact mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2])
  refine ⟨?_, ?_⟩
  · -- the sphere
    obtain ⟨g, hg, hgr, hgrim⟩ := exists_standardCapDisc
    have hgκ : IsEmbedding (κ ∘ g) := by
      have hc : ∀ q, g q ∈ κ.source := fun q => hbox (hcapbox (hgr ▸ mem_range_self q))
      exact ((κ.continuousOn.comp_continuous hg.continuous hc).isClosedEmbedding
        fun x y h => hg.injective (κ.injOn (hc x) (hc y) h)).isEmbedding
    obtain ⟨h⟩ := nonempty_homeomorph_sphere_of_discs ha hgκ
      (har.trans (by rw [image_comp, hgrim])) (by
        rw [har, haD, range_comp, hgr]
        rintro _ ⟨hy, p, hp, rfl⟩
        have h1 := (hDb p (hcapbox hp)).1 hy
        exact ⟨p, ⟨h1.1, le_antisymm hp.1 h1.2.1⟩, rfl⟩)
    rw [haD, range_comp, hgr] at h
    exact ⟨h⟩
  obtain ⟨-, U, f, hU, hf, hr, hZeq⟩ := hZ
  have hZU : Z ⊆ U := fun y hy => (hZeq.subset hy).1
  have hiff : ∀ p ∈ cutBox ε, κ p ∈ U → (f (κ p) = 0 ↔ ‖p.1‖ = 1) := fun p hp hpU => by
    rw [← hcyl p hp, hZeq]
    exact ⟨fun h => ⟨hpU, h⟩, fun h => h.2⟩
  -- a shell about the upper cylinder on which the function is defined
  obtain ⟨δ, hδ, hδ2, hδε, hshell⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ ε ∧
      ∀ p : ℂ × ℝ, |‖p.1‖ - 1| < δ → p.2 ∈ Icc (1 : ℝ) 3 → κ p ∈ U := by
    have hK : IsCompact (sphere (0 : ℂ) 1 ×ˢ Icc (1 : ℝ) 3) :=
      (isCompact_sphere 0 1).prod isCompact_Icc
    have hKb : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ Icc (1 : ℝ) 3, p ∈ cutBox ε := fun p hp =>
      mem_cutBox hε.le (mem_sphere_zero_iff_norm.1 hp.1).le (by linarith [hp.2.1])
        (by linarith [hp.2.2])
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open (κ.isOpen_inter_preimage hU)
      fun p hp => ⟨hbox (hKb p hp),
        hZU ((hcyl p (hKb p hp)).2 (mem_sphere_zero_iff_norm.1 hp.1))⟩
    refine ⟨min δ (min (1 / 2) ε), lt_min hδ (lt_min (by norm_num) hε),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun p hp hz => (hδU ?_).2⟩
    have hp' : |‖p.1‖ - 1| < 1 / 2 :=
      hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hn : 0 < ‖p.1‖ := by linarith [(abs_lt.1 hp').1]
    refine mem_thickening_iff.2 ⟨(‖p.1‖⁻¹ • p.1, p.2), ⟨mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']), hz⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have e : p.1 - ‖p.1‖⁻¹ • p.1 = (1 - ‖p.1‖⁻¹) • p.1 := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, sub_mul,
      abs_of_pos hn, one_mul, inv_mul_cancel₀ hn.ne']
    exact hp.trans_le (min_le_left _ _)
  set Sh : Set (ℂ × ℝ) := {p | |‖p.1‖ - 1| < δ} ∩ Prod.snd ⁻¹' Ioo (1 : ℝ) 3
  have hSho : IsOpen Sh :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage continuous_snd)
  have hShb : ∀ p ∈ Sh, p ∈ cutBox ε := fun p hp =>
    ⟨mem_closedBall_zero_iff.2 (by linarith [(abs_lt.1 (show |‖p.1‖ - 1| < δ from hp.1)).2]),
      by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hShU : ∀ p ∈ Sh, κ p ∈ U := fun p hp => hshell p hp.1 ⟨hp.2.1.le, hp.2.2.le⟩
  set h : ℂ × ℝ → ℝ := fun p => f (κ p)
  have hh : ContDiffOn ℝ ∞ h Sh := contMDiffOn_iff_contDiffOn.1
    (hf.comp (hκ.mono fun p hp => hbox (hShb p hp)) fun p hp => hShU p hp)
  have hhd : ∀ p ∈ Sh, HasFDerivAt h (fderiv ℝ h p) p := fun p hp =>
    ((hh.differentiableOn (by simp)).differentiableAt (hSho.mem_nhds hp)).hasFDerivAt
  have hmem1 : ∀ p : ℂ × ℝ, ‖p.1‖ = 1 → p.2 ∈ Ioo (1 : ℝ) 3 → p ∈ Sh := fun p hp hz =>
    ⟨by change |‖p.1‖ - 1| < δ; rw [hp, sub_self, abs_zero]; exact hδ, hz⟩
  -- along the cylinder only the radial derivative survives
  have hrad : ∀ p : ℂ × ℝ, ‖p.1‖ = 1 → p.2 ∈ Ioo (1 : ℝ) 3 →
      fderiv ℝ h p (p.1, 0) ≠ 0 := by
    intro p hp hz h0
    have hpS := hmem1 p hp hz
    have hκp : κ p ∈ U := hShU p hpS
    have hcurve : ∀ c : ℝ → ℂ × ℝ, ∀ w : ℂ × ℝ, HasDerivAt c w 0 → c 0 = p →
        (∀ᶠ t in 𝓝 (0 : ℝ), ‖(c t).1‖ = 1) → fderiv ℝ h p w = 0 := by
      intro c w hc hc0 hc1
      have h1 : HasDerivAt (h ∘ c) (fderiv ℝ h p w) 0 :=
        (show HasFDerivAt h (fderiv ℝ h p) (c 0) by rw [hc0]; exact hhd p hpS).comp_hasDerivAt 0 hc
      refine (h1.congr_of_eventuallyEq (f₁ := fun _ : ℝ => (0 : ℝ)) ?_).unique
        (hasDerivAt_const 0 0)
      filter_upwards [hc1, hc.continuousAt.preimage_mem_nhds
        (hc0.symm ▸ hSho.mem_nhds hpS)] with t ht htS
      exact ((hiff _ (hShb _ htS) (hShU _ htS)).2 ht).symm
    have hvert : fderiv ℝ h p (0, 1) = 0 := hcurve (fun t => (p.1, p.2 + t)) _
      ((hasDerivAt_const 0 p.1).prodMk ((hasDerivAt_id 0).const_add p.2)) (by simp)
      (Eventually.of_forall fun _ => hp)
    have hang : fderiv ℝ h p (Complex.I * p.1, 0) = 0 := by
      refine hcurve (fun t => (Complex.exp (t * Complex.I) * p.1, p.2)) _ ?_ (by simp)
        (Eventually.of_forall fun t => by simp [Complex.norm_exp_ofReal_mul_I, hp])
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      have he : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
      exact he.mul_const p.1
    have hlevel : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (κ p) ≠ 0 :=
      hr _ hκp ((hiff p (hShb p hpS) hκp).2 hp)
    have hne := mfderiv_comp_ne_zero hκ hκ' (hbox (hShb p hpS)) (EventuallyEq.refl _ (f ∘ κ))
      ((hf.contMDiffAt (hU.mem_nhds hκp)).mdifferentiableAt (by simp)) hlevel
    rw [mfderiv_eq_fderiv] at hne
    refine hne (ContinuousLinearMap.ext fun v => ?_)
    set c := v.1 * starRingEnd ℂ p.1
    have hc : c * p.1 = v.1 := by
      rw [mul_assoc, Complex.conj_mul', hp]
      simp
    have e : v = c.re • (p.1, (0 : ℝ)) + c.im • (Complex.I * p.1, (0 : ℝ)) +
        v.2 • ((0 : ℂ), (1 : ℝ)) := by
      refine Prod.ext ?_ (by simp)
      change v.1 = c.re • p.1 + c.im • (Complex.I * p.1) + v.2 • (0 : ℂ)
      rw [smul_zero, add_zero, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
        Complex.re_add_im, hc]
    change fderiv ℝ h p v = 0
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, h0, hang, hvert]
    simp
  -- the sign of the function on the two sides of the cylinder
  obtain ⟨s, hs0, hout, hin⟩ : ∃ s : ℝ, s ≠ 0 ∧ (∀ p ∈ Sh, 1 < ‖p.1‖ → 0 < s * h p) ∧
      ∀ p ∈ Sh, ‖p.1‖ < 1 → s * h p < 0 := by
    set q : ℂ × ℝ := ((1 : ℂ), (2 : ℝ))
    set s := fderiv ℝ h q ((1 : ℂ), (0 : ℝ))
    have hs : s ≠ 0 := hrad q (by simp [q]) (by norm_num [q])
    have hq : q ∈ Sh := hmem1 q (by simp [q]) (by norm_num [q])
    set c : ℝ → ℂ × ℝ := fun t => ((1 : ℂ) + (t : ℂ), (2 : ℝ))
    have hc : HasDerivAt c ((1 : ℂ), (0 : ℝ)) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (1 : ℂ)
    have hd : HasDerivAt (fun t => s * h (c t)) (s * s) 0 := by
      have h1 : HasFDerivAt h (fderiv ℝ h q) (c 0) := by
        rw [show c 0 = q by simp [c, q]]; exact hhd q hq
      exact (h1.comp_hasDerivAt 0 hc).const_mul s
    have h0 : s * h (c 0) = 0 := by
      rw [show c 0 = q by simp [c, q]]
      exact mul_eq_zero_of_right _ ((hiff q (hShb q hq) (hShU q hq)).2 (by simp [q]))
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).eventually
      (Ioi_mem_nhds (show 0 < s * s from mul_self_pos.2 hs))
    have hcS : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Sh :=
      hc.continuousAt.preimage_mem_nhds ((show c 0 = q by simp [c, q]) ▸ hSho.mem_nhds hq)
    have hpos : ∀ (I : Set ℝ) [NeBot (𝓝[I] (0 : ℝ))], I ⊆ {0}ᶜ →
        ∃ t ∈ I, c t ∈ Sh ∧ 0 < (s * h (c t)) / t ∧ |t| < 1 := fun I _ hI => by
      obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hslope.filter_mono (nhdsWithin_mono _ hI)).and
        (hcS.filter_mono nhdsWithin_le_nhds)).and ((Metric.eventually_nhds_iff.2
          ⟨1, one_pos, fun t ht => ht⟩ : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < 1).filter_mono
            nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
      refine ⟨t, h4, h2, ?_, by simpa [Real.dist_eq] using h3⟩
      simpa [slope_def_field, h0] using h1
    have hpc : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioi 0 → IsPreconnected
        ((fun w : ℝ × ℂ × ℝ => (w.1 • w.2.1, w.2.2)) ''
          (J ×ˢ sphere (0 : ℂ) 1 ×ˢ Ioo (1 : ℝ) 3)) := fun J hJ _ =>
      (hJ.prod ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod
        isPreconnected_Ioo)).image _ (by fun_prop : Continuous _).continuousOn
    have hside : ∀ J : Set ℝ, IsPreconnected J → J ⊆ Ioo (1 - δ) (1 + δ) → (1 : ℝ) ∉ J →
        ∀ p ∈ Sh, ‖p.1‖ ∈ J → ∀ p' ∈ Sh, ‖p'.1‖ ∈ J → 0 < s * h p → 0 < s * h p' := by
      intro J hJ hJδ hJ1 p hp hpJ p' hp' hp'J hpos
      set T := (fun w : ℝ × ℂ × ℝ => (w.1 • w.2.1, w.2.2)) ''
          (J ×ˢ sphere (0 : ℂ) 1 ×ˢ Ioo (1 : ℝ) 3)
      have hT : ∀ q ∈ Sh, ‖q.1‖ ∈ J → q ∈ T := fun q hq hqJ => by
        have hn : 0 < ‖q.1‖ := by linarith [(hJδ hqJ).1]
        refine ⟨(‖q.1‖, ‖q.1‖⁻¹ • q.1, q.2), ⟨hqJ, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']), hq.2⟩, ?_⟩
        simp only [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have hTS : ∀ q ∈ T, q ∈ Sh ∧ ‖q.1‖ ∈ J := by
        rintro _ ⟨⟨r, x, z⟩, ⟨hr, hx, hz⟩, rfl⟩
        have hn : ‖r • x‖ = r := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 hx, mul_one,
            Real.norm_of_nonneg (by linarith [(hJδ hr).1])]
        exact ⟨⟨by change |‖r • x‖ - 1| < δ; rw [hn, abs_lt]; constructor <;>
          linarith [(hJδ hr).1, (hJδ hr).2], hz⟩, by rw [hn]; exact hr⟩
      by_contra hneg
      obtain ⟨q, hq, hq0⟩ := (hpc J hJ fun r hr => show (0 : ℝ) < r by
        linarith [(hJδ hr).1]).intermediate_value (hT p' hp' hp'J) (hT p hp hpJ)
        (continuousOn_const.mul (hh.continuousOn.mono fun q hq => (hTS q hq).1))
        ⟨not_lt.1 hneg, hpos.le⟩
      obtain ⟨hqS, hqJ⟩ := hTS q hq
      have : h q = 0 := (mul_eq_zero.1 hq0).resolve_left hs
      exact hJ1 ((hiff q (hShb q hqS) (hShU q hqS)).1 this ▸ hqJ)
    refine ⟨s, hs, fun p hp h1 => ?_, fun p hp h1 => ?_⟩
    · obtain ⟨t, ht, htS, htp, ht1⟩ := hpos (Ioi 0) fun t ht => (ne_of_gt ht)
      have ht0 : (0 : ℝ) < t := ht
      have hn : ‖(c t).1‖ = 1 + t := by
        simp only [c]
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      refine hside (Ioo 1 (1 + δ)) isPreconnected_Ioo (Ioo_subset_Ioo (by linarith) le_rfl)
        (by simp) (c t) htS ⟨by linarith,
          by linarith [(abs_lt.1 (show |‖(c t).1‖ - 1| < δ from htS.1)).2]⟩ p hp
        ⟨h1, by linarith [(abs_lt.1 (show |‖p.1‖ - 1| < δ from hp.1)).2]⟩ ?_
      have := mul_pos htp ht0
      rwa [div_mul_cancel₀ _ ht0.ne'] at this
    · obtain ⟨t, ht, htS, htp, ht1⟩ := hpos (Iio 0) fun t ht => (ne_of_lt ht)
      have ht0 : t < (0 : ℝ) := ht
      have hn : ‖(c t).1‖ = 1 + t := by
        simp only [c]
        rw [show (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [(abs_lt.1 ht1).1])]
      have hneg : s * h (c t) < 0 := by
        have := mul_neg_of_pos_of_neg htp ht0
        rwa [div_mul_cancel₀ _ ht0.ne] at this
      rcases lt_trichotomy (s * h p) 0 with hlt | heq | hgt
      · exact hlt
      · exact absurd ((hiff p (hShb p hp) (hShU p hp)).1 ((mul_eq_zero.1 heq).resolve_left hs))
          h1.ne
      · refine absurd (hside (Ioo (1 - δ) 1) isPreconnected_Ioo (Ioo_subset_Ioo le_rfl
          (by linarith)) (by simp) p hp
          ⟨by linarith [(abs_lt.1 (show |‖p.1‖ - 1| < δ from hp.1)).1], h1⟩ (c t) htS
          ⟨by linarith [(abs_lt.1 (show |‖(c t).1‖ - 1| < δ from htS.1)).1], by linarith⟩ hgt)
          hneg.not_gt
  -- the blended function in the box
  set β : ℝ → ℝ := fun z => Real.smoothTransition (z - 3 / 2)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hβ0 : ∀ z ≤ (3 / 2 : ℝ), β z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ z, (5 / 2 : ℝ) ≤ z → β z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set g : ℂ × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 - capProfile (-p.2)
  have hg : ContDiff ℝ ∞ g := ((contDiff_norm_sq ℝ).comp contDiff_fst).sub
    (contDiff_capProfile.comp contDiff_snd.neg)
  set G : ℂ × ℝ → ℝ := fun p => (1 - β p.2) * g p + β p.2 * (s * h p)
  set Vm : Set (ℂ × ℝ) := ball 0 (1 + δ) ×ˢ Ioo (-5 : ℝ) (7 / 5) ∪
    {p | |‖p.1‖ - 1| < δ} ∩ Prod.snd ⁻¹' Ioo (-5 : ℝ) 3
  have hVo : IsOpen Vm := (isOpen_ball.prod isOpen_Ioo).union
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_Ioo.preimage continuous_snd))
  have hVb : Vm ⊆ cutBox ε := by
    rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨mem_closedBall_zero_iff.2 (by linarith [mem_ball_zero_iff.1 h1]), h2.le,
        by linarith⟩
    · exact ⟨mem_closedBall_zero_iff.2
        (by linarith [(abs_lt.1 (show |‖p.1‖ - 1| < δ from h1)).2]), h2.le, by linarith⟩
  have hVS : ∀ p ∈ Vm, 3 / 2 ≤ p.2 → p ∈ Sh := by
    rintro p (⟨-, -, h3⟩ | ⟨h1, -, h3⟩) hz
    · linarith
    · exact ⟨h1, by change 1 < p.2; linarith, h3⟩
  have hlow : ∀ p : ℂ × ℝ, p.2 < 3 / 2 → G =ᶠ[𝓝 p] g := fun p hp => by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp)] with x hx
    simp [G, hβ0 x.2 (le_of_lt hx)]
  have hGs : ∀ p ∈ Vm, ContDiffAt ℝ ∞ G p := fun p hp => by
    rcases lt_or_ge p.2 (3 / 2) with hz | hz
    · exact hg.contDiffAt.congr_of_eventuallyEq (hlow p hz)
    · exact ((contDiffAt_const.sub (hβ.comp contDiff_snd).contDiffAt).mul hg.contDiffAt).add
        ((hβ.comp contDiff_snd).contDiffAt.mul
          (contDiffAt_const.mul (hh.contDiffAt (hSho.mem_nhds (hVS p hp hz)))))
  have hgz : ∀ p : ℂ × ℝ, 0 < p.2 → g p = ‖p.1‖ ^ 2 - 1 := fun p hp => by
    simp only [g]; rw [capProfile_of_nonpos (by linarith)]
  have hG0 : ∀ p ∈ Vm, G p = 0 ↔ p ∈ capBelow 0 ∪ cylinder (Ioo 0 3) := by
    intro p hp
    have hz3 : p.2 < 3 := by rcases hp with hp | hp <;> [linarith [hp.2.2]; exact hp.2.2]
    rcases lt_or_ge p.2 (3 / 2) with hz | hz
    · rw [(hlow p hz).eq_of_nhds]
      rcases le_or_gt p.2 0 with hz0 | hz0
      · simp only [g, sub_eq_zero, mem_union, cylinder, mem_ofPred_eq, mem_Ioo]
        constructor
        · intro e; exact Or.inl ⟨hz0, by rw [zero_sub]; exact e⟩
        · rintro (⟨-, e⟩ | ⟨-, h1, -⟩)
          · rwa [zero_sub] at e
          · linarith
      · rw [hgz p hz0, sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
        exact ⟨fun e => Or.inr ⟨e, hz0, hz3⟩, fun e => e.elim (fun e => absurd e.1 (by linarith))
          fun e => e.1⟩
    · have hS := hVS p hp hz
      have hz0 : (0 : ℝ) < p.2 := by linarith
      have hb0 : 0 ≤ β p.2 := Real.smoothTransition.nonneg _
      have hb1 : β p.2 ≤ 1 := Real.smoothTransition.le_one _
      constructor
      · intro e
        refine Or.inr ⟨?_, hz0, hz3⟩
        by_contra hne
        simp only [G, hgz p hz0] at e
        rcases Ne.lt_or_gt hne with hlt | hgt
        · have h2 := hin p hS hlt
          have h3 : ‖p.1‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg p.1]
          rcases hb0.lt_or_eq with hb | hb
          · nlinarith [mul_neg_of_pos_of_neg hb h2]
          · rw [← hb] at e; linarith
        · have h2 := hout p hS hgt
          have h3 : 0 < ‖p.1‖ ^ 2 - 1 := by nlinarith
          rcases hb0.lt_or_eq with hb | hb
          · nlinarith [mul_pos hb h2]
          · rw [← hb] at e; linarith
      · rintro (e | e)
        · exact absurd e.1 (by linarith)
        · simp only [G, hgz p hz0, e.1, (hiff p (hShb p hS) (hShU p hS)).2 e.1, h]
          ring
  have hGd : ∀ p ∈ Vm, G p = 0 → fderiv ℝ G p ≠ 0 := by
    intro p hp h0 hd
    have hline : ∀ {v : ℂ × ℝ} {d : ℝ},
        HasDerivAt (fun t : ℝ => G (p + t • v)) d 0 → d = 0 := fun {v d} hv => by
      have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have h2 := ((hGs p hp).differentiableAt (by simp)).hasFDerivAt
      rw [hd] at h2
      have h3 := (show HasFDerivAt G 0 (p + (0 : ℝ) • v) by simpa using h2).comp_hasDerivAt 0 h1
      simpa using hv.unique h3
    rcases eq_or_ne p.1 0 with hp1 | hp1
    · -- the top of the cap
      rcases (hG0 p hp).1 h0 with hcap | hcy
      · have hz1 : capProfile (0 - p.2) = 0 := by rw [← hcap.2, hp1]; simp
        have hz : p.2 = -1 := by
          rw [capProfile_eq_mul, mul_eq_zero] at hz1
          linarith [hz1.resolve_right (capFactor_pos _).ne']
        have hev := hlow p (by rw [hz]; norm_num)
        have hD : HasDerivAt (fun t : ℝ => g (p + t • ((0 : ℂ), (1 : ℝ))))
            (deriv capProfile 1) 0 := by
          have e : (fun t : ℝ => g (p + t • ((0 : ℂ), (1 : ℝ)))) =
              fun t => 0 - capProfile (1 - t) := funext fun t => by
            simp [g, hp1, hz]
            ring_nf
          rw [e]
          have h1 := (contDiff_capProfile.differentiable (by simp) ((1 : ℝ) - 0)).hasDerivAt.comp
            (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub 1)
          simpa [comp_def] using h1.const_sub 0
        refine (deriv_capProfile_neg zero_lt_one).ne (hline (v := ((0 : ℂ), (1 : ℝ))) ?_)
        exact hD.congr_of_eventuallyEq ((hev.comp_tendsto
          (Continuous.tendsto' (by fun_prop) _ _ (by simp))).trans (EventuallyEq.refl _ _))
      · exact absurd hcy.1 (by rw [hp1]; simp)
    · -- along the radius
      set v : ℂ × ℝ := (p.1, 0)
      have hv1 : ∀ t : ℝ, (p + t • v).2 = p.2 := fun t => by simp [v]
      have hgv : HasDerivAt (fun t : ℝ => g (p + t • v)) (2 * ‖p.1‖ ^ 2) 0 := by
        have e : (fun t : ℝ => g (p + t • v)) =
            fun t => (1 + t) ^ 2 * ‖p.1‖ ^ 2 - capProfile (-p.2) := funext fun t => by
          simp only [g, hv1]
          have e : (p + t • v).1 = (1 + t) • p.1 := by simp [v, add_smul]
          rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [e]
        simpa [mul_assoc] using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const
          (‖p.1‖ ^ 2)).sub_const (capProfile (-p.2))
      have hn : 0 < ‖p.1‖ := norm_pos_iff.2 hp1
      rcases lt_or_ge p.2 (3 / 2) with hz | hz
      · have h2 := hline (v := v) (hgv.congr_of_eventuallyEq
          ((hlow p hz).comp_tendsto (Continuous.tendsto' (by fun_prop) _ _ (by simp))))
        nlinarith
      · have hz0 : (0 : ℝ) < p.2 := by linarith
        have hn1 : ‖p.1‖ = 1 := ((hG0 p hp).1 h0).elim (fun e => absurd e.1 (by linarith))
          fun e => e.1
        have hS := hVS p hp hz
        set D := fderiv ℝ h p v
        have hhv : HasDerivAt (fun t : ℝ => s * h (p + t • v)) (s * D) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
          exact ((by simpa using hhd p hS :
            HasFDerivAt h (fderiv ℝ h p) (p + (0 : ℝ) • v)).comp_hasDerivAt 0 h1).const_mul s
        have hD0 : s * D ≠ 0 := mul_ne_zero hs0 (hrad p hn1 ⟨by linarith, hS.2.2⟩)
        have hD1 : 0 ≤ s * D := by
          refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hhv).mono_left
            (nhdsWithin_mono _ (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))) ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            ((Continuous.tendsto' (by fun_prop : Continuous fun t : ℝ => p + t • v) 0 p
              (by simp)).eventually (hSho.mem_nhds hS))] with t ht htS
          have ht0 : (0 : ℝ) < t := ht
          have hh0 : h (p + (0 : ℝ) • v) = 0 := by
            rw [zero_smul, add_zero]
            exact (hiff p (hShb p hS) (hShU p hS)).2 hn1
          rw [slope_def_field]
          simp only [hh0, mul_zero, sub_zero]
          refine div_nonneg (hout _ htS ?_).le ht0.le
          have e : (p + t • v).1 = (1 + t) • p.1 := by simp [v, add_smul]
          rw [e, norm_smul, hn1, Real.norm_of_nonneg (by linarith)]
          linarith
        have hfull : HasDerivAt (fun t : ℝ => G (p + t • v))
            ((1 - β p.2) * (2 * ‖p.1‖ ^ 2) + β p.2 * (s * D)) 0 := by
          simp only [G, hv1]
          exact (hgv.const_mul _).add (hhv.const_mul _)
        have h2 := hline hfull
        have hb0 : 0 ≤ β p.2 := Real.smoothTransition.nonneg _
        have hb1 : β p.2 ≤ 1 := Real.smoothTransition.le_one _
        rw [hn1] at h2
        rcases hb0.lt_or_eq with hb | hb
        · nlinarith [mul_pos hb (lt_of_le_of_ne hD1 hD0.symm)]
        · rw [← hb] at h2; linarith
  -- the global function
  set R : Set (ℂ × ℝ) := cutBox ε ∩ {p | p.2 ≤ 27 / 10}
  have hR : IsCompact R :=
    (isCompact_cutBox ε).inter_right (isClosed_le continuous_snd continuous_const)
  set U' : Set N := U \ (D' ∪ κ '' R)
  have hU' : IsOpen U' := hU.sdiff (hD'.union (hR.image_of_continuousOn
    (κ.continuousOn.mono (inter_subset_left.trans hbox))).isClosed)
  have hVκ : IsOpen (κ '' Vm) := κ.isOpen_image_of_subset_source hVo (hVb.trans hbox)
  classical
  set F : N → ℝ := fun y => if y ∈ κ '' Vm then G (κ.symm y) else s * f y
  have hFV : ∀ p ∈ Vm, F =ᶠ[𝓝 (κ p)] G ∘ κ.symm := fun p hp => by
    filter_upwards [hVκ.mem_nhds (mem_image_of_mem κ hp)] with y hy
    simp only [F, comp_apply]
    rw [if_pos hy]
  have hFU : ∀ y ∈ U', F =ᶠ[𝓝 y] fun x => s * f x := fun y hy => by
    filter_upwards [hU'.mem_nhds hy] with x hx
    simp only [F]
    split_ifs with hV
    · obtain ⟨p, hp, rfl⟩ := hV
      have hz : 27 / 10 < p.2 :=
        not_le.1 fun hz => hx.2 (Or.inr ⟨p, ⟨hVb hp, hz⟩, rfl⟩)
      rw [κ.left_inv (hbox (hVb hp))]
      simp [G, hβ1 p.2 (by linarith), h]
    · rfl
  have hFκ : ∀ p ∈ Vm, F (κ p) = G p := fun p hp => by
    rw [(hFV p hp).eq_of_nhds, comp_apply, κ.left_inv (hbox (hVb hp))]
  refine ⟨U' ∪ κ '' Vm, F, hU'.union hVκ, ?_, ?_, ?_⟩
  · rintro y (hy | ⟨p, hp, rfl⟩)
    · exact ((contMDiffAt_const.mul (hf.contMDiffAt (hU.mem_nhds hy.1))).congr_of_eventuallyEq
        (hFU y hy)).contMDiffWithinAt
    · refine (ContMDiffAt.congr_of_eventuallyEq ?_ (hFV p hp)).contMDiffWithinAt
      have hG' : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ G (κ.symm (κ p)) := by
        rw [κ.left_inv (hbox (hVb hp))]
        exact (hGs p hp).contMDiffAt
      exact hG'.comp (κ p) (hκ'.contMDiffAt (κ.open_target.mem_nhds
        (κ.map_source (hbox (hVb hp)))))
  · rintro y (hy | ⟨p, hp, rfl⟩) h0
    · rw [(hFU y hy).eq_of_nhds] at h0
      have hfd := (hf.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)
      rw [(hFU y hy).mfderiv_eq,
        show (fun x => s * f x) = s • f from rfl, (hfd.hasMFDerivAt.const_smul s).mfderiv]
      exact smul_ne_zero hs0 (hr y hy.1 ((mul_eq_zero.1 h0).resolve_left hs0))
    · have hps := hbox (hVb hp)
      rw [hFκ p hp] at h0
      refine mfderiv_comp_ne_zero (e := κ.symm) hκ' hκ (κ.map_source hps) (hFV p hp) ?_ ?_ <;>
        rw [κ.left_inv hps]
      · exact ((hGs p hp).differentiableAt (by simp)).mdifferentiableAt
      · rw [mfderiv_eq_fderiv]; exact hGd p hp h0
  -- the zeros
  ext y
  constructor
  · rintro (hy | ⟨p, hp, rfl⟩)
    · by_cases hyR : y ∈ κ '' R
      · obtain ⟨p, ⟨hpb, hpz⟩, rfl⟩ := hyR
        obtain ⟨h1, h2⟩ := (hDb p hpb).1 hy
        have hpV : p ∈ Vm := Or.inr
          ⟨by change |‖p.1‖ - 1| < δ; rw [h1, sub_self, abs_zero]; exact hδ,
          by change -5 < p.2; linarith [h2.1],
          by change p.2 < 3; linarith [show p.2 ≤ 27 / 10 from hpz]⟩
        refine ⟨Or.inr (mem_image_of_mem _ hpV), ?_⟩
        rw [hFκ p hpV, hG0 p hpV]
        rcases h2.1.lt_or_eq with hz | hz
        · exact Or.inr ⟨h1, hz, by linarith [show p.2 ≤ 27 / 10 from hpz]⟩
        · exact Or.inl ⟨hz.ge, by rw [← hz, h1, sub_zero, capProfile_of_nonpos le_rfl]; simp⟩
      · have hyD' : y ∉ D' := fun h' => hyR (by
          obtain ⟨p, hp, rfl⟩ := hDD' ⟨hy, h'⟩
          have hz : p.2 = 0 := hp.2
          exact ⟨p, ⟨mem_cutBox hε.le hp.1.le (by linarith) (by linarith),
            show p.2 ≤ 27 / 10 by linarith⟩, rfl⟩)
        have hyU : y ∈ U' := ⟨hZU (hZD ▸ Or.inl hy), fun h' => h'.elim hyD' hyR⟩
        refine ⟨Or.inl hyU, ?_⟩
        rw [(hFU y hyU).eq_of_nhds, (hZeq.subset (hZD ▸ Or.inl hy)).2, mul_zero]
    · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hp
      have hpV : p ∈ Vm := Or.inl ⟨mem_ball_zero_iff.2 (by linarith),
        by linarith [hz.1], by linarith [hz.2]⟩
      exact ⟨Or.inr (mem_image_of_mem _ hpV), by rw [hFκ p hpV, hG0 p hpV]; exact Or.inl hp⟩
  · rintro ⟨hy | ⟨p, hp, rfl⟩, h0⟩
    · rw [(hFU y hy).eq_of_nhds] at h0
      have hyZ : y ∈ Z := hZeq ▸ ⟨hy.1, (mul_eq_zero.1 h0).resolve_left hs0⟩
      rcases hZD ▸ hyZ with hyD | hyD
      · exact Or.inl hyD
      · exact absurd (Or.inl hyD) hy.2
    · rw [hFκ p hp, hG0 p hp] at h0
      rcases h0 with h0 | h0
      · exact Or.inr (mem_image_of_mem _ h0)
      · exact Or.inl ((hDb p (hVb hp)).2 ⟨h0.1, h0.2.1.le, by linarith [h0.2.2]⟩)

/-- A disc of a level sphere cut by the middle circle of a box is an upper half, free of the
middle of the box, which closed off by the cap below it is a level sphere. -/
theorem exists_cappedHalf (hε : 0 < ε) (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ κ.source)
    (hκ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target) (hbox : cutBox ε ⊆ κ.source)
    {Z D D' : Set N} (hZ : IsLevelSphere Z)
    (hcyl : ∀ p ∈ cutBox ε, κ p ∈ Z ↔ ‖p.1‖ = 1) {a : Canon.planeDisc → N} (ha : IsEmbedding a)
    (haD : range a = D) (har : a '' {p | ‖p.1‖ = 1} = κ '' cylinder {0}) (hD' : IsClosed D')
    (hZD : Z = D ∪ D') (hDD' : D ∩ D' ⊆ κ '' cylinder {0})
    (hDb : ∀ p ∈ cutBox ε, κ p ∈ D ↔ p ∈ cylinder (Icc 0 5)) :
    ∃ P : Set N, IsCompact P ∧ P ⊆ D ∧ Disjoint P (κ '' cylinder {0}) ∧
      D = P ∪ κ '' cylinder (Icc 0 2) ∧ (∀ p ∈ cutBox ε, κ p ∈ P ↔ p ∈ cylinder (Icc 2 5)) ∧
      IsLevelSphere (P ∪ κ '' capBelow 2) := by
  have hL := isLevelSphere_disc_union_cap hε hκ hκ' hbox hZ hcyl ha haD har hD' hZD hDD' hDb
  set O : Set (ℂ × ℝ) := ball 0 (1 + ε) ×ˢ Ioo (-5 : ℝ) 2
  have hOb : O ⊆ cutBox ε := fun p hp =>
    ⟨ball_subset_closedBall hp.1, hp.2.1.le, by linarith [hp.2.2]⟩
  have hD : IsCompact D := haD ▸ isCompact_range ha.continuous
  have hPb : ∀ p ∈ cutBox ε, κ p ∈ D \ κ '' O ↔ p ∈ cylinder (Icc 2 5) := fun p hp => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨hn, hz⟩ := (hDb p hp).1 h1
      refine ⟨hn, ?_, hz.2⟩
      by_contra hlt
      exact h2 ⟨p, ⟨mem_ball_zero_iff.2 (by linarith), by linarith [hz.1], not_le.1 hlt⟩, rfl⟩
    · rintro ⟨hn, hz⟩
      refine ⟨(hDb p hp).2 ⟨hn, by linarith [hz.1], hz.2⟩, fun ⟨q, hq, hqp⟩ => ?_⟩
      obtain rfl := κ.injOn (hbox (hOb hq)) (hbox hp) hqp
      linarith [hq.2.2, hz.1]
  have hdec : D = D \ κ '' O ∪ κ '' cylinder (Icc 0 2) := by
    ext y
    constructor
    · intro hy
      by_cases hy' : y ∈ κ '' O
      · obtain ⟨p, hp, rfl⟩ := hy'
        obtain ⟨hn, hz⟩ := (hDb p (hOb hp)).1 hy
        exact Or.inr ⟨p, ⟨hn, hz.1, hp.2.2.le⟩, rfl⟩
      · exact Or.inl ⟨hy, hy'⟩
    · rintro (hy | ⟨p, hp, rfl⟩)
      · exact hy.1
      · exact (hDb p (mem_cutBox hε.le hp.1.le (by linarith [hp.2.1]) (by linarith [hp.2.2]))).2
          ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
  refine ⟨D \ κ '' O, hD.diff (κ.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo)
    (hOb.trans hbox)), sdiff_subset, disjoint_left.2 ?_, hdec, hPb, ?_⟩
  · rintro y hy ⟨p, ⟨hn, hz⟩, rfl⟩
    have hz : p.2 = 0 := hz
    exact hy.2 ⟨p, ⟨mem_ball_zero_iff.2 (by linarith), by linarith, by linarith⟩, rfl⟩
  -- raise the disc and its cap by two
  obtain ⟨χ, hχ, hχin, hχout, hχb⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, ‖x‖ ≤ 1 → χ x = 2) ∧ (∀ x, 1 + ε ≤ ‖x‖ → χ x = 0) ∧ ∀ x, |χ x| ≤ 2 := by
    let b : ContDiffBump (0 : ℂ) := ⟨1, 1 + ε, one_pos, by linarith⟩
    refine ⟨fun x => 2 * b x, contDiff_const.mul b.contDiff, fun x hx => ?_, fun x hx => ?_,
      fun x => ?_⟩
    · change 2 * b x = _
      rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx), mul_one]
    · change 2 * b x = _
      rw [b.zero_of_le_dist (by simpa [b] using hx), mul_zero]
    · change |2 * b x| ≤ _
      rw [abs_of_nonneg (mul_nonneg (by norm_num) b.nonneg)]
      linarith [b.le_one (x := x)]
  obtain ⟨T, hT1, hTm, hT2, hT3⟩ := exists_diffeomorph_shift hχ (S := 2) hχb
    (l := -9 / 2) (a := -2) (b := 21 / 10) (u := 9 / 2) (by norm_num) (by norm_num)
  have hTbox : ∀ p ∉ cutBox ε, T p = p := fun p hp => by
    refine hT3 p.1 p.2 ?_
    by_cases h : ‖p.1‖ < 1 + ε
    · exact Or.inr fun hm => hp ⟨mem_closedBall_zero_iff.2 h.le,
        by linarith [hm.1], by linarith [hm.2]⟩
    · exact Or.inl (hχout _ (not_lt.1 h))
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_diffeomorph_transplant hκ hκ' T (isCompact_cutBox ε) hbox hTbox
  have hmove : ∀ (x : ℂ) (z : ℝ), ‖x‖ ≤ 1 → z ∈ Icc (-1 : ℝ) 0 → T (x, z) = (x, z + 2) :=
    fun x z hx hz => by
      rw [hT2 x z ⟨by linarith [hz.1], by linarith [hz.2]⟩
        (by rw [hχin x hx]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩), hχin x hx]
  have hcylT : ∀ x : ℂ, ‖x‖ = 1 → ∀ z, ((T (x, z)).2 ∈ Icc (2 : ℝ) 5 ↔ z ∈ Icc (0 : ℝ) 5) := by
    intro x hx z
    have e1 : (T (x, 0)).2 = 2 := by
      rw [hmove x 0 hx.le ⟨by norm_num, le_rfl⟩]; norm_num
    have e2 : (T (x, 5)).2 = 5 := by rw [hT3 x 5 (Or.inr fun hm => by linarith [hm.2])]
    constructor
    · intro h
      exact ⟨(hTm x).le_iff_le.1 (show (T (x, 0)).2 ≤ (T (x, z)).2 by rw [e1]; exact h.1),
        (hTm x).le_iff_le.1 (show (T (x, z)).2 ≤ (T (x, 5)).2 by rw [e2]; exact h.2)⟩
    · intro h
      exact ⟨e1 ▸ (hTm x).monotone h.1, e2 ▸ (hTm x).monotone h.2⟩
  have hTimg : T '' (cylinder (Icc 0 5) ∪ capBelow 0) = cylinder (Icc 2 5) ∪ capBelow 2 := by
    ext y
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · exact Or.inl ⟨by rw [hT1]; exact hw.1, (hcylT w.1 hw.1 w.2).2 hw.2⟩
      · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hw
        refine Or.inr ?_
        rw [← Prod.mk.eta (p := w), hmove w.1 w.2 hn ⟨by linarith [hz.1], hz.2⟩]
        refine ⟨by linarith [hz.2], ?_⟩
        change ‖w.1‖ ^ 2 = _
        rw [hw.2]; congr 1; ring
    · rintro (hy | hy)
      · obtain ⟨w, hw⟩ : ∃ w, T w = y := T.surjective y
        have e : w.1 = y.1 := by rw [← hw, hT1]
        refine ⟨w, Or.inl ⟨e ▸ hy.1, (hcylT w.1 (e ▸ hy.1) w.2).1 ?_⟩, hw⟩
        rw [Prod.mk.eta, hw]; exact hy.2
      · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hy
        refine ⟨(y.1, y.2 - 2), Or.inr ⟨by linarith [hz.2], ?_⟩, ?_⟩
        · change ‖y.1‖ ^ 2 = _
          rw [hy.2]; congr 1; ring
        · rw [hmove _ _ hn ⟨by linarith [hz.1], by linarith [hz.2]⟩, sub_add_cancel]
  have hsub : cylinder (Icc 0 5) ∪ capBelow 0 ⊆ cutBox ε := by
    rintro p (hp | hp)
    · exact mem_cutBox hε.le hp.1.le (by linarith [hp.2.1]) hp.2.2
    · obtain ⟨hz, hn⟩ := mem_capBelow_bounds hp
      exact mem_cutBox hε.le hn (by linarith [hz.1]) (by linarith [hz.2])
  have hD0 : D ∪ κ '' capBelow 0 =
      D \ κ '' cutBox ε ∪ κ '' (cylinder (Icc 0 5) ∪ capBelow 0) := by
    ext y
    constructor
    · rintro (hy | ⟨p, hp, rfl⟩)
      · by_cases hy' : y ∈ κ '' cutBox ε
        · obtain ⟨p, hp, rfl⟩ := hy'
          exact Or.inr ⟨p, Or.inl ((hDb p hp).1 hy), rfl⟩
        · exact Or.inl ⟨hy, hy'⟩
      · exact Or.inr ⟨p, Or.inr hp, rfl⟩
    · rintro (hy | ⟨p, hp | hp, rfl⟩)
      · exact Or.inl hy.1
      · exact Or.inl ((hDb p (hsub (Or.inl hp))).2 hp)
      · exact Or.inr ⟨p, hp, rfl⟩
  convert hL.image Ψ using 1
  rw [hD0, image_union, image_congr (g := id) fun y hy => hΨ' y hy.2, image_id, ← image_comp,
    image_congr (f := Ψ ∘ κ) (g := κ ∘ T) fun p hp => hΨ p (hbox (hsub hp)), image_comp, hTimg]
  ext y
  constructor
  · rintro (hy | ⟨p, hp, rfl⟩)
    · by_cases hy' : y ∈ κ '' cutBox ε
      · obtain ⟨p, hp, rfl⟩ := hy'
        exact Or.inr ⟨p, Or.inl ((hPb p hp).1 hy), rfl⟩
      · exact Or.inl ⟨hy.1, hy'⟩
    · exact Or.inr ⟨p, Or.inr hp, rfl⟩
  · rintro (hy | ⟨p, hp | hp, rfl⟩)
    · exact Or.inl ⟨hy.1, fun h' => hy.2 (image_mono hOb h')⟩
    · exact Or.inl ((hPb p (mem_cutBox hε.le hp.1.le (by linarith [hp.2.1]) hp.2.2)).2 hp)
    · exact Or.inr ⟨p, hp, rfl⟩

/-- The middle circle of a box met in the cylinder cuts a level sphere into two halves, each of
which closed off by a cap in the box is a level sphere. -/
theorem IsLevelSphere.exists_cappedHalves {Z : Set N} (hZ : IsLevelSphere Z) (hε : 0 < ε)
    (hκ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ κ.source)
    (hκ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ.symm κ.target) (hbox : cutBox ε ⊆ κ.source)
    (hcyl : ∀ p ∈ cutBox ε, κ p ∈ Z ↔ ‖p.1‖ = 1) :
    ∃ P Q : Set N, IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧
      Z = P ∪ κ '' cylinder (Icc (-2) 2) ∪ Q ∧
      (∀ p ∈ cutBox ε, κ p ∈ P ↔ p ∈ cylinder (Icc 2 5)) ∧
      (∀ p ∈ cutBox ε, κ p ∈ Q ↔ p ∈ cylinder (Icc (-5) (-2))) ∧
      IsLevelSphere (P ∪ κ '' capBelow 2) ∧ IsLevelSphere (Q ∪ κ '' capAbove (-2)) := by
  obtain ⟨eS⟩ := hZ.nonempty_homeomorph
  let γ : Circle → N := fun z => κ ((z : ℂ), (0 : ℝ))
  have hγb : ∀ z : Circle, ((z : ℂ), (0 : ℝ)) ∈ cutBox ε := fun z =>
    mem_cutBox hε.le (Circle.norm_coe z).le (by norm_num) (by norm_num)
  have hγr : range γ = κ '' cylinder {0} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨((z : ℂ), (0 : ℝ)), ⟨Circle.norm_coe z, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩,
        congrArg κ (Prod.ext rfl (show (0 : ℝ) = p.2 from h2.symm))⟩
  obtain ⟨f, g, hf, hg, hfr, hgr, hint, hunion⟩ := exists_discs_of_homeomorph_sphere eS
    (γ := γ) (κ.continuousOn.comp_continuous (by fun_prop) fun z => hbox (hγb z))
    (fun a b hab => Subtype.ext (congrArg Prod.fst (κ.injOn (hbox (hγb a)) (hbox (hγb b)) hab)))
    (range_subset_iff.2 fun z => (hcyl _ (hγb z)).2 (Circle.norm_coe z))
  rw [hγr] at hfr hgr hint
  -- the two halves of the cylinder
  set Jp : Set (ℂ × ℝ) := sphere (0 : ℂ) 1 ×ˢ Ioc (0 : ℝ) 5
  set Jm : Set (ℂ × ℝ) := sphere (0 : ℂ) 1 ×ˢ Ico (-5 : ℝ) 0
  have hJpb : Jp ⊆ cutBox ε := fun p hp => mem_cutBox hε.le
    (mem_sphere_zero_iff_norm.1 hp.1).le (by linarith [hp.2.1]) hp.2.2
  have hJmb : Jm ⊆ cutBox ε := fun p hp => mem_cutBox hε.le
    (mem_sphere_zero_iff_norm.1 hp.1).le hp.2.1 (by linarith [hp.2.2])
  have hγJ : ∀ p ∈ cutBox ε, p.2 ≠ 0 → κ p ∉ κ '' cylinder {0} := fun p hp hz ⟨q, hq, hqp⟩ => by
    obtain rfl := κ.injOn (hbox (mem_cutBox hε.le hq.1.le
      (by linarith [show q.2 = 0 from hq.2]) (by linarith [show q.2 = 0 from hq.2]))) (hbox hp) hqp
    exact hz hq.2
  have hside : ∀ J : Set (ℂ × ℝ), IsPreconnected J → J ⊆ cutBox ε →
      (∀ p ∈ J, ‖p.1‖ = 1 ∧ p.2 ≠ 0) → κ '' J ⊆ (range g)ᶜ ∨ κ '' J ⊆ (range f)ᶜ := by
    intro J hJ hJb hJ1
    refine isPreconnected_iff_subset_of_disjoint.1
      (hJ.image κ (κ.continuousOn.mono (hJb.trans hbox))) _ _
      (isCompact_range hg.continuous).isClosed.isOpen_compl
      (isCompact_range hf.continuous).isClosed.isOpen_compl ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      exact hγJ p (hJb hp) (hJ1 p hp).2 (hint ⟨h.2, h.1⟩)
    · refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨p, hp, rfl⟩, h1, h2⟩
      exact (hunion.superset ((hcyl p (hJb hp)).2 (hJ1 p hp).1)).elim h2 h1
  -- not both halves are off one disc, which comes in to its rim
  have hboth : ∀ b : Canon.planeDisc → N, IsEmbedding b →
      b '' {p | ‖p.1‖ = 1} = κ '' cylinder {0} → range b ⊆ Z →
      κ '' Jp ⊆ (range b)ᶜ → κ '' Jm ⊆ (range b)ᶜ → False := by
    intro b hb hbr hbZ hp hm
    have hq₀ : κ ((1 : ℂ), (0 : ℝ)) ∈ b '' {p | ‖p.1‖ = 1} :=
      hbr ▸ mem_image_of_mem _ ⟨norm_one, rfl⟩
    obtain ⟨q, hq, hqe⟩ := hq₀
    have hopen : IsOpen (κ '' (ball (0 : ℂ) (1 + ε) ×ˢ Ioo (-5 : ℝ) 5)) :=
      κ.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo)
        fun p hp => hbox ⟨ball_subset_closedBall hp.1, hp.2.1.le, hp.2.2.le⟩
    have hqn : ‖q.1‖ = 1 := hq
    let c : Icc (0 : ℝ) 1 → Canon.planeDisc := fun t => ⟨(t : ℝ) • q.1, by
      rw [mem_closedBall_zero_iff, norm_smul, hqn, mul_one, Real.norm_of_nonneg t.2.1]
      exact t.2.2⟩
    have hc : Continuous c := by fun_prop
    have hnhds : (b ∘ c) ⁻¹' (κ '' (ball (0 : ℂ) (1 + ε) ×ˢ Ioo (-5 : ℝ) 5)) ∈
        𝓝 (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) := by
      refine (hb.continuous.comp hc).continuousAt.preimage_mem_nhds (hopen.mem_nhds ?_)
      have e : c ⟨1, zero_le_one, le_rfl⟩ = q := Subtype.ext (one_smul ℝ _)
      change b (c _) ∈ _
      rw [e, hqe]
      exact mem_image_of_mem _ ⟨by simp; linarith, by norm_num⟩
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    have hmem : (1 - min η 1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [min_le_right η 1], by linarith [lt_min hη one_pos]⟩
    have hdist : (⟨_, hmem⟩ : Icc (0 : ℝ) 1) ∈
        ball (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) η := by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonpos (by linarith [lt_min hη one_pos])]
      linarith [min_le_left η 1, lt_min hη one_pos]
    obtain ⟨p, hp', hpe⟩ := hball hdist
    have hpb : p ∈ cutBox ε := ⟨ball_subset_closedBall hp'.1, hp'.2.1.le, hp'.2.2.le⟩
    have hpZ : κ p ∈ Z := hpe ▸ hbZ (mem_range_self _)
    have hpn := (hcyl p hpb).1 hpZ
    have hpr : κ p ∈ range b := hpe ▸ mem_range_self _
    rcases lt_trichotomy p.2 0 with hz | hz | hz
    · exact hm ⟨p, ⟨mem_sphere_zero_iff_norm.2 hpn, hp'.2.1.le, hz⟩, rfl⟩ hpr
    · obtain ⟨r, hr, hre⟩ := hbr.superset
        (mem_image_of_mem κ (show p ∈ cylinder {0} from ⟨hpn, hz⟩))
      rw [hpe] at hre
      have hr' := congrArg (fun w : Canon.planeDisc => ‖w.1‖) (hb.injective hre)
      simp only [c, show ‖r.1‖ = 1 from hr, norm_smul, hqn, mul_one,
        Real.norm_of_nonneg hmem.1] at hr'
      linarith [lt_min hη one_pos]
    · exact hp ⟨p, ⟨mem_sphere_zero_iff_norm.2 hpn, hz, hp'.2.2.le⟩, rfl⟩ hpr
  have hJp : IsPreconnected Jp :=
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod isPreconnected_Ioc
  have hJm : IsPreconnected Jm :=
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).prod isPreconnected_Ico
  have hJp1 : ∀ p ∈ Jp, ‖p.1‖ = 1 ∧ p.2 ≠ 0 := fun p hp =>
    ⟨mem_sphere_zero_iff_norm.1 hp.1, hp.2.1.ne'⟩
  have hJm1 : ∀ p ∈ Jm, ‖p.1‖ = 1 ∧ p.2 ≠ 0 := fun p hp =>
    ⟨mem_sphere_zero_iff_norm.1 hp.1, hp.2.2.ne⟩
  obtain ⟨a, b, ha, hb, har, hbr, habi, habu, hpb, hma⟩ : ∃ a b : Canon.planeDisc → N,
      IsEmbedding a ∧ IsEmbedding b ∧ a '' {p | ‖p.1‖ = 1} = κ '' cylinder {0} ∧
      b '' {p | ‖p.1‖ = 1} = κ '' cylinder {0} ∧ range a ∩ range b ⊆ κ '' cylinder {0} ∧
      range a ∪ range b = Z ∧ κ '' Jp ⊆ (range b)ᶜ ∧ κ '' Jm ⊆ (range a)ᶜ := by
    rcases hside Jp hJp hJpb hJp1 with hp | hp
    · refine ⟨f, g, hf, hg, hfr, hgr, hint, hunion, hp, (hside Jm hJm hJmb hJm1).resolve_left ?_⟩
      exact fun hm => hboth g hg hgr (hunion ▸ subset_union_right) hp hm
    · refine ⟨g, f, hg, hf, hgr, hfr, inter_comm (range f) _ ▸ hint,
        union_comm (range f) _ ▸ hunion,
        hp, (hside Jm hJm hJmb hJm1).resolve_right ?_⟩
      exact fun hm => hboth f hf hfr (hunion ▸ subset_union_left) hp hm
  have hDb : ∀ p ∈ cutBox ε, κ p ∈ range a ↔ p ∈ cylinder (Icc 0 5) := fun p hp => by
    constructor
    · intro h
      have hn := (hcyl p hp).1 (habu ▸ Or.inl h)
      refine ⟨hn, ?_, hp.2.2⟩
      by_contra hz
      exact hma ⟨p, ⟨mem_sphere_zero_iff_norm.2 hn, hp.2.1, not_le.1 hz⟩, rfl⟩ h
    · rintro ⟨hn, hz0, hz5⟩
      rcases hz0.lt_or_eq with hz | hz
      · exact (habu.superset ((hcyl p hp).2 hn)).resolve_right
          (hpb ⟨p, ⟨mem_sphere_zero_iff_norm.2 hn, hz, hz5⟩, rfl⟩)
      · exact image_subset_range _ _
          (har.superset (mem_image_of_mem κ (show p ∈ cylinder {0} from ⟨hn, hz.symm⟩)))
  have hDb' : ∀ p ∈ cutBox ε, κ p ∈ range b ↔ p ∈ cylinder (Icc (-5) 0) := fun p hp => by
    constructor
    · intro h
      have hn := (hcyl p hp).1 (habu ▸ Or.inr h)
      refine ⟨hn, hp.2.1, ?_⟩
      by_contra hz
      exact hpb ⟨p, ⟨mem_sphere_zero_iff_norm.2 hn, not_le.1 hz, hp.2.2⟩, rfl⟩ h
    · rintro ⟨hn, hz5, hz0⟩
      rcases hz0.lt_or_eq with hz | hz
      · exact (habu.superset ((hcyl p hp).2 hn)).resolve_left
          (hma ⟨p, ⟨mem_sphere_zero_iff_norm.2 hn, hz5, hz⟩, rfl⟩)
      · exact image_subset_range _ _
          (hbr.superset (mem_image_of_mem κ (show p ∈ cylinder {0} from ⟨hn, hz⟩)))
  obtain ⟨P, hP, hPD, hPγ, hPe, hPb, hPL⟩ := exists_cappedHalf hε hκ hκ' hbox hZ hcyl ha rfl har
    (isCompact_range hb.continuous).isClosed habu.symm habi hDb
  -- the lower half is the upper one of the box turned over
  let κ₂ : OpenPartialHomeomorph (ℂ × ℝ) N :=
    flipSnd.toHomeomorph.toOpenPartialHomeomorph.trans κ
  have hflip : ∀ {p : ℂ × ℝ}, p ∈ cutBox ε → (p.1, -p.2) ∈ cutBox ε := fun hp =>
    ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hκ₂ : ∀ A : Set (ℂ × ℝ), κ₂ '' A = κ '' (flipSnd '' A) := fun A => image_comp κ flipSnd A
  have hγ₂ : κ₂ '' cylinder {0} = κ '' cylinder {0} := by
    rw [hκ₂, image_flipSnd_cylinder]
    congr 2
    ext z; simp
  obtain ⟨Q, hQ, hQD, -, hQe, hQb, hQL⟩ := exists_cappedHalf (κ := κ₂) hε
    ((hκ.comp flipSnd.contMDiff.contMDiffOn fun p hp => hp.2).congr fun p _ => rfl)
    ((flipSnd.symm.contMDiff.comp_contMDiffOn (hκ'.mono fun y hy => hy.1)).congr fun p _ => rfl)
    (fun p hp => ⟨mem_univ _, hbox (hflip hp)⟩) hZ
    (fun p hp => hcyl _ (hflip hp)) hb rfl (hbr.trans hγ₂.symm)
    (isCompact_range ha.continuous).isClosed (habu.symm.trans (union_comm _ _))
    (by rw [hγ₂, inter_comm]; exact habi) fun p hp => (hDb' _ (hflip hp)).trans
      ⟨fun h => ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩,
        fun h => ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩⟩
  refine ⟨P, Q, hP, hQ, disjoint_left.2 fun y hy hy' =>
    disjoint_left.1 hPγ hy (habi ⟨hPD hy, hQD hy'⟩), ?_, hPb, fun p hp => ?_, hPL, ?_⟩
  · rw [← habu, hPe, hQe, hκ₂, image_flipSnd_cylinder,
      show Neg.neg ⁻¹' Icc (0 : ℝ) 2 = Icc (-2) 0 by ext z; simp [and_comm, neg_le],
      show cylinder (Icc (-2) 2) = cylinder (Icc 0 2) ∪ cylinder (Icc (-2) 0) by
        rw [← Icc_union_Icc_eq_Icc (by norm_num : (-2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2)]
        ext p
        simp only [cylinder, mem_ofPred_eq, mem_union]
        tauto,
      image_union]
    ext y
    simp only [mem_union]
    tauto
  · have h := hQb (p.1, -p.2) (hflip hp)
    rw [show κ₂ (p.1, -p.2) = κ p by change κ (p.1, - -p.2) = κ p; rw [neg_neg]] at h
    exact h.trans ⟨fun h => ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩,
      fun h => ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩⟩
  · rwa [hκ₂, image_flipSnd_capBelow] at hQL

end Canon

end
