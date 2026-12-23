import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FilledLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Passage

/-!
# The filling of the edge of a piece in a window

A piece in a window whose ordinary sutures are concentric, the two caps on opposite sides of the
suture function, and whose edge off the filled sutures is planar, is filled to a sphere in zero
surgery: the units on the side of the direction of a filled suture that has the sign of the inner
cap are the marks at which the core leaves.

## Main results

* `Canon.Sutured.IsInWindow.exists_isFilledBy`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open SlitPush StarPush PropertyR ThinPosition IsWindowPush

namespace IsWindowPush

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {U : Set SphereThree}
  {points : Finset ℂ} {m ρ e : ℝ} {Φ : ℂ → ℂ} (h : IsWindowPush W P U points m ρ e Φ)
include h

/-- Along a zero ray the thin tube is pushed to the edge off the filled sutures, near them, on the
side of the ray. -/
theorem pullMap_thinTube_mem (θ : Circle) {p : ℂ} (hp : p ∈ points) {u : Circle}
    (hu : rayFunction m ((u : ℂ) / p) = 0) {t : ℝ} (ht : 0 < t) :
    pullMap W Φ (thinTube W ρ (θ, (t : ℂ) * u)) ∈ (P.edge \ P.filled) ∩ U ∧
      0 < e * ((u : ℂ) / p).im * P.sign (pullMap W Φ (thinTube W ρ (θ, (t : ℂ) * u))) := by
  obtain ⟨s, hs, hse⟩ := exists_squeeze_eq h.pos_radius ((t : ℂ) * u)
  set w := BorromeanTubes.squeeze ρ ((t : ℂ) * u)
  have hw : w = ((s * t : ℝ) : ℂ) * u := by rw [hse]; push_cast; ring
  have hst : 0 < s * t := mul_pos hs ht
  have hw0 : w ≠ 0 :=
    hw ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 hst.ne') (Circle.coe_ne_zero u)
  have hwρ : ‖w‖ < ρ := BorromeanTubes.norm_squeeze_lt h.pos_radius _
  have hray : rayFunction m (w / p) = 0 := by rw [hw, mul_div_assoc, rayFunction_mul m hst, hu]
  have himw : (w / p).im = s * t * ((u : ℂ) / p).im := by
    rw [hw, mul_div_assoc, Complex.im_ofReal_mul]
  obtain ⟨hU, hsign⟩ := h.side_ray θ p hp w hw0 hwρ hray
  have he : pullMap W Φ (thinTube W ρ (θ, (t : ℂ) * u)) = W.tube (θ, Φ w) :=
    tubePush_apply W.seifert.1.isOpenEmbedding.injective θ w
  rw [he]
  refine ⟨⟨h.edge_diff.subset ⟨?_, ?_⟩, hU⟩, ?_⟩
  · exact (h.height_sign θ w hw0 hwρ).2.2 (starFunction_eq_zero_iff.2 ⟨p, hp, hray⟩)
  · rintro ⟨⟨θ', z⟩, ⟨-, hz⟩, he'⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (W.seifert.1.isOpenEmbedding.injective he')
    exact h.bijOn.mapsTo hw0 hz
  · rw [himw] at hsign
    refine pos_of_mul_pos_right ?_ hst.le
    calc (0 : ℝ) < e * (s * t * ((u : ℂ) / p).im) * P.sign (W.tube (θ, Φ w)) := hsign
      _ = _ := by ring

/-- The closure of the half annulus over a zero ray is continuous down to the tip. -/
theorem continuousOn_ray {p : ℂ} (hp : p ∈ points) {u : Circle}
    (hu : rayFunction m ((u : ℂ) / p) = 0) :
    ContinuousOn (fun t : ℝ => if t = 0 then p else Φ (BorromeanTubes.squeeze ρ ((t : ℂ) * u)))
      (Ici 0) := by
  have hsq : Continuous fun t : ℝ => BorromeanTubes.squeeze ρ ((t : ℂ) * u) :=
    (BorromeanTubes.isLocalDiffeomorph_squeeze h.pos_radius.ne').contMDiff.continuous.comp
      (Complex.continuous_ofReal.mul continuous_const)
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht'
  · rw [← Ioi_insert, continuousWithinAt_insert_self, ContinuousWithinAt, if_pos rfl]
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
      (if_neg ht.ne').symm) ((h.tendsto_tip p hp).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact (hsq.tendsto' 0 0 (by simp [BorromeanTubes.squeeze_zero])).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
      obtain ⟨s, hs, hse⟩ := exists_squeeze_eq h.pos_radius ((t : ℂ) * u)
      rw [hse, ← mul_assoc, ← Complex.ofReal_mul]
      exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos hs ht).ne') (Circle.coe_ne_zero u),
        by rw [mul_div_assoc, rayFunction_mul m (mul_pos hs ht), hu]⟩
  · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr (f := fun t : ℝ =>
      Φ (BorromeanTubes.squeeze ρ ((t : ℂ) * u))) ?_ ?_)
    · obtain ⟨s, hs, hse⟩ := exists_squeeze_eq h.pos_radius ((t : ℂ) * u)
      refine ContinuousAt.comp (g := Φ) (h.contDiffAt _ ?_).continuousAt hsq.continuousAt
      rw [hse]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')
        (mul_ne_zero (Complex.ofReal_ne_zero.2 ht'.ne') (Circle.coe_ne_zero u))
    · filter_upwards [lt_mem_nhds ht'] with s hs
      rw [if_neg hs.ne']

/-- The collar over a zero ray, pushed, ends continuously on the line of its point. -/
theorem continuousOn_collar {p : ℂ} (hp : p ∈ points) {u : Circle}
    (hu : rayFunction m ((u : ℂ) / p) = 0) :
    ContinuousOn (fun q : Circle × ℝ => if q.2 = 0 then W.tube (q.1, p)
      else pullMap W Φ (thinTube W ρ (q.1, (q.2 : ℂ) * u))) (univ ×ˢ Icc 0 1) := by
  have hc : ContinuousOn (fun q : Circle × ℝ => W.tube (q.1, if q.2 = 0 then p
      else Φ (BorromeanTubes.squeeze ρ ((q.2 : ℂ) * u)))) (univ ×ˢ Icc 0 1) :=
    W.seifert.1.isOpenEmbedding.continuous.comp_continuousOn
      (continuousOn_fst.prodMk ((h.continuousOn_ray hp hu).comp continuousOn_snd
        fun q hq => hq.2.1))
  refine hc.congr fun q _ => ?_
  simp only [thinTube, comp_apply, tubePush_apply W.seifert.1.isOpenEmbedding.injective]
  split_ifs <;> rfl

/-- The line of a point has a middle level exactly where the knot has it. -/
theorem height_line_iff {p : ℂ} (hp : p ∈ points) {r : ℝ} (hr : r ∈ Icc W.bottom W.top)
    (θ : Circle) : (W.tube (θ, p)).1 3 = r ↔ (thinTube W ρ (θ, 0)).1 3 = r := by
  have hst := W.straight.straight θ p (h.norm_points _ hp).2.le
  simp only [thinTube, comp_apply, BorromeanTubes.squeeze_zero]
  exact ⟨fun hh => (hst (.inl (hh ▸ hr))).symm.trans hh,
    fun hh => (hst (.inr (hh ▸ hr))).trans hh⟩

/-- A zero ray is off the direction of its point. -/
theorem im_div_ne_zero {p : ℂ} {u : Circle} (hu : rayFunction m ((u : ℂ) / p) = 0) :
    ((u : ℂ) / p).im ≠ 0 := fun h' => by
  have hre : 0 < ((u : ℂ) / p).re :=
    not_le.1 fun h'' => (rayFunction_neg_of_re_nonpos m h'').ne hu
  have := (rayFunction_sign h.pos_slope hre).2.1 hu
  rw [h', abs_zero] at this
  exact (mul_pos h.pos_slope hre).ne this

end IsWindowPush

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {j : ℕ}
  {band : Circle × ℝ → SphereThree} {inner outer : Set SphereThree}

/-- **The filling of the edge of a piece in a window.** -/
theorem IsInWindow.exists_isFilledBy (hW : IsInWindow W P) (hne : P.filled.Nonempty)
    (hcap : P.IsConcentric j band inner outer) {σ : ℝ} (hin : ∀ x ∈ inner, 0 < σ * P.sign x)
    (hout : ∀ x ∈ outer, σ * P.sign x < 0) (houter : IsPreconnected outer)
    (hplanar : ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥(F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ)) :
    ∃ (S : SurgerySphere K) (pull : SphereThree → SphereThree)
      (rim : Circle → Circle → SphereThree),
      ∀ r ∈ Ioo W.bottom W.top, P.IsFilledBy S r pull rim inner outer ∧
        (∀ θ, tubeHeight S.tube (θ, 0) = r → deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0) ∧
        (P.IsRegularLevel levelHeight r →
          (∀ x : S.domain, S.paramHeight x = r → ¬ IsCriticalPoint (𝓡 2) S.paramHeight x) ∧
          ∀ B : S.Blowup,
            Canon.IsRegularLevel B.domain fun z => (B.toSphere z).1 3 - r) := by
  classical
  set C := band '' (univ ×ˢ Icc (1 : ℝ) j)
  have hC : IsClosed C :=
    ((isCompact_univ.prod isCompact_Icc).image hcap.isEmbedding.continuous).isClosed
  obtain ⟨points, m, ρ, e, Φ, h⟩ := hW.exists_isWindowPush hne hC.isOpen_compl
    fun x hx hxC => (hcap.mapsTo (image_subset_range _ _ hxC)).2 hx
  obtain ⟨F, ⟨ξ⟩⟩ := hplanar
  have h0 : ∀ p ∈ points, p ≠ 0 := fun p hp => (h.norm_points p hp).1
  have hσ : σ ≠ 0 := fun h' => by
    have := hin _ (hcap.band_inner 1 0 one_pos)
    simp [h'] at this
  have he : e ≠ 0 := fun h' => by
    obtain ⟨p, hp⟩ := h.nonempty
    obtain ⟨u, ⟨hu, -⟩, -⟩ := existsUnique_ray h.pos_slope (h0 p hp) (.inl rfl)
    have := (h.pullMap_thinTube_mem 1 hp hu one_pos).2
    simp [h'] at this
  obtain ⟨S, hStube, hSplanar, hmarks, hsign⟩ :=
    h.exists_surgerySphere F ξ (mul_ne_zero hσ he)
  let tip : Circle → ℂ := fun u =>
    if hu : ∃ p ∈ points, rayFunction m ((u : ℂ) / p) = 0 then hu.choose else 0
  have htip : ∀ u ∈ S.marks, tip u ∈ points ∧ rayFunction m ((u : ℂ) / tip u) = 0 := fun u hu => by
    have hex := starFunction_eq_zero_iff.1 ((hmarks u).1 hu)
    simp only [tip, dif_pos hex]
    exact hex.choose_spec
  have htip_eq : ∀ (u : Circle), ∀ p ∈ points, rayFunction m ((u : ℂ) / p) = 0 →
      u ∈ S.marks ∧ tip u = p := fun u p hp hu => by
    have hm : u ∈ S.marks := (hmarks u).2 (starFunction_eq_zero_iff.2 ⟨p, hp, hu⟩)
    refine ⟨hm, by_contra fun hne' => ?_⟩
    obtain ⟨h1, h2⟩ := htip u hm
    exact (h.separated _ (Circle.coe_ne_zero u) p hp _ h1 hne' hu.ge).ne h2
  -- the sign of a mark is its side
  have hside : ∀ u ∈ S.marks, ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ((S.markSign u : ℤ) = s ↔ 0 < (s : ℝ) * (σ * e * ((u : ℂ) / tip u).im)) := by
    intro u hu s hs
    obtain ⟨h1, h2⟩ := htip u hu
    have hne0 : σ * e * ((u : ℂ) / tip u).im ≠ 0 :=
      mul_ne_zero (mul_ne_zero hσ he) (h.im_div_ne_zero h2)
    have key := hsign u _ h1 h2
    rcases Int.units_eq_one_or (S.markSign u) with hm | hm
    · have hp := key.1 hm
      rcases hs with rfl | rfl
      · simp [hm, hp]
      · simp [hm, hp.le]
    · have hp : σ * e * ((u : ℂ) / tip u).im < 0 :=
        hne0.lt_or_gt.resolve_right fun h' => by
          have := key.2 h'
          rw [hm] at this
          exact absurd this (by decide)
      rcases hs with rfl | rfl
      · simp [hm, hp.le]
      · simp [hm, hp]
  -- the half annuli are in the caps
  have hhalf : ∀ u ∈ S.marks, ∀ θ, ∀ t : ℝ, 0 < t →
      pullMap W Φ (S.tube (θ, (t : ℂ) * u)) ∈ inner ∪ outer ∧
      0 < σ * e * ((u : ℂ) / tip u).im *
        (σ * P.sign (pullMap W Φ (S.tube (θ, (t : ℂ) * u)))) := by
    intro u hu θ t ht
    obtain ⟨h1, h2⟩ := htip u hu
    rw [hStube]
    obtain ⟨⟨hx, hxC⟩, hs⟩ := h.pullMap_thinTube_mem θ h1 h2 ht
    rw [hcap.cover] at hx
    refine ⟨?_, ?_⟩
    · rcases hx with (hx | hx) | hx
      exacts [.inl hx, absurd hx hxC, .inr hx]
    · calc (0 : ℝ) < σ ^ 2 * (e * ((u : ℂ) / tip u).im *
            P.sign (pullMap W Φ (thinTube W ρ (θ, (t : ℂ) * u)))) :=
          mul_pos (pow_two_pos_of_ne_zero hσ) hs
        _ = _ := by ring
  set rim : Circle → Circle → SphereThree := fun u θ => W.tube (θ, tip u)
  refine ⟨S, pullMap W Φ, rim, fun r hr => ⟨?_, fun θ => deriv_tubeHeight_core_ne_zero
    (Ioo_subset_Icc_self hr), fun hl => ⟨fun x => h.not_isCriticalPoint_paramHeight hSplanar hr hl,
      h.isRegularLevel_blowup hSplanar hr hl⟩⟩⟩
  have hr' := Ioo_subset_Icc_self hr
  exact
    { exists_mark := by
        obtain ⟨p, hp⟩ := h.nonempty
        obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < σ * e * s := by
          rcases (mul_ne_zero hσ he).lt_or_gt with h' | h'
          exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
        obtain ⟨u, ⟨hu, hus⟩, -⟩ := existsUnique_ray h.pos_slope (h0 p hp) hs
        refine ⟨u, (htip_eq u p hp hu).1, (hsign u p hp hu).2 ?_⟩
        refine pos_of_mul_pos_right ?_ hpos.le
        calc (0 : ℝ) < (σ * e) ^ 2 * (s * ((u : ℂ) / p).im) :=
            mul_pos (pow_two_pos_of_ne_zero (mul_ne_zero hσ he)) hus
          _ = _ := by ring
      continuousOn_pull := fun x hx =>
        (h.isLocalDiffeomorphAt_pullMap (hSplanar.subset hx).1).contMDiffAt.continuousAt
          |>.continuousWithinAt
      bijOn_pull := hSplanar ▸ h.bijOn_pullMap_edge
      exists_push := by
        have : Nonempty SphereThree := ⟨W.tube (1, 0)⟩
        exact ⟨_, h.contMDiffOn_invFunOn_pullMap.continuousOn.mono
          (h.edge_diff ▸ fun y hy => hy.2),
          fun x hx => h.bijOn_pullMap.injOn.leftInvOn_invFunOn (hSplanar.subset hx).1⟩
      height_pull := fun x hx => h.height_pullMap_iff (hSplanar.subset hx).1 hr'
      continuousOn_collar := fun u hu => by
        obtain ⟨h1, h2⟩ := htip u hu
        simpa only [rim, hStube] using h.continuousOn_collar h1 h2
      height_rim := fun u hu θ => by
        rw [hStube]
        exact h.height_line_iff (htip u hu).1 hr' θ
      filled_eq := fun s hs => by
        rw [h.filled_eq]
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨θ, p⟩, ⟨-, hp⟩, rfl⟩
          obtain ⟨s', hs', hpos⟩ : ∃ s' : ℝ, (s' = 1 ∨ s' = -1) ∧
              0 < (s : ℝ) * (σ * e * s') := by
            have : (s : ℝ) * (σ * e) ≠ 0 := mul_ne_zero
              (by rcases hs with rfl | rfl <;> norm_num) (mul_ne_zero hσ he)
            rcases this.lt_or_gt with h' | h'
            exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
          obtain ⟨u, ⟨hu, hus⟩, -⟩ := existsUnique_ray h.pos_slope (h0 p hp) hs'
          obtain ⟨hum, htu⟩ := htip_eq u p hp hu
          refine ⟨(u, θ), ⟨⟨hum, (hside u hum s hs).2 ?_⟩, mem_univ _⟩,
            by simp [rim, htu, uncurry]⟩
          rw [htu]
          refine pos_of_mul_pos_right ?_ hpos.le
          calc (0 : ℝ) < ((s : ℝ) * (σ * e)) ^ 2 * (s' * ((u : ℂ) / p).im) :=
              mul_pos (pow_two_pos_of_ne_zero (mul_ne_zero
                (by rcases hs with rfl | rfl <;> norm_num) (mul_ne_zero hσ he))) hus
            _ = _ := by ring
        · rintro _ ⟨⟨u, θ⟩, ⟨⟨hu, -⟩, -⟩, rfl⟩
          exact ⟨(θ, tip u), ⟨mem_univ _, (htip u hu).1⟩, rfl⟩
      injOn_rim := fun s => by
        rintro ⟨u, θ⟩ ⟨⟨hu, hus⟩, -⟩ ⟨u', θ'⟩ ⟨⟨hu', hus'⟩, -⟩ heq
        obtain ⟨rfl, htt⟩ := Prod.mk.inj (W.seifert.1.isOpenEmbedding.injective heq)
        obtain ⟨h1, h2⟩ := htip u hu
        obtain ⟨-, h2'⟩ := htip u' hu'
        rw [← htt] at h2'
        have hs : s = 1 ∨ s = -1 := by
          rcases Int.units_eq_one_or (S.markSign u) with hm | hm <;> rw [hm] at hus <;>
            [left; right] <;> exact hus.symm
        have hp := (hside u hu s hs).1 hus
        have hp' := (hside u' hu' s hs).1 hus'
        rw [← htt] at hp'
        set a := (s : ℝ) * (σ * e)
        have ha : a ≠ 0 := fun ha => by
          rw [show (s : ℝ) * (σ * e * ((u : ℂ) / tip u).im) = a * ((u : ℂ) / tip u).im by
            simp only [a]; ring, ha] at hp
          simp at hp
        obtain ⟨s', hs', hpos⟩ : ∃ s' : ℝ, (s' = 1 ∨ s' = -1) ∧ 0 < a * s' := by
          rcases ha.lt_or_gt with h' | h'
          exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
        have hsd : ∀ v : ℝ, 0 < (s : ℝ) * (σ * e * v) → 0 < s' * v := fun v hv => by
          refine pos_of_mul_pos_right ?_ hpos.le
          have : 0 < s' ^ 2 * ((s : ℝ) * (σ * e * v)) :=
            mul_pos (pow_two_pos_of_ne_zero (by rcases hs' with rfl | rfl <;> norm_num)) hv
          calc (0 : ℝ) < _ := this
            _ = _ := by simp only [a]; ring
        exact Prod.ext ((existsUnique_ray h.pos_slope (h0 _ h1) hs').unique
          ⟨h2, hsd _ hp⟩ ⟨h2', hsd _ hp'⟩) rfl
      inner_half := fun u hu hus θ t ht => by
        obtain ⟨hmem, hs⟩ := hhalf u hu θ t ht.1
        have hp := (hside u hu 1 (.inl rfl)).1 (by rw [hus]; rfl)
        push_cast at hp
        rw [one_mul] at hp
        exact hmem.resolve_right fun ho => (hout _ ho).not_gt (pos_of_mul_pos_right hs hp.le)
      outer_half := fun u hu hus θ t ht => by
        obtain ⟨hmem, hs⟩ := hhalf u hu θ t ht.1
        have hp := (hside u hu (-1) (.inr rfl)).1 (by rw [hus]; rfl)
        push_cast at hp
        refine hmem.resolve_left fun hi => ?_
        nlinarith [hin _ hi]
      isPreconnected_outer := houter }

end Canon.Sutured

end
