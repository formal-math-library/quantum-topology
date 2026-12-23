import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SatelliteTorus

/-!
# Absorbing a product between two nested tubes

When the region between two nested tubes is a product, the exterior of the inner tube is carried
onto that of the outer one by a homeomorphism that is the identity off a larger solid torus.

## Main results

* `Canon.GordonLuecke.exists_homeomorph_knotExterior_of_product`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon.GordonLuecke

open SolidTorus Smoothing
open Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

variable {f g : Circle × ℂ → SphereThree}

/-- The shell between radii one and two of a tube, carried onto a product followed by that
shell. -/
theorem exists_homeomorph_knotExterior_of_product (hg : IsOpenEmbedding g)
    {h : Torus × I → SphereThree} (hh : IsClosedEmbedding h)
    (h0 : ∀ x : Torus, h (x, 0) = g (x.1, (x.2 : ℂ)))
    (hr : range h = g '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1))
    (hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1)) :
    ∃ Ψ : knotExterior (fun p : SolidTorus => g (p.1, p.2)) ≃ₜ
        knotExterior (fun p : SolidTorus => f (p.1, p.2)),
      (∀ x : ↥(knotExterior fun p : SolidTorus => g (p.1, p.2)),
        (x : SphereThree) ∉ g '' (univ ×ˢ closedBall 0 2) → (Ψ x : SphereThree) = x) ∧
      ∀ (u : Torus) hu, (Ψ ⟨g (u.1, (u.2 : ℂ)), hu⟩ : SphereThree) = h (u, 1) := by
  classical
  set X := knotExterior (fun p : SolidTorus => g (p.1, p.2))
  set Y := knotExterior (fun p : SolidTorus => f (p.1, p.2))
  have hX : X = (g '' (univ ×ˢ ball 0 1))ᶜ := knotExterior_eq g
  have hY : Y = (f '' (univ ×ˢ ball 0 1))ᶜ := knotExterior_eq f
  have hfin : f '' (univ ×ˢ ball 0 1) ⊆ g '' (univ ×ˢ ball 0 1) :=
    (image_mono (prod_mono_right ball_subset_closedBall)).trans hsub
  let q : Circle × ℂ → SphereThree := fun p =>
    if ‖p.2‖ ≤ 3 / 2 then h ((p.1, direction p.2), projIcc 0 1 zero_le_one (3 - 2 * ‖p.2‖))
    else g (p.1, (2 - 2 / ‖p.2‖) • p.2)
  set S : Set (Circle × ℂ) := univ ×ˢ (closedBall 0 2 \ ball 0 1) with hS
  have hS1 : ∀ p ∈ S, 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 := fun p hp =>
    ⟨not_lt.1 fun h => hp.2.2 (mem_ball_zero_iff.2 h), mem_closedBall_zero_iff.1 hp.2.1⟩
  have hp0 : ∀ p ∈ S, p.2 ≠ 0 := fun p hp => norm_pos_iff.1 (one_pos.trans_le (hS1 p hp).1)
  have hradial : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ →
      ‖(2 - 2 / ‖p.2‖) • p.2‖ = 2 * ‖p.2‖ - 2 := fun p hp => by
    have hpos : (0 : ℝ) < ‖p.2‖ := one_pos.trans_le hp
    rw [norm_smul, Real.norm_of_nonneg (by
      rw [sub_nonneg, div_le_iff₀ hpos]; linarith)]
    field_simp
  have hqc : ContinuousOn q S := by
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · obtain ⟨hpS, hpf⟩ := hp
      have hn : ‖p.2‖ = 3 / 2 :=
        frontier_le_subset_eq (continuous_norm.comp continuous_snd) continuous_const hpf
      have hdir : ((2 - 2 / ‖p.2‖) • p.2 : ℂ) = direction p.2 := by
        rw [coe_direction (hp0 p hpS), hn]; norm_num
      rw [hdir, hn, show (3 : ℝ) - 2 * (3 / 2) = 0 by norm_num, projIcc_left]
      exact h0 _
    · refine hh.continuous.comp_continuousOn ((continuous_fst.continuousOn.prodMk ?_).prodMk
        (Continuous.continuousOn (by fun_prop)))
      exact (contMDiffOn_direction.continuousOn.comp continuous_snd.continuousOn
        fun p hp => hp0 p hp.1).mono subset_rfl
    · refine hg.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk ?_)
      exact ((continuousOn_const.sub (continuousOn_const.div (by fun_prop)
        fun p hp => norm_ne_zero_iff.2 (hp0 p hp.1))).smul continuous_snd.continuousOn)
  -- the map, first on the sphere
  let Ψ₀ : SphereThree → SphereThree := fun x =>
    if x ∈ g '' (univ ×ˢ ball 0 2) then q (invFun g x) else x
  have hinv : ∀ p, invFun g (g p) = p := leftInverse_invFun hg.injective
  have hg2 : IsOpen (g '' (univ ×ˢ ball (0 : ℂ) 2)) :=
    hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hclos : closure (g '' (univ ×ˢ ball (0 : ℂ) 2)) ⊆ g '' (univ ×ˢ closedBall 0 2) :=
    closure_minimal (image_mono (prod_mono_right ball_subset_closedBall))
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed
  have hshell : ∀ p, g p ∈ X → ‖p.2‖ ≤ 2 → p ∈ S := fun p hp h2 =>
    ⟨mem_univ _, mem_closedBall_zero_iff.2 h2,
      fun h => hX.le hp (mem_image_of_mem g ⟨mem_univ _, h⟩)⟩
  have hq2 : ∀ p, ‖p.2‖ = 2 → q p = g p := fun p hp => by
    rcases p with ⟨z, w⟩
    simp only at hp
    norm_num [q, hp]
  have hΨc : ContinuousOn Ψ₀ X := by
    refine ContinuousOn.if (fun x hx => ?_) ?_ (continuousOn_id)
    · obtain ⟨hxX, hxf⟩ := hx
      obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hclos (frontier_subset_closure hxf)
      have hp' : ‖p.2‖ = 2 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 hp) (not_lt.1 fun h => ?_)
        exact (hg2.frontier_eq ▸ hxf).2 ⟨p, ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, rfl⟩
      rw [hinv, hq2 p hp']
    · have hSim : X ∩ closure {x | x ∈ g '' (univ ×ˢ ball (0 : ℂ) 2)} ⊆ g '' S := by
        rintro x ⟨hxX, hxc⟩
        obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hclos hxc
        exact mem_image_of_mem g (hshell p hxX (mem_closedBall_zero_iff.1 hp))
      refine ContinuousOn.mono (hqc.comp ?_ fun x hx => ?_) hSim
      · exact ((hg.toOpenPartialHomeomorph g).continuousOn_symm.mono (by
          rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact image_subset_range _ _)).congr fun x ⟨p, _, e⟩ => by
            rw [← e, hinv, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      · obtain ⟨p, hp, rfl⟩ := hx
        rwa [hinv]
  -- the values
  have hcase : ∀ x ∈ X, (∃ p : Circle × ℂ, x = g p ∧ 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3 / 2 ∧
        Ψ₀ x = h ((p.1, direction p.2), projIcc 0 1 zero_le_one (3 - 2 * ‖p.2‖))) ∨
      (∃ p : Circle × ℂ, x = g p ∧ 3 / 2 < ‖p.2‖ ∧ ‖p.2‖ < 2 ∧
        Ψ₀ x = g (p.1, (2 - 2 / ‖p.2‖) • p.2)) ∨
      (x ∉ g '' (univ ×ˢ ball 0 2) ∧ Ψ₀ x = x) := by
    intro x hx
    by_cases hx2 : x ∈ g '' (univ ×ˢ ball (0 : ℂ) 2)
    · have hΨ : Ψ₀ x = q (invFun g x) := if_pos hx2
      obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx2
      rw [hinv] at hΨ
      have h1 := (hS1 p (hshell p hx (mem_ball_zero_iff.1 hp).le)).1
      by_cases h32 : ‖p.2‖ ≤ 3 / 2
      · exact Or.inl ⟨p, rfl, h1, h32, hΨ.trans (if_pos h32)⟩
      · exact Or.inr (Or.inl ⟨p, rfl, not_le.1 h32, mem_ball_zero_iff.1 hp,
          hΨ.trans (if_neg h32)⟩)
    · exact Or.inr (Or.inr ⟨hx2, if_neg hx2⟩)
  have hh1 : ∀ w, h w ∈ g '' (univ ×ˢ closedBall 0 1) ∧ h w ∈ Y := fun w =>
    ⟨(hr.le (mem_range_self w)).1, hY.ge (hr.le (mem_range_self w)).2⟩
  have hout : ∀ p : Circle × ℂ, 1 < ‖p.2‖ → g p ∈ Y ∧ g p ∉ g '' (univ ×ˢ closedBall 0 1) :=
      fun p hp => by
    have : g p ∉ g '' (univ ×ˢ closedBall (0 : ℂ) 1) := by
      rintro ⟨p', ⟨-, hp'⟩, e⟩
      rw [hg.injective e] at hp'
      exact hp.not_ge (mem_closedBall_zero_iff.1 hp')
    exact ⟨hY.ge fun h => this (image_mono (prod_mono_right ball_subset_closedBall) (hfin h)),
      this⟩
  have h12 : g '' (univ ×ˢ closedBall (0 : ℂ) 1) ⊆ g '' (univ ×ˢ ball 0 2) :=
    image_mono (prod_mono_right (closedBall_subset_ball one_lt_two))
  have hYout : ∀ x, x ∉ g '' (univ ×ˢ ball (0 : ℂ) 2) → x ∈ Y := fun x hx => hY.ge fun h => hx
    (h12 (image_mono (prod_mono_right ball_subset_closedBall) (hfin h)))
  have hrad : ∀ p : Circle × ℂ, 3 / 2 < ‖p.2‖ → ‖p.2‖ < 2 →
      1 < ‖(2 - 2 / ‖p.2‖) • p.2‖ ∧ ‖(2 - 2 / ‖p.2‖) • p.2‖ < 2 := fun p h1 h2 => by
    rw [hradial p (by linarith)]
    constructor <;> linarith
  have hmaps : MapsTo Ψ₀ X Y := fun x hx => by
    rcases hcase x hx with ⟨p, -, -, -, e⟩ | ⟨p, -, h1, h2, e⟩ | ⟨h1, e⟩ <;> rw [e]
    · exact (hh1 _).2
    · exact (hout _ (hrad p h1 h2).1).1
    · exact hYout x h1
  have hinj : InjOn Ψ₀ X := by
    intro x hx y hy e
    rcases hcase x hx with ⟨p, rfl, hp1, hp2, ex⟩ | ⟨p, rfl, hp1, hp2, ex⟩ | ⟨hp1, ex⟩ <;>
      rcases hcase y hy with ⟨p', rfl, hq1, hq2', ey⟩ | ⟨p', rfl, hq1, hq2', ey⟩ | ⟨hq1, ey⟩ <;>
      rw [ex, ey] at e
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hh.injective e)
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
      have h5 : ‖p.2‖ = ‖p'.2‖ := by
        have := congrArg (fun t : I => (t : ℝ)) h2
        rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩,
          projIcc_of_mem _ ⟨by linarith, by linarith⟩] at this
        linarith
      refine congrArg g (Prod.ext h3 ?_)
      rw [← Manifold.PantsDomain.norm_mul_coe_direction
          (norm_pos_iff.1 (one_pos.trans_le hp1) : p.2 ≠ 0),
        ← Manifold.PantsDomain.norm_mul_coe_direction
          (norm_pos_iff.1 (one_pos.trans_le hq1) : p'.2 ≠ 0), h5]
      simp only at h4
      rw [h4]
    · exact absurd (e ▸ (hh1 _).1) (hout _ (hrad p' hq1 hq2').1).2
    · exact absurd (e ▸ h12 (hh1 _).1) hq1
    · exact absurd (e.symm ▸ (hh1 _).1) (hout _ (hrad p hp1 hp2).1).2
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hg.injective e)
      have h5 : ‖p.2‖ = ‖p'.2‖ := by
        have := congrArg norm h2
        simp only at this
        rw [hradial p (by linarith), hradial p' (by linarith)] at this
        linarith
      refine congrArg g (Prod.ext h1 ?_)
      simp only at h2
      rw [h5] at h2
      refine smul_right_injective ℂ (?_ : (2 - 2 / ‖p'.2‖ : ℝ) ≠ 0) h2
      rw [ne_eq, sub_eq_zero, eq_div_iff (by positivity)]
      intro; linarith
    · exact absurd (e ▸ mem_image_of_mem g
        (show (p.1, _) ∈ univ ×ˢ ball (0 : ℂ) 2 from
          ⟨mem_univ _, mem_ball_zero_iff.2 (hrad p hp1 hp2).2⟩)) hq1
    · exact absurd (e.symm ▸ h12 (hh1 _).1) hp1
    · exact absurd (e.symm ▸ mem_image_of_mem g
        (show (p'.1, _) ∈ univ ×ˢ ball (0 : ℂ) 2 from
          ⟨mem_univ _, mem_ball_zero_iff.2 (hrad p' hq1 hq2').2⟩)) hp1
    · exact e
  have hmemX : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → g p ∈ X := fun p hp => hX.ge (by
    rintro ⟨p', ⟨-, hp'⟩, e⟩
    rw [hg.injective e] at hp'
    exact hp.not_gt (mem_ball_zero_iff.1 hp'))
  have hval : ∀ p : Circle × ℂ, ‖p.2‖ < 2 → Ψ₀ (g p) = q p := fun p hp =>
    (if_pos (mem_image_of_mem g (show p ∈ univ ×ˢ ball (0 : ℂ) 2 from
      ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩))).trans (congrArg q (hinv p))
  have hsurj : SurjOn Ψ₀ X Y := fun y hy => by
    by_cases hy1 : y ∈ g '' (univ ×ˢ closedBall (0 : ℂ) 1)
    · obtain ⟨⟨u, t⟩, rfl⟩ : y ∈ range h := hr.ge ⟨hy1, hY.le hy⟩
      have ht := t.2
      set a : ℝ := (3 - (t : ℝ)) / 2 with ha
      have ha1 : 1 ≤ a ∧ a ≤ 3 / 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hnorm : ‖((a : ℝ) : ℂ) * (u.2 : ℂ)‖ = a := by
        simp [Circle.norm_coe, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a)]
      refine ⟨g (u.1, (a : ℂ) * (u.2 : ℂ)), hmemX _ (hnorm.ge.trans' ha1.1), ?_⟩
      rw [hval _ (by simp only [hnorm]; linarith [ha1.2]),
        show q (u.1, (a : ℂ) * (u.2 : ℂ)) = h ((u.1, direction ((a : ℂ) * (u.2 : ℂ))),
          projIcc 0 1 zero_le_one (3 - 2 * ‖(a : ℂ) * (u.2 : ℂ)‖)) from
          if_pos (by simp only [hnorm]; exact ha1.2),
        Manifold.PantsDomain.direction_smul_circle (by linarith), hnorm]
      congr 1
      refine Prod.ext (Prod.ext rfl rfl) ?_
      rw [show 3 - 2 * a = (t : ℝ) by rw [ha]; ring, projIcc_val]
    · by_cases hy2 : y ∈ g '' (univ ×ˢ ball (0 : ℂ) 2)
      · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hy2
        have hp2 := mem_ball_zero_iff.1 hp
        have hp1 : 1 < ‖p.2‖ := not_le.1 fun h =>
          hy1 ⟨p, ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩
        set s : ℂ := (1 / 2 + 1 / ‖p.2‖) • p.2 with hs
        have hpos : (0 : ℝ) < ‖p.2‖ := one_pos.trans hp1
        have hn : ‖s‖ = ‖p.2‖ / 2 + 1 := by
          rw [hs, norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp
        refine ⟨g (p.1, s), hmemX _ (show 1 ≤ ‖s‖ by linarith), ?_⟩
        rw [hval _ (show ‖s‖ < 2 by linarith),
          show q (p.1, s) = g (p.1, (2 - 2 / ‖s‖) • s) from
            if_neg (show ¬ ‖s‖ ≤ 3 / 2 by linarith)]
        congr 1
        refine Prod.ext rfl ?_
        show (2 - 2 / ‖s‖) • s = p.2
        rw [hn, hs, smul_smul]
        convert one_smul ℝ p.2 using 2
        field_simp
        ring
      · exact ⟨y, hX.ge fun h => hy2 (h12 (image_mono (prod_mono_right ball_subset_closedBall) h)),
          if_neg hy2⟩
  have : CompactSpace X := isCompact_iff_compactSpace.1
    (hX ▸ ((hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl).isCompact)
  let Ψ : X ≃ₜ Y := (hΨc.mapsToRestrict hmaps).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hmaps.restrict Ψ₀ X Y) ⟨hmaps.restrict_inj.2 hinj,
      hmaps.restrict_surjective_iff.2 hsurj⟩)
  refine ⟨Ψ, fun x hx => ?_, fun u hu => ?_⟩
  · exact if_neg fun h => hx (image_mono (prod_mono_right ball_subset_closedBall) h)
  · show Ψ₀ (g (u.1, (u.2 : ℂ))) = _
    rw [hval _ (by simp [Circle.norm_coe]), show q (u.1, (u.2 : ℂ)) = h ((u.1, direction (u.2 : ℂ)),
      projIcc 0 1 zero_le_one (3 - 2 * ‖(u.2 : ℂ)‖)) from
      if_pos (by simp [Circle.norm_coe]; norm_num)]
    norm_num [Circle.norm_coe, direction_coe, projIcc_right]

end Canon.GordonLuecke

end
