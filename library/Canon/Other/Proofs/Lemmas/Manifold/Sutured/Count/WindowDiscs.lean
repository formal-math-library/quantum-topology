import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SideDiscLift
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.TraceDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.FilledEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Returns

/-!
# The level discs over the returns of a piece in a window

The pull of the pushed window extends over the blown-up sphere, each rim going to the line of its
filled suture, with finite fibres. So a return of a middle level lifts to a side disc of the
blown-up domain with upper half in the level, which holds a low disc or a high one. These give one
family of level discs in the trace of the edge.

## Main results

* `Canon.Sutured.IsWindowPush.exists_levelDiscs`
-/

noncomputable section

open Set Filter Function Metric Topology Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.IsWindowPush

open SlitPush StarPush PropertyR ThinPosition SurgerySphere

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {U : Set SphereThree}
  {points : Finset ℂ} {m ρ e : ℝ} {Φ : ℂ → ℂ} (h : IsWindowPush W P U points m ρ e Φ)
include h

/-- The pull extends over the blown-up sphere: inside it goes one-to-one onto the edge off the
filled sutures, the frontier to the filled sutures, with finite fibres and keeping middle levels. -/
theorem exists_pullDomain {S : SurgerySphere K} (hStube : S.tube = thinTube W ρ)
    (hplanar : S.planar = (coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge)
    (hmarks : ∀ u ∈ S.marks, starFunction m points u = 0) (B : S.Blowup) :
    ∃ f : ℂ → SphereThree, ContinuousOn f B.domain ∧
      BijOn f (interior B.domain) (P.edge \ P.filled) ∧ MapsTo f (frontier B.domain) P.filled ∧
      (∀ y, (B.domain ∩ f ⁻¹' {y}).Finite) ∧
      ∀ r ∈ Icc W.bottom W.top, ∀ w ∈ B.domain, (f w).1 3 = r ↔ (B.toSphere w).1 3 = r := by
  choose! tip htip hray using fun u hu => starFunction_eq_zero_iff.1 (hmarks u hu)
  have hΩ := B.isCompact_domain.isClosed
  have hbij := h.bijOn_pullMap_edge
  rw [← hplanar] at hbij
  obtain ⟨f, hf, hin, hrim⟩ := B.exists_extend (pull := pullMap W Φ)
    (rim := fun u θ => W.tube (θ, tip u))
    (fun x hx => (h.isLocalDiffeomorphAt_pullMap (hplanar.subset hx).1).contMDiffAt.continuousAt
      |>.continuousWithinAt)
    fun u hu => by rw [hStube]; exact h.continuousOn_collar (htip u hu) (hray u hu)
  have hfr : ∀ w ∈ frontier B.domain, ∃ u ∈ S.marks, ∃ θ,
      B.rim u (θ, 0) = w ∧ f w = W.tube (θ, tip u) := fun w hw => by
    rw [B.frontier_eq, mem_iUnion₂] at hw
    obtain ⟨u, hu, θ, rfl⟩ := hw
    exact ⟨u, hu, θ, rfl, hrim u hu θ⟩
  have hfill : MapsTo f (frontier B.domain) P.filled := fun w hw => by
    obtain ⟨u, hu, θ, -, e⟩ := hfr w hw
    rw [e, h.filled_eq]
    exact ⟨(θ, tip u), ⟨mem_univ _, htip u hu⟩, rfl⟩
  have hint : BijOn f (interior B.domain) (P.edge \ P.filled) := by
    have ht : BijOn B.toSphere (interior B.domain) S.planar :=
      ⟨B.mapsTo_planar, fun a ha b hb e => congrArg Subtype.val
        (B.isEmbedding_interior.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e), B.surjOn_planar⟩
    exact (hbij.comp ht).congr fun w hw => (hin w hw).symm
  refine ⟨f, hf, hint, hfill, fun y => ?_, fun r hr w hw => ?_⟩
  · refine (((Set.Subsingleton.finite (s := interior B.domain ∩ f ⁻¹' {y})
      fun a ha b hb => hint.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)).union
        (S.marks.finite_toSet.biUnion fun u hu => Set.Subsingleton.finite
          (s := (fun θ => B.rim u (θ, 0)) '' {θ | W.tube (θ, tip u) = y}) ?_))).subset ?_
    · refine Set.Subsingleton.image (fun a ha b hb => ?_) _
      exact congrArg Prod.fst (W.seifert.1.isOpenEmbedding.injective (ha.trans hb.symm))
    · rintro w ⟨hw, hwy⟩
      by_cases hi : w ∈ interior B.domain
      · exact .inl ⟨hi, hwy⟩
      · obtain ⟨u, hu, θ, rfl, e⟩ := hfr w ⟨subset_closure hw, hi⟩
        exact .inr (mem_biUnion (Finset.mem_coe.2 hu) ⟨θ, e.symm.trans hwy, rfl⟩)
  · by_cases hi : w ∈ interior B.domain
    · rw [hin w hi]
      exact h.height_pullMap_iff (hplanar.subset (B.mapsTo_planar hi)).1 hr
    · obtain ⟨u, hu, θ, rfl, e⟩ := hfr w ⟨subset_closure hw, hi⟩
      rw [e, B.toSphere_rim u hu θ 0 (by norm_num), Complex.ofReal_zero, zero_mul, hStube]
      exact h.height_line_iff (htip u hu) hr θ

/-- **The level discs over the returns**: one family in the trace of the edge with a disc at each
middle level that is regular for the piece and has a return. -/
theorem exists_levelDiscs
    (hplanar : ∃ F : Finset (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (↥(P.edge \ P.filled) ≃ₜ
        ↥(F : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ)) :
    ∃ 𝒟 : LevelDiscs K ((coreCircle W.tube)ᶜ ∩ pullMap W Φ ⁻¹' P.edge),
      ∀ r ∈ Ioo W.bottom W.top, P.IsRegularLevel levelHeight r →
        ∀ g, P.IsReturn levelHeight r g → ∃ D, D ∈ 𝒟.discs r := by
  obtain ⟨F, ⟨ξ⟩⟩ := hplanar
  obtain ⟨S, hStube, hSplanar, hmarks, -⟩ := h.exists_surgerySphere F ξ one_ne_zero
  obtain ⟨p, hp⟩ := h.nonempty
  obtain ⟨u, ⟨hu, -⟩, -⟩ := existsUnique_ray h.pos_slope (h.norm_points p hp).1 (.inl rfl)
  obtain ⟨B⟩ := S.exists_blowup ⟨u, (hmarks u).2 (starFunction_eq_zero_iff.2 ⟨p, hp, hu⟩)⟩
  obtain ⟨f, hf, hint, hfr, hfin, hlevel⟩ :=
    h.exists_pullDomain hStube hSplanar (fun u => (hmarks u).1) B
  obtain ⟨𝒟, h𝒟⟩ := B.exists_levelDiscs
  rw [← hSplanar]
  refine ⟨𝒟, fun r hr hl g hg => ?_⟩
  have hr' := Ioo_subset_Icc_self hr
  have him : ∀ x : ℝ, (Circle.exp x : ℂ).im = sin x := fun x => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hball : MapsTo g (ball 0 1) (P.edge \ P.filled) := fun w hw =>
    ⟨hg.mapsTo_edge (ball_subset_closedBall hw), fun hwf =>
      (mem_ball_zero_iff.1 hw).ne (hg.mem_filled w (ball_subset_closedBall hw) hwf).1⟩
  obtain ⟨L, hL, hLf⟩ := exists_isSideDisc_lift B.isCompact_domain hf hint hfr
    disjoint_sdiff_left hfin hg.isDiscMap hball
    (fun s hs => ⟨hg.mapsTo_edge (exp_mem_closedBall _), fun hsf => by
      refine (hg.mem_filled _ (exp_mem_closedBall _) hsf).2.not_gt ?_
      rw [him]
      exact sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs.1)
        (mul_lt_of_lt_one_right pi_pos hs.2)⟩)
    fun s hs => hg.lower ⟨Circle.norm_coe _, by
      rw [him, mul_add, mul_one, add_comm, sin_add_pi, neg_nonpos]
      exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hs.1)
        (mul_le_of_le_one_right pi_pos.le hs.2)⟩
  obtain ⟨Q, hQ⟩ := (h.isRegularLevel_blowup hSplanar hr hl B).exists_low_or_high hL fun s hs => by
    obtain ⟨hd, he⟩ := hLf _ (exp_mem_closedBall (π * s))
    refine sub_eq_zero.2 ((hlevel r hr' _ hd).1 ?_)
    rw [he]
    refine (hg.upper ⟨Circle.norm_coe _, ?_⟩).2
    rw [him]
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hs.1)
      (mul_le_of_le_one_right pi_pos.le hs.2)
  exact h𝒟 r (fun _ => deriv_height_ne_zero hr')
    (fun _ hz hzr => h.fderiv_height_blowup_ne_zero hSplanar hr hl B hz hzr) Q
    (hQ.imp_right fun hQ => by simpa only [neg_sub] using hQ)

end Canon.Sutured.IsWindowPush

end
