import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.AdaptTube
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.DiscLift
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Coordinate
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic

/-!
# A good level from a regular level without low or high discs

A level of the height that crosses the knot transversely, is regular on the trace of the reducing
sphere and on the blown-up domain has neither a low nor a high disc gives a good level: it is moved
along the tube to meet the tube in meridian discs, and a trivial arc on the moved level would
give a low disc or a high one.

## Main results

* `Canon.PropertyR.SurgerySphere.surjective_mfderiv_pair`
* `Canon.PropertyR.SurgerySphere.exists_goodLevel`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

open ThinPosition

local instance goodLevelExists_nonempty : Nonempty SphereThree := ⟨toSphereThree 0⟩

local instance goodLevelExists_nonempty_sphere :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

variable {K : Knot} (S : SurgerySphere K)

/-- A function with a curve in the trace along which it moves is, paired with the collar
coordinate, submersive. -/
theorem surjective_mfderiv_pair {g : SphereThree → ℝ} {x : SphereThree}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g x) (hx : x ∈ S.planar) {y : S.domain}
    {γ : S.domain → SphereThree} (hγ : MDifferentiableAt (𝓡 2) (𝓡 3) γ y) (hγy : γ y = x)
    (hγp : ∀ p, γ p ∈ S.planar) (hne : mfderiv (𝓡 2) 𝓘(ℝ) (g ∘ γ) y ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun q => (g q, S.coordinate q)) x) := by
  set pair : SphereThree → ℝ × ℝ := fun q => (g q, S.coordinate q)
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) pair x
  have hpair : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) pair x :=
    hg.prodMk_space
      ((S.contMDiffAt_coordinate (S.planar_eq.subset hx).1).mdifferentiableAt (by simp))
  -- along the curve only the function moves
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 2) 𝓘(ℝ) (g ∘ γ) y v ≠ (0 : ℝ) := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  have hzero : ∀ p, S.coordinate (γ p) = 0 := fun p => by
    obtain ⟨-, q, hq : S.collar (q, 0) = S.map (γ p)⟩ := hγp p
    rw [coordinate, ← hq, leftInverse_invFun S.collar_isOpenEmbedding.injective (q, (0 : ℝ))]
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (fun p => (g (γ p), (0 : ℝ))) y
      ((mfderiv (𝓡 2) 𝓘(ℝ) (g ∘ γ) y).prod 0) := by
    have h := ((hγy ▸ hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g (γ y)).comp y hγ).hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) y)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hγp' : pair ∘ γ = fun p => (g (γ p), (0 : ℝ)) := funext fun p => by simp [pair, hzero p]
  have h2 := ((hγy.symm ▸ hpair :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) pair (γ y))).hasMFDerivAt.comp y hγ.hasMFDerivAt
  rw [hγp', hγy] at h2
  have ha : L (mfderiv (𝓡 2) (𝓡 3) γ y v) = ((mfderiv (𝓡 2) 𝓘(ℝ) (g ∘ γ) y v : ℝ), (0 : ℝ)) :=
    DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) v
  -- across it the coordinate moves
  obtain ⟨hcore, w, hw : S.collar (w, 0) = S.map x⟩ := hx
  let δ : ℝ → SphereThree := fun t => invFunOn S.map (coreCircle S.tube)ᶜ (S.collar (w, t))
  have hinv := contMDiffAt_invFunOn_of_injOn S.isOpen_compl_core S.injOn_map hcore
    (S.isLocalDiffeomorphAt_map hcore)
  have hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t : ℝ => S.collar (w, t) :=
    S.collar_isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hδ : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ δ 0 := by
    have h := hinv.1
    rw [← hw] at h
    exact h.comp (0 : ℝ) (hc 0)
  have hδ0 : δ 0 = x := by
    show invFunOn S.map _ (S.collar (w, 0)) = x
    rw [hw]
    exact S.injOn_map.leftInvOn_invFunOn hcore
  have hid : (fun t => (pair (δ t)).2) =ᶠ[𝓝 0] fun t => t := by
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), S.collar (w, t) ∈ S.map '' (coreCircle S.tube)ᶜ := by
      rw [S.image_map]
      refine hc.continuous.continuousAt.preimage_mem_nhds ?_
      exact (isCompact_range ((S.gluing.newTube_isOpenEmbedding ()).continuous.comp
        (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl.mem_nhds
          (S.image_map.subset ⟨x, hcore, hw.symm⟩)
    filter_upwards [hev] with t ht
    show (invFun S.collar (S.map (δ t))).2 = t
    rw [invFunOn_eq ht, leftInverse_invFun S.collar_isOpenEmbedding.injective (w, t)]
  obtain ⟨b, hb⟩ : ∃ b, (L b).2 = (1 : ℝ) := by
    refine ⟨mfderiv 𝓘(ℝ) (𝓡 3) δ 0 (1 : ℝ), ?_⟩
    have h3 := ((hδ0.symm ▸ hpair :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) pair (δ 0))).hasMFDerivAt.comp
      (0 : ℝ) (hδ.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [hδ0] at h3
    have h4 : HasFDerivAt (fun t => pair (δ t)) _ (0 : ℝ) := hasMFDerivAt_iff_hasFDerivAt.1 h3
    exact (hasDerivAt_id' (0 : ℝ)).unique
      (((hasFDerivAt_snd (𝕜 := ℝ)).comp (0 : ℝ) h4).hasDerivAt.congr_of_eventuallyEq hid.symm)
      |>.symm
  set a : ℝ := mfderiv (𝓡 2) 𝓘(ℝ) (g ∘ γ) y v
  set vγ : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) γ y v
  rintro ⟨p, q⟩
  refine ⟨((p - q * (L b).1) / a) • vγ + q • b, ?_⟩
  show L _ = _
  rw [map_add, map_smul, map_smul, ha]
  refine Prod.ext ?_ ?_
  · show (p - q * (L b).1) / a * a + q * (L b).1 = p
    rw [div_mul_cancel₀ _ hv]
    ring
  · show (p - q * (L b).1) / a * 0 + q * (L b).2 = q
    rw [hb]
    ring

/-- A regular level without low and high discs on the blown-up domain, crossing the knot
transversely, gives a good level: the pull-back of the level by a diffeomorphism that keeps the
trace and carries each meridian disc radially into one. -/
theorem exists_goodLevel (B : S.Blowup) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1)
    (hmeet : ∃ θ, tubeHeight S.tube (θ, 0) = r)
    (hcore : ∀ θ, tubeHeight S.tube (θ, 0) = r →
      deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0)
    (hpiece : ∀ x : S.domain, S.paramHeight x = r → ¬ IsCriticalPoint (𝓡 2) S.paramHeight x)
    (hlevel : IsRegularLevel B.domain fun z => (B.toSphere z).1 3 - r)
    (hlow : ∀ P, ¬ IsLowDisc B.domain (fun z => (B.toSphere z).1 3 - r) P)
    (hhigh : ∀ P, ¬ IsLowDisc B.domain (fun z => r - (B.toSphere z).1 3) P) :
    ∃ (L : S.GoodLevel) (H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (ζ : Circle × ℂ → Circle)
      (c : ℂ → ℝ), Continuous ζ ∧ Continuous c ∧ (∀ w, 0 < c w) ∧ (∀ w, ‖w‖ ≤ 1 → c w ≤ 1) ∧
      (∀ z w, H (S.tube (z, w)) = S.tube (ζ (z, w), c w • w)) ∧
      (∀ x ∉ range S.tube, H x = x) ∧ ∀ x, L.side x = (H x).1 3 - r := by
  obtain ⟨H, ζ, c, pts, hζ, hc, hc0, hc1, hpts, hH, hfix, hmem, hcross⟩ :=
    exists_adaptedLevel S.seifert.1.isOpenEmbedding S.seifert.1.isLocalDiffeomorph hmeet hcore
  obtain ⟨col, hcol, hcold, hcol0, hcolpos⟩ := exists_levelCollar hr
  have hplanar := S.mem_planar_iff_of_tube hc0 hH hfix
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x : SphereThree => x.1 3 := contMDiff_sphereHeight
  have hside : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (H x).1 3 - r :=
    (hh.comp H.contMDiff).sub contMDiff_const
  refine ⟨{ side := fun x => (H x).1 3 - r, collar := H.symm ∘ col, contMDiff_side := hside,
            collar_isOpenEmbedding := H.symm.toHomeomorph.isOpenEmbedding.comp hcol,
            collar_isLocalDiffeomorph := fun p =>
              (hcold p).comp _ _ (H.symm.isLocalDiffeomorph _),
            side_eq_zero_iff := fun x => ?_, side_collar_pos := fun y t => ?_,
            points := pts, points_nonempty := hpts,
            tube_mem_iff := fun z w hw => sub_eq_zero.trans (hmem z w hw),
            crossing := fun z hz => ?_, transverse := fun x hx hx0 => ?_,
            no_trivialArc := fun D hD => ?_ }, H, ζ, c, hζ, hc, hc0, hc1, hH, hfix, fun _ => rfl⟩
  · rw [sub_eq_zero, hcol0]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by simp only [comp_apply, hy, H.symm_apply_apply]⟩,
      fun ⟨y, hy⟩ => ⟨y, by rw [← hy]; simp⟩⟩
  · simpa using hcolpos y t
  · rw [deriv_sub_const]
    exact hcross z hz
  · -- a point of the piece at the level is not critical
    obtain ⟨p, hp⟩ := S.range_param.symm.subset ((hplanar x).2 hx)
    refine S.surjective_mfderiv_pair (γ := H.symm ∘ S.param) (y := p)
      ((hside x).mdifferentiableAt (by simp)) hx
      (((H.symm.contMDiff.comp S.contMDiff_param) p).mdifferentiableAt (by simp))
      (by simp [hp]) (fun q => (hplanar _).1 (by
        simp only [comp_apply, H.apply_symm_apply]
        exact S.range_param.subset ⟨q, rfl⟩)) fun h0 => ?_
    refine hpiece p ?_ ⟨(S.contMDiff_paramHeight p).mdifferentiableAt (by simp), ?_⟩
    · show (S.param p).1 3 = r
      rw [hp]
      exact sub_eq_zero.1 hx0
    · have heq : (fun x => (H x).1 3 - r) ∘ H.symm ∘ S.param = fun q => S.paramHeight q - r :=
        funext fun q => by simp [paramHeight]
      rw [heq] at h0
      have h := ((S.contMDiff_paramHeight p).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const r p)
      rw [show (fun q => S.paramHeight q - r) = S.paramHeight - fun _ => r from rfl,
        h.mfderiv] at h0
      exact (sub_zero _).symm.trans h0
  · -- a trivial arc would give a low or a high disc
    obtain ⟨Φ, hΦc, hΦi, hΦ⟩ := B.exists_lift H.continuous H.injective hζ hc hc0 hc1 hH hfix
    set E := {y | S.collar (y, (0 : ℝ)) ∉ S.newTube '' (univ ×ˢ ball 0 (1 / 2))}
    have hDc : ContinuousOn (fun w => S.collar (D w, 0)) (closedBall 0 1) :=
      S.collar_isOpenEmbedding.continuous.comp_continuousOn
        (hD.continuousOn.prodMk continuousOn_const)
    have hDE : MapsTo D (closedBall 0 1) E := by
      intro w hw
      have hcl : IsClosed (S.newTube '' (univ ×ˢ ball (0 : ℂ) (1 / 2)))ᶜ :=
        ((S.gluing.newTube_isOpenEmbedding ()).isOpenMap _
          (isOpen_univ.prod isOpen_ball)).isClosed_compl
      have hball : MapsTo (fun w => S.collar (D w, 0)) (ball 0 1)
          (S.newTube '' (univ ×ˢ ball (0 : ℂ) (1 / 2)))ᶜ := fun v hv h =>
        (mem_ball_zero_iff.1 hv).ne ((hD.mem_newTube_iff v (ball_subset_closedBall hv)).1
          (image_mono (Set.prod_mono le_rfl ball_subset_closedBall) h)).1
      refine hcl.closure_subset (hball.closure_of_continuousOn
        (hDc.mono (closure_ball (0 : ℂ) one_ne_zero).le) ?_)
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    have hin : ∀ w ∈ closedBall (0 : ℂ) 1, ¬ (‖w‖ = 1 ∧ w.im ≤ 0) →
        S.collar (D w, 0) ∉ S.newTube '' (univ ×ˢ closedBall 0 (1 / 2)) :=
      fun w hw hn h => hn ((hD.mem_newTube_iff w hw).1 h)
    have hexp : ∀ t, (Circle.exp t : ℂ).im = Real.sin t := fun t => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hsin : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (Circle.exp (Real.pi * s) : ℂ).im := fun s hs => by
      rw [hexp]
      exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
        (by nlinarith [hs.2, Real.pi_pos])
    have hP : IsSideDisc B.domain (Φ ∘ D) := by
      refine ⟨hΦc.comp hD.continuousOn hDE, hΦi.comp hD.injOn hDE, fun w hw => ?_,
        fun s hs => ?_, fun s hs => ?_⟩
      · exact ((hΦ _ (hDE (ball_subset_closedBall hw))).2 (hin w (ball_subset_closedBall hw)
          fun h => (mem_ball_zero_iff.1 hw).ne h.1)).1
      · exact ((hΦ _ (hDE (exp_mem_closedBall _))).2 (hin _ (exp_mem_closedBall _)
          fun h => (hsin s hs).not_ge h.2)).1
      · refine (hΦ _ (hDE (exp_mem_closedBall _))).1
          ((hD.mem_newTube_iff _ (exp_mem_closedBall _)).2 ⟨Circle.norm_coe _, ?_⟩)
        rw [hexp, mul_add, mul_one, Real.sin_add]
        simp only [Real.sin_pi, zero_mul, Real.cos_pi, neg_mul, one_mul, zero_add,
          Left.neg_nonpos_iff]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
          (by nlinarith [hs.2, Real.pi_pos])
    set G : ℂ → ℝ := fun z => (B.toSphere z).1 3 - r
    have hupIoo : EqOn (fun s => G (upperRim (Φ ∘ D) s)) (fun _ => 0) (Ioo 0 1) := fun s hs => by
      obtain ⟨x, hx, hx0, hxD⟩ := hD.upper _ (Circle.norm_coe _) (hsin s hs)
      obtain ⟨-, hval⟩ := (hΦ _ (hDE (exp_mem_closedBall _))).2 (hin _ (exp_mem_closedBall _)
        fun h => (hsin s hs).not_ge h.2)
      obtain ⟨x', hx', hcase⟩ := hval x hx hxD
      have hHx' : (H x').1 3 = r := by
        rcases hcase with rfl | ⟨z, v, v', hv, hv', rfl, rfl⟩
        · exact sub_eq_zero.1 hx0
        · exact (hmem z v' hv').2 ((hmem z v hv).1 (sub_eq_zero.1 hx0))
      show (B.toSphere (Φ (D _))).1 3 - r = 0
      rw [hx', hHx', sub_self]
    have hcont : ContinuousOn (fun s => G (upperRim (Φ ∘ D) s)) (Icc 0 1) :=
      hlevel.continuousOn.comp (hP.continuousOn_upperRim) fun s hs => by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
        · exact hlevel.isClosed.frontier_subset
            (IsSideDisc.upperRim_zero (Φ ∘ D) ▸ hP.lower 1 (right_mem_Icc.2 zero_le_one))
        · exact hlevel.isClosed.frontier_subset
            (IsSideDisc.upperRim_one (Φ ∘ D) ▸ hP.lower 0 (left_mem_Icc.2 zero_le_one))
        · exact interior_subset (hP.upper s hs)
    have hup := hupIoo.of_subset_closure hcont continuousOn_const Ioo_subset_Icc_self
      (closure_Ioo zero_ne_one).ge
    obtain ⟨Q, hQ | hQ⟩ := hlevel.exists_low_or_high hP hup
    · exact hlow Q hQ
    · refine hhigh Q ?_
      simpa only [G, neg_sub] using hQ

end Canon.PropertyR.SurgerySphere

end
