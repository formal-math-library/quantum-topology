import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.BigonMotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.TransversePush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Turn.DiscShift

/-!
# Bigons between a disc and the sheet on the edge

A diffeomorphism that keeps the sets of a piece and moves nothing at the cores carries the discs of
a frame to those of one with the same cores. So a bigon in the edge, off sutures and cores, whose
upper side is all that it holds of the discs and whose lower side is in the rim of a sheet, is
pushed away: the discs then meet the rim in fewer points, and a small push inside makes them
transversal to the sheet again.

## Main results

* `Canon.Sutured.Frame.exists_moved_keeping_cores`
* `Canon.Sutured.Frame.finite_rim`
* `Canon.Sutured.Frame.exists_moved_of_rimBigon`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} (F : Frame O P)

/-- A diffeomorphism that keeps the sets of the piece and fixes all points outside a closed set on
which the cores are negative moves the discs of the frame and keeps the cores. -/
theorem exists_moved_keeping_cores {e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hP : Piece.HasSameSets P (P.comap e)) {L : Set N} (hL : IsClosed L)
    (hfix : ∀ x ∉ L, e x = x) (hneg : ∀ x ∈ L, ∀ i, F.core i x < 0) :
    ∃ (F' : Frame O P) (σ : Fin F'.card ≃ Fin F.card),
      F'.measure = F.measure ∧ F'.disc = F.disc ∘ e ∧
      (∀ i, F'.core i = F.core (σ i) ∧ F'.label i = F.label (σ i)) ∧
      discSet P F'.core F'.disc = e ⁻¹' discSet P F.core F.disc := by
  obtain ⟨G, h, hcore, hlab, hdisc, hm⟩ := F.exists_moved hP
  let k : Fin G.card → N → ℝ := fun i => F.core (Fin.cast h i)
  have hmaps : ∀ x ∈ L, e x ∈ L := fun x hx => by
    by_contra hn
    exact hn ((e.injective (hfix _ hn)).symm ▸ hx)
  have hcase : ∀ i x, (G.core i x = k i x) ∨ (G.core i x < 0 ∧ k i x < 0) := fun i x => by
    by_cases hx : x ∈ L
    · exact .inr ⟨by rw [hcore]; exact hneg _ (hmaps x hx) _, hneg x hx _⟩
    · exact .inl (by rw [hcore, comp_apply, hfix x hx])
  have hle : ∀ i x, G.core i x ≤ 0 ↔ k i x ≤ 0 := fun i x =>
    (hcase i x).elim (fun hx => by rw [hx]) fun hx => iff_of_true hx.1.le hx.2.le
  have hlt : ∀ i x, G.core i x < 0 ↔ k i x < 0 := fun i x =>
    (hcase i x).elim (fun hx => by rw [hx]) fun hx => iff_of_true hx.1 hx.2
  have hzero : ∀ i x, G.core i x = 0 ↔ k i x = 0 := fun i x =>
    (hcase i x).elim (fun hx => by rw [hx]) fun hx => iff_of_false hx.1.ne hx.2.ne
  have hgerm : ∀ i x, k i x = 0 → k i =ᶠ[𝓝 x] G.core i := fun i x hx => by
    filter_upwards [hL.isOpen_compl.mem_nhds fun hxL => (hneg x hxL _).ne hx] with y hy
    rw [hcore, comp_apply, hfix y hy]
  have hoff : offCores P k = offCores P G.core := Set.ext fun x =>
    and_congr_right fun _ => forall_congr' fun i => (hle i x).symm
  have hset : discSet P k G.disc = discSet P G.core G.disc := by rw [discSet, discSet, hoff]
  have hU : {y | 0 < P.height y ∧ (∀ i, k i y < 0) ∧ G.disc y ≠ 1} =
      {y | 0 < P.height y ∧ (∀ i, G.core i y < 0) ∧ G.disc y ≠ 1} := Set.ext fun x =>
    and_congr_right fun _ => and_congr_left' (forall_congr' fun i => (hlt i x).symm)
  have hZ : ∀ i, {y | k i y = 0} = {y | G.core i y = 0} := fun i =>
    Set.ext fun x => (hzero i x).symm
  let F' : Frame O P :=
    { card := G.card
      core := k
      label := G.label
      disc := G.disc
      isStage_label := G.isStage_label
      isShrunk := fun i => hlab i ▸ F.isShrunk (Fin.cast h i)
      disjoint := fun i j hij => F.disjoint fun hc => hij (Fin.cast_injective h hc)
      core_transverse := fun i => F.core_transverse (Fin.cast h i)
      mouth := fun i => F.mouth (Fin.cast h i)
      mouth_off_sutures := fun i => F.mouth_off_sutures (Fin.cast h i)
      discsRetreat := fun i => F.discsRetreat (Fin.cast h i)
      exists_loop := fun i => F.exists_loop (Fin.cast h i)
      contMDiff := G.contMDiff
      norm_eq_one := hoff ▸ G.norm_eq_one
      regular := hset ▸ G.regular
      transverse_edge := hset ▸ G.transverse_edge
      transverse_sutures := hset ▸ G.transverse_sutures
      transverse_core := fun i x hx hi => by
        rw [((hgerm i x hi).prodMk (EventuallyEq.refl _ fun y => (G.disc y).im)).mfderiv_eq]
        exact G.transverse_core i x (hset.le hx) ((hzero i x).2 hi)
      transverse_mouth := fun i x hx h0 hi => by
        rw [((EventuallyEq.refl _ P.height).prodMk
          ((hgerm i x hi).prodMk (EventuallyEq.refl _ fun y => (G.disc y).im))).mfderiv_eq]
        exact G.transverse_mouth i x (hset.le hx) h0 ((hzero i x).2 hi)
      isDisc := hset ▸ G.isDisc
      simplyConnected := fun x h1 h2 h3 => by
        rw [hU]
        exact G.simplyConnected x h1 (fun i => (hlt i x).2 (h2 i)) h3
      isPreconnected_collar := fun i => by
        simp only [← hzero]
        exact G.isPreconnected_collar i
      isPreconnected_bottom := fun x hx => by
        simp only [hset, ← hzero] at hx ⊢
        exact G.isPreconnected_bottom x hx
      two_le_crossings := fun x hx hd => by
        simp only [hset, hZ] at hx hd ⊢
        exact G.two_le_crossings x hx hd }
  refine ⟨F', finCongr h, ?_, hdisc, fun i => ⟨rfl, hlab i⟩, ?_⟩
  · have hd : F'.discs = G.discs := by simp only [Frame.discs, F', hset]
    have hs : F'.squares = G.squares := by simp only [Frame.squares, hd, F', hZ]
    have hf : F'.freeDiscs = G.freeDiscs := by rw [Frame.freeDiscs, Frame.freeDiscs, hd, hs]
    have hp : F'.posDiscs = G.posDiscs := by rw [Frame.posDiscs, Frame.posDiscs, hf]
    have hr : F'.regions = G.regions := by simp only [Frame.regions, F', hU]
    have hpr : F'.posRegions = G.posRegions := by rw [Frame.posRegions, Frame.posRegions, hr, hp]
    rw [← hm]
    simp only [Frame.measure, Frame.collarIndex, Frame.total, hs, hf, hp, hpr]
    rfl
  · show discSet P k G.disc = _
    rw [hset]
    ext x
    simp only [discSet, offCores, mem_inter_iff, mem_ofPred_eq, mem_preimage, hdisc, comp_apply]
    refine and_congr_left' (and_congr ?_ ?_)
    · exact (Set.ext_iff.1 hP.side_eq x).symm
    · exact ⟨fun hx i => by
        obtain ⟨j, rfl⟩ := (finCongr h).surjective i
        simpa [hcore, finCongr_apply] using hx j, fun hx i => by rw [hcore]; exact hx _⟩

variable {F} [T2Space N] [SigmaCompactSpace N] {φ : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Off the cores the disc map is one where it is real and not negative. -/
private theorem disc_eq_one {x : N} (hx : x ∈ offCores P F.core) (him : (F.disc x).im = 0)
    (hre : 0 ≤ (F.disc x).re) : F.disc x = 1 := by
  have hn := F.norm_eq_one x hx
  rw [← Complex.abs_re_eq_norm.2 him, abs_of_nonneg hre] at hn
  exact Complex.ext hn him

omit [SigmaCompactSpace N] in
/-- A sheet and discs transversal on the edge meet there in finitely many points. -/
theorem finite_rim (hφ : P.IsSheet φ)
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x)) :
    (discSet P F.core F.disc ∩ P.edge ∩ φ ⁻¹' {1}).Finite := by
  refine ((F.isCompact_discSet.inter_right P.isCompact_edge.isClosed).inter_right
    (isClosed_singleton.preimage hφ.contMDiff.continuous)).finite ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_
  obtain ⟨c, hpc, hc⟩ := exists_submersionChart (P.isCompactSide.contMDiff.prodMk_space
    (hφ.contMDiff_im.prodMk_space (Complex.imCLM.contMDiff.comp F.contMDiff)))
    (htre p hp.1.1 hp.1.2 hp.2) (k := 0) (by simp)
  refine ⟨c.source, c.open_source, ext fun q => ⟨fun hq => ?_, ?_⟩⟩
  · refine c.injOn hq.1 hpc (Prod.ext ?_ (Subsingleton.elim _ _))
    rw [hc q hq.1, hc p hpc]
    simp [show P.height q = 0 from hq.2.1.2, show P.height p = 0 from hp.1.2,
      show φ q = 1 from hq.2.2, show φ p = 1 from hp.2, show F.disc q = 1 from hq.2.1.1.2,
      show F.disc p = 1 from hp.1.1.2]
  · rintro rfl
    exact ⟨hpc, hp⟩

/-- **A clean rim bigon is pushed off.** The discs of the new frame, with the same cores and the
same measure, meet the rim of the sheet in fewer points and are unchanged near the cores. -/
theorem exists_moved_of_rimBigon (hφ : P.IsSheet φ) {g : ℂ → N} (hg : IsDiscMap g)
    (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hcore : ∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0)
    (hdisc : g '' closedBall 0 1 ∩ discSet P F.core F.disc = g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hsheet : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    (hoff : ∀ x ∈ discSet P F.core F.disc, x ∈ P.sutures → φ x ≠ 1) :
    ∃ (F' : Frame O P) (e : Fin F'.card ≃ Fin F.card),
      F'.measure = F.measure ∧
      (∀ i, F'.core i = F.core (e i) ∧ F'.label i = F.label (e i)) ∧
      (∀ i, ∀ x, F.core i x = 0 → F'.disc =ᶠ[𝓝 x] F.disc) ∧
      (∀ x ∈ discSet P F'.core F'.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => ((φ y).im, (F'.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F'.core F'.disc, P.height x = 0 → φ x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ y).im, (F'.disc y).im)) x)) ∧
      (∀ x ∈ discSet P F'.core F'.disc, x ∈ P.sutures → φ x ≠ 1) ∧
      (discSet P F'.core F'.disc ∩ P.edge ∩ φ ⁻¹' {1}).ncard <
        (discSet P F.core F.disc ∩ P.edge ∩ φ ⁻¹' {1}).ncard := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P.height := P.isCompactSide.contMDiff
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  set W : Set N := {x | ∀ i, F.core i x < 0} \ P.sutures
  have hW : IsOpen W := by
    refine IsOpen.sdiff ?_ P.isCompact_sutures.isClosed
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const
  set A := discSet P F.core F.disc ∩ P.edge
  set B := P.rim φ
  have hre : IsOpen {y | 0 < (F.disc y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp F.contMDiff.continuous)
  have hAU : A ∩ (W ∩ {y | 0 < (F.disc y).re}) =
      P.edge ∩ (W ∩ {y | 0 < (F.disc y).re}) ∩ (fun y => (F.disc y).im) ⁻¹' {0} := Set.ext fun y =>
    ⟨fun hy => ⟨⟨hy.1.2, hy.2⟩, by simp [show F.disc y = 1 from hy.1.1.2]⟩, fun hy => by
      have ho : y ∈ offCores P F.core :=
        ⟨(show P.height y = 0 from hy.1.1).ge, fun i => (hy.1.2.1.1 i).le⟩
      exact ⟨⟨⟨ho, disc_eq_one ho hy.2 (le_of_lt hy.1.2.2)⟩, hy.1.1⟩, hy.1.2⟩⟩
  have hApos : ∀ x ∈ A, 0 < (F.disc x).re := fun x hx => by
    simp [show F.disc x = 1 from hx.1.2]
  have hA : P.IsCurveIn W A := ⟨inter_subset_right,
    F.isCompact_discSet.isClosed.inter P.isCompact_edge.isClosed, fun x hx =>
      ⟨_, _, hW.inter hre, ⟨hx.2, hApos x hx.1⟩, hd, hAU, F.transverse_edge x hx.1.1 hx.1.2⟩⟩
  obtain ⟨hBc, -⟩ := P.isCurve_rim hφ
  have hB : P.IsCurveIn W B := hBc.isCurveIn W
  have hAB : P.Crosses (A ∩ W) (B ∩ W) := fun x hx => by
    obtain ⟨q, U, hU, hxU, -, hBU, -⟩ := hBc.regular x hx.2.1
    set Ω := W ∩ {y | 0 < (F.disc y).re} ∩ {y | 0 < (φ y).re}
    refine ⟨fun y => (F.disc y).im, fun y => (φ y).im, Ω, (hW.inter hre).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)),
      ⟨⟨hx.1.2, hApos x hx.1.1⟩, by simp [show φ x = 1 from hx.2.1.2]⟩, hd, hφ.contMDiff_im,
      ?_, ?_, ?_⟩
    · ext y
      have := Set.ext_iff.1 hAU y
      simp only [Ω, mem_inter_iff, mem_preimage] at this ⊢
      tauto
    · ext y
      refine ⟨fun hy => ⟨⟨hy.1.1.1, hy.2⟩, by simp [show φ y = 1 from hy.1.1.2]⟩, fun hy => ?_⟩
      refine ⟨⟨⟨hy.1.1, ?_⟩, hy.1.2.1.1⟩, hy.1.2⟩
      have hn := hφ.norm_eq_one y (show P.height y = 0 from hy.1.1).ge
      rw [← Complex.abs_re_eq_norm.2 hy.2, abs_of_pos hy.1.2.2] at hn
      exact Complex.ext hn hy.2
    · exact surjective_mfderiv_clm_comp
        (L := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))
        ((hmd hh x).prodMk_space ((hmd hφ.contMDiff_im x).prodMk_space (hmd hd x)))
        (fun p => ⟨(p.1, p.2.2, p.2.1), rfl⟩) (htre x hx.1.1.1 hx.1.1.2 hx.2.1.2)
  have hC : P.IsCurveIn W ∅ := ⟨empty_subset _, isClosed_empty, fun x hx => hx.1.elim⟩
  -- the bigon
  have hgA : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} A := fun w hw =>
    ⟨(hdisc.ge (mem_image_of_mem g hw)).2,
      (hedge (mem_image_of_mem g (mem_closedBall_zero_iff.2 hw.1.le))).1⟩
  have hgB : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} B := fun w hw =>
    ⟨(hedge (mem_image_of_mem g (mem_closedBall_zero_iff.2 hw.1.le))).1, hsheet hw⟩
  have hupper : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ A → ‖z‖ = 1 ∧ 0 ≤ z.im := fun z hz hzA => by
    obtain ⟨w, hw, hwz⟩ := hdisc.le ⟨mem_image_of_mem g hz, hzA.1⟩
    rwa [← hg.injOn (mem_closedBall_zero_iff.2 hw.1.le) hz hwz]
  have hball : A ∩ g '' ball 0 1 = ∅ := eq_empty_iff_forall_notMem.2 fun _ hx => by
    obtain ⟨hxA, z, hz, rfl⟩ := hx
    exact (mem_ball_zero_iff.1 hz).ne (hupper z (ball_subset_closedBall hz) hxA).1
  obtain ⟨T, L, hLc, hLW, hTh, hTL, -, hTA, hTO⟩ := Piece.exists_motion_bigon hA hB hC hAB
    (fun x hx => hx.2.1.elim) (fun x hx => hx.1.1.elim) (inter_empty _) ⟨hg, hgA, hgB⟩
    (fun z hz => (hedge (mem_image_of_mem g hz)).1)
    (fun z hz hzi hzA => hzi.not_ge (hupper z (mem_closedBall_zero_iff.2 hz.le) hzA).2)
    (fun z _ => by simp [hball])
    (fun f _ _ hf => (hf (x := 1) (by simp)).elim)
    (fun ⟨f, hf, _⟩ => (hf.upper (x := 1) (by simp)).elim)
    (fun ⟨f, hf, _⟩ => (hf.lower (x := 1) (by simp)).elim) hW
    (fun x hx => ⟨hcore x hx, (hedge hx).2⟩)
  -- the pullback by the motion
  let e₁ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := T.invFun 1
      invFun := T.toFun 1
      left_inv := T.right_inv 1
      right_inv := T.left_inv 1
      contMDiff_toFun := T.contMDiff_invFun_apply 1
      contMDiff_invFun := T.contMDiff_toFun_apply 1 }
  have hinv : ∀ s, ∀ x ∉ L, T.invFun s x = x := fun s x hx => by
    conv_lhs => rw [← hTL s x hx]
    exact T.left_inv s x
  have hinvh : ∀ s x, P.height (T.invFun s x) = P.height x := fun s x => by
    rw [← hTh s (T.invFun s x), T.right_inv]
  have hfix₁ : ∀ x ∉ L, e₁ x = x := hinv 1
  have hh₁ : ∀ x, P.height (e₁ x) = P.height x := hinvh 1
  have hinvL : ∀ s, ∀ x ∈ L, T.invFun s x ∈ L := fun s x hx => by
    by_contra hn
    exact hn ((LeftInverse.injective (T.right_inv s) (hinv s _ hn)).symm ▸ hx)
  have hoff₁ : ∀ x, x ∈ offCores P F.core → e₁ x ∈ offCores P F.core := fun x hx => by
    by_cases hxL : x ∈ L
    · exact ⟨by rw [hh₁]; exact hx.1, fun i => ((hLW (hinvL 1 x hxL)).1 i).le⟩
    · rwa [hfix₁ x hxL]
  have hnear₁ : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, e₁ y = y := fun x hx =>
    eventually_of_mem (hLc.isClosed.isOpen_compl.mem_nhds hx) hfix₁
  set f : N → ℝ := fun y => (φ y).im
  set g₁ : N → ℝ := fun y => (F.disc (e₁ y)).im
  have hg₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₁ := hd.comp e₁.contMDiff
  -- on the edge the moved discs are transversal to the sheet
  have hedge₁ : ∀ x, P.height x = 0 → φ x = 1 → e₁ x ∈ discSet P F.core F.disc →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, f y, g₁ y)) x) := by
    intro x hx0 hx1 hxd
    by_cases hxL : x ∈ L
    swap
    · rw [EventuallyEq.mfderiv_eq ((hnear₁ x hxL).mono fun y hy => by simp only [f, g₁, hy] :
        (fun y => (P.height y, f y, g₁ y)) =ᶠ[𝓝 x]
          fun y => (P.height y, (φ y).im, (F.disc y).im))]
      exact htre x (by rwa [hfix₁ x hxL] at hxd) hx0 hx1
    have hxT : x ∈ T.toFun 1 '' A ∩ B := ⟨⟨e₁ x, ⟨hxd, by
      show P.height (e₁ x) = 0
      rw [hh₁, hx0]⟩, T.right_inv 1 x⟩, hx0, hx1⟩
    obtain ⟨⟨hxA, -⟩, -⟩ := hTA hxT
    obtain ⟨Ω, hΩ, hxΩ, hTAΩ⟩ := hTO x hxT
    have hswap : ∀ {a b : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, a y, b y)) x) →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, b y, a y)) x) :=
      fun ha hb hs => surjective_mfderiv_clm_comp
        (L := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))
        ((hmd hh x).prodMk_space ((hmd ha x).prodMk_space (hmd hb x)))
        (fun p => ⟨(p.1, p.2.2, p.2.1), rfl⟩) hs
    refine hswap hg₁ hφ.contMDiff_im (surjective_mfderiv_congr_on_zeros hh hd (hmd hg₁ x)
      (hmd hφ.contMDiff_im x) hx0 (by simp [show F.disc x = 1 from hxA.1.2]) ?_
      (hswap hφ.contMDiff_im hd (htre x hxA.1 hx0 hx1)) ?_)
    · filter_upwards [((hW.inter hre).inter hΩ).mem_nhds ⟨⟨hLW hxL, hApos x hxA⟩, hxΩ⟩]
        with y hy hy0 hyd
      have hyA : y ∈ A := (hAU.ge ⟨⟨hy0, hy.1⟩, hyd⟩).1
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hTAΩ.ge ⟨hyA, hy.2⟩
      show (F.disc (T.invFun 1 (T.toFun 1 z))).im = 0
      rw [T.left_inv, show F.disc z = 1 from hz.1.2, Complex.one_im]
    · have hs := surjective_mfderiv_comp_diffeo (hh.prodMk_space hd) e₁
        (F.transverse_edge (e₁ x) hxd (by rw [hh₁, hx0]))
      rwa [show (fun y => (P.height y, (F.disc y).im)) ∘ e₁ = fun y => (P.height y, g₁ y) from
        funext fun y => Prod.ext (hh₁ y) rfl] at hs
  -- the tangencies are inside, near the bigon
  set K₀ := offCores P F.core ∩ φ ⁻¹' {1}
  have hoffc : IsClosed (offCores P F.core) := by
    simp only [offCores, ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const P.continuous_height).inter
      (isClosed_iInter fun i => isClosed_le (F.continuous_core i) continuous_const)
  have hK₀ : IsCompact K₀ := P.isCompact_side.of_isClosed_subset
    (hoffc.inter (isClosed_singleton.preimage hφ.contMDiff.continuous)) fun x hx => hx.1.1
  set K := K₀ ∩ {x | 0 ≤ (F.disc (e₁ x)).re}
  have hK : IsCompact K := hK₀.inter_right (isClosed_le continuous_const
    (Complex.continuous_re.comp (F.contMDiff.continuous.comp e₁.continuous)))
  obtain ⟨e₂, L₂, hL₂c, hL₂W, hfix₂, he₂c, he₂0, hpush⟩ :=
    exists_transverse_push hφ.contMDiff_im hg₁ hK
      (hW.inter (isOpen_lt continuous_const P.continuous_height)) fun x hx hfx hgx hns => by
    have hxd : e₁ x ∈ discSet P F.core F.disc :=
      ⟨hoff₁ x hx.1.1, disc_eq_one (hoff₁ x hx.1.1) hgx hx.2⟩
    have hxL : x ∈ L := by
      by_contra hxL
      refine hns ?_
      rw [EventuallyEq.mfderiv_eq ((hnear₁ x hxL).mono fun y hy => by simp only [g₁, hy] :
        (fun y => ((φ y).im, g₁ y)) =ᶠ[𝓝 x] fun y => ((φ y).im, (F.disc y).im))]
      exact htr x (by rwa [hfix₁ x hxL] at hxd) hx.1.2
    refine ⟨⟨hLW hxL, hx.1.1.1.lt_of_ne' fun hx0 => hns ?_⟩, hφ.regular x hx.1.1.1 hx.1.2,
      mfderiv_comp_diffeo_ne_zero hd e₁ (F.regular _ hxd)⟩
    exact surjective_mfderiv_clm_comp (L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      ((hmd hh x).prodMk_space ((hmd hφ.contMDiff_im x).prodMk_space (hmd hg₁ x)))
      Prod.snd_surjective (hedge₁ x hx0 hx.1.2 hxd)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K₀, F.disc (e₁ (e₂ t x)) = 1 →
      0 ≤ (F.disc (e₁ x)).re := by
    refine hK₀.eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun p : ℝ × N => F.disc (e₁ (e₂ p.1 p.2)) :=
      F.contMDiff.continuous.comp (e₁.continuous.comp he₂c)
    by_cases hx1 : F.disc (e₁ x) = 1
    · have hc₁ : Continuous fun p : ℝ × N => (F.disc (e₁ p.2)).re :=
        Complex.continuous_re.comp
          (F.contMDiff.continuous.comp (e₁.continuous.comp continuous_snd))
      filter_upwards [(hc₁.tendsto ((0 : ℝ), x)).eventually_const_lt
        (show (0 : ℝ) < (F.disc (e₁ x)).re by simp [hx1])] with p hp _
      exact hp.le
    · filter_upwards [hc.continuousAt.eventually_ne (x := ((0 : ℝ), x))
        (show F.disc (e₁ (e₂ 0 x)) ≠ 1 by rwa [he₂0])] with p hp hp'
      exact absurd hp' hp
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨t, ht, hgood⟩ := hpush ε hε
  have hKt := hεs (y := t) (by rwa [Real.dist_eq, sub_zero])
  set e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := (e₂ t).trans e₁
  have he : ∀ x, e x = e₁ (e₂ t x) := fun _ => rfl
  have hfix : ∀ x ∉ L ∪ L₂, e x = x := fun x hx => by
    rw [he, hfix₂ t x fun h => hx (.inr h), hfix₁ x fun h => hx (.inl h)]
  have hout : ∀ x ∈ L ∪ L₂, (∀ i, F.core i x < 0) ∧ x ∉ P.sutures := fun x hx =>
    hx.elim (fun h => hLW h) fun h => (hL₂W h).1
  have he2edge : ∀ x, P.height x = 0 → e₂ t x = x := fun x hx =>
    hfix₂ t x fun h => (hL₂W h).2.ne' hx
  have hmem : ∀ x ∈ L ∪ L₂, e x ∈ L ∪ L₂ := fun x hx => by
    by_contra hn
    exact hn ((e.injective (hfix _ hn)).symm ▸ hx)
  have hpos₂ : ∀ x ∈ L₂, 0 < P.height (e₂ t x) := fun x hx => by
    refine (hL₂W (?_ : e₂ t x ∈ L₂)).2
    by_contra hn
    exact hn (((e₂ t).injective (hfix₂ t _ hn)).symm ▸ hx)
  have hhe : ∀ x, (0 ≤ P.height (e x) ↔ 0 ≤ P.height x) ∧
      (P.height (e x) = 0 ↔ P.height x = 0) := fun x => by
    rw [he, hh₁]
    by_cases hx : x ∈ L₂
    · exact ⟨iff_of_true (hpos₂ x hx).le (hL₂W hx).2.le,
        iff_of_false (hpos₂ x hx).ne' (hL₂W hx).2.ne'⟩
    · rw [hfix₂ t x hx]; exact ⟨Iff.rfl, Iff.rfl⟩
  have hsign : ∀ x, P.height x = 0 →
      (0 ≤ P.sign (e x) ↔ 0 ≤ P.sign x) ∧ (P.sign (e x) ≤ 0 ↔ P.sign x ≤ 0) := fun x hx => by
    rw [he, he2edge x hx]
    by_cases hxL : x ∈ L
    swap
    · rw [hfix₁ x hxL]; exact ⟨Iff.rfl, Iff.rfl⟩
    have hne : ∀ s, P.sign (T.invFun s x) ≠ 0 := fun s h =>
      (hLW (hinvL s x hxL)).2 ⟨(hinvh s x).trans hx, h⟩
    have h := nonneg_iff_of_zero_iff (f := fun s => P.sign (T.invFun s x))
      (P.continuous_sign.comp (T.contMDiff_invFun.continuous.comp
        (continuous_id.prodMk continuous_const))) (fun s => iff_of_false (hne s) (hne 0)) 1
    have h0 : T.invFun 0 x = x := T.symm.zero x
    simp only [h0] at h
    exact h
  have hsame : P.HasSameSets (P.comap e) := by
    refine ⟨Set.ext fun x => (hhe x).1, Set.ext fun x => ?_, Set.ext fun x => ?_,
      Set.ext fun x => ?_⟩
    · show P.height (e x) = 0 ∧ 0 ≤ P.sign (e x) ↔ P.height x = 0 ∧ 0 ≤ P.sign x
      rw [(hhe x).2]; exact and_congr_right fun hx => (hsign x hx).1
    · show P.height (e x) = 0 ∧ P.sign (e x) ≤ 0 ↔ P.height x = 0 ∧ P.sign x ≤ 0
      rw [(hhe x).2]; exact and_congr_right fun hx => (hsign x hx).2
    · show e x ∈ P.filled ↔ x ∈ P.filled
      by_cases hx : x ∈ L ∪ L₂
      · exact iff_of_false (fun h => (hout _ (hmem x hx)).2 (P.filled_subset h))
          fun h => (hout x hx).2 (P.filled_subset h)
      · rw [hfix x hx]
  obtain ⟨F', σ, hmeas, hFd, hσ, hset⟩ := F.exists_moved_keeping_cores hsame
    (hLc.union hL₂c).isClosed hfix fun x hx => (hout x hx).1
  have hfd : ∀ y, (F'.disc y).im = g₁ (e₂ t y) := fun y => by rw [hFd]; rfl
  have hoffe : ∀ x, e x ∈ discSet P F.core F.disc → x ∈ offCores P F.core := fun x hx =>
    ⟨(hhe x).1.1 hx.1.1, fun i => by
      by_cases hxL : x ∈ L ∪ L₂
      · exact ((hout x hxL).1 i).le
      · exact hfix x hxL ▸ hx.1.2 i⟩
  refine ⟨F', σ, hmeas, hσ, fun i x hx => ?_, fun x hx h1 => ?_, fun x hx h0 h1 => ?_,
    fun x hx hs h1 => ?_, ?_⟩
  · filter_upwards [(hLc.union hL₂c).isClosed.isOpen_compl.mem_nhds fun h =>
      ((hout x h).1 i).ne hx] with y hy
    rw [hFd, comp_apply, hfix y hy]
  · rw [hset] at hx
    rw [show (fun y => ((φ y).im, (F'.disc y).im)) = fun y => (f y, g₁ (e₂ t y)) from
      funext fun y => Prod.ext rfl (hfd y)]
    exact hgood x ⟨⟨hoffe x hx, h1⟩, hKt x ⟨hoffe x hx, h1⟩ hx.2⟩ (by simp [h1])
      (show (F.disc (e x)).im = 0 by simp [show F.disc (e x) = 1 from hx.2])
  · rw [hset, mem_preimage, he, he2edge x h0] at hx
    rw [EventuallyEq.mfderiv_eq
      (eventually_of_mem (hL₂c.isClosed.isOpen_compl.mem_nhds fun h => (hL₂W h).2.ne' h0)
        fun y hy => by simp only [hfd, hfix₂ t y hy, f] :
      (fun y => (P.height y, (φ y).im, (F'.disc y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, f y, g₁ y))]
    exact hedge₁ x h0 h1 hx
  · rw [hset, mem_preimage, hfix x fun h => (hout x h).2 hs] at hx
    exact hoff x hx hs h1
  · have hsub : discSet P F'.core F'.disc ∩ P.edge ∩ φ ⁻¹' {1} ⊆
        (discSet P F.core F.disc ∩ P.edge ∩ φ ⁻¹' {1}) \ {g 1, g (-1)} := by
      rintro x ⟨⟨hx, h0 : P.height x = 0⟩, h1⟩
      rw [hset, mem_preimage, he, he2edge x h0] at hx
      obtain ⟨⟨hxA, -⟩, hne⟩ := hTA (show x ∈ T.toFun 1 '' A ∩ B from
        ⟨⟨e₁ x, ⟨hx, (hh₁ x).trans h0⟩, T.right_inv 1 x⟩, h0, h1⟩)
      exact ⟨⟨hxA, h1⟩, hne⟩
    refine ncard_lt_ncard ⟨hsub.trans sdiff_subset, fun h => ?_⟩ (finite_rim hφ htre)
    exact (hsub (h ⟨hgA (show (1 : ℂ) ∈ {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} by simp),
      hsheet (show (1 : ℂ) ∈ {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} by simp)⟩)).2 (mem_insert _ _)

end Canon.Sutured.Frame

end
