import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Extrema
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Position

/-!
# The window of the first piece

For a knot of generic height and an adapted tube a motion fixing the knot gives a window over a
run: the tube, squeezed and straightened over the middle levels, with tips near the real direction
in radius between one fifth and one. Near both ends, where the height is critical along the core
and along the circle about it, it falls outwards at the top and rises at the bottom. Every piece
whose sheet lies on the moved surface has Morse levels in the window, the critical values being
between its middle levels.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_startWindow`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

variable {K : Knot}

/-- A motion that keeps the coordinates in the normal discs keeps the angle. -/
private theorem SpanningMap.angle_comp_symm_of_slide (T : SpanningMap K)
    {A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hA : ∀ z w, ∃ y, A (T.tube (z, w)) = T.tube (y, w))
    (hA0 : ∀ z, A (T.tube (z, 0)) = T.tube (z, 0)) (hfix : ∀ x ∉ range T.tube, A x = x) :
    T.angle ∘ A.symm = T.angle := funext fun x => by
  obtain ⟨p, rfl⟩ := A.bijective.2 x
  show T.angle (A.symm (A p)) = T.angle (A p)
  rw [A.symm_apply_apply]
  by_cases hp : p ∈ range T.tube
  · obtain ⟨⟨z, w⟩, rfl⟩ := hp
    rcases eq_or_ne w 0 with rfl | hw
    · rw [hA0]
    obtain ⟨y, hy⟩ := hA z w
    rw [hy, T.angle_tube z w hw, T.angle_tube y w hw]
  · rw [hfix p hp]

variable {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {S : SpanningMap K}

/-- For a knot of generic height a motion fixing the knot gives the window of the first piece. -/
theorem IsSurfaceExterior.exists_startWindow (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (hK : HasGenericHeight K) :
    ∃ (Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (W : Window K) (C : Finset ℝ) (δ : ℝ), 0 < δ ∧
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Ψ ∧
      (∀ x ∈ K.1.sphereImage, Ψ x = x) ∧ (∀ p, W.tube p = Ψ (S.tube p)) ∧
      (∀ w : ℂ, 1 / 5 < ‖w‖ → ‖w‖ < 1 → ‖w - (‖w‖ : ℂ)‖ < δ * ‖w‖ → w ∈ W.tips) ∧
      (C : Set ℝ) ⊆ Ioo W.bottom W.top ∧
      (∀ s, ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → deriv (fun u => tubeHeight W.tube (u, w)) s = 0 →
        fderiv ℝ (tubeHeight W.tube) (s, w) (0, Complex.I * w) = 0 →
          (tubeHeight W.tube (s, w) ∈ Icc W.top W.high →
            fderiv ℝ (tubeHeight W.tube) (s, w) (0, w) < 0) ∧
          (tubeHeight W.tube (s, w) ∈ Icc W.low W.bottom →
            0 < fderiv ℝ (tubeHeight W.tube) (s, w) (0, w))) ∧
      ∀ (Q : Piece SphereThree) (ψ : SphereThree → ℂ),
        (∀ x ∈ Q.sheet ψ, x ∉ K.1.sphereImage ∧ ψ =ᶠ[𝓝 x] S.angle ∘ Ψ.symm) →
        (∀ c ∈ Icc W.low W.high, Q.IsMorseLevel ψ levelHeight c) ∧
          ∀ x ∈ Q.sheet ψ, levelHeight x ∈ Icc W.low W.high \ (C : Set ℝ) →
            Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((ψ y).im, levelHeight y)) x) := by
  classical
  obtain ⟨a, b, hrun⟩ := exists_isRun hK
  obtain ⟨U₀, hU₀, hne, hdisj⟩ := hX.exists_open_disjoint_spanningTube hS
  obtain ⟨D₁, hD₁, hfix₁, hturn⟩ := S.exists_isTurned hU₀ hne hdisj hrun
  obtain ⟨Θ, C, hΘ, hfixΘ, hΘtube, hC, hmorse⟩ := hturn.exists_morse hX hS hA hrun
  set T₁ := S.transport D₁ hD₁ ((image_congr hfix₁).trans (image_id' _))
  set T₂ := T₁.transport Θ hΘ ((image_congr hfixΘ).trans (image_id' _))
  have hnear : ∀ z, ∀ w : ℂ, 3 * ‖w‖ ^ 2 ≤ 1 → T₂.tube (z, w) = T₁.tube (z, w) := hΘtube
  have hcore₂ : ∀ s, tubeHeight T₂.tube (s, 0) = tubeHeight T₁.tube (s, 0) := fun s => by
    show (T₂.tube (Circle.exp s, 0)).1 3 = (T₁.tube (Circle.exp s, 0)).1 3
    rw [hnear _ 0 (by simp)]
  have hslope₂ : ∀ s, fderiv ℝ (tubeHeight T₂.tube) (s, 0) =
      fderiv ℝ (tubeHeight T₁.tube) (s, 0) := fun s => by
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (show ‖((s, (0 : ℂ)) : ℝ × ℂ).2‖ < 1 / 2 by simp)] with p hp
    show (T₂.tube (Circle.exp p.1, p.2)).1 3 = (T₁.tube (Circle.exp p.1, p.2)).1 3
    rw [hnear _ p.2 (by nlinarith [norm_nonneg p.2])]
  -- the middle levels
  obtain ⟨bot, hbot, hbot'⟩ := exists_between
    (show a < (insert ((a + b) / 2) C).min' (Finset.insert_nonempty _ _) by
      rw [Finset.lt_min'_iff]
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · linarith [hrun.lt]
      · exact (hC hc).1)
  obtain ⟨top, htop', htop⟩ := exists_between
    (show (insert ((a + b) / 2) C).max' (Finset.insert_nonempty _ _) < b by
      rw [Finset.max'_lt_iff]
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · linarith [hrun.lt]
      · exact (hC hc).2)
  rw [Finset.lt_min'_iff] at hbot'
  rw [Finset.max'_lt_iff] at htop'
  have hbt : bot < top :=
    (hbot' _ (Finset.mem_insert_self _ _)).trans (htop' _ (Finset.mem_insert_self _ _))
  obtain ⟨A, Dsl, ρ, hρ, -, hDsl0, hAeq, hAfix, hAo, hstraight⟩ :=
    GordonLuecke.exists_straightSlide T₂.isOpenEmbedding T₂.isLocalDiffeomorph hbt.le
      (fun s hs h0 => hrun.notMem_core T₂ h0 ⟨hbot.trans_le hs.1, hs.2.trans_lt htop⟩) one_pos
  have hA0 : ∀ z, A (T₂.tube (z, 0)) = T₂.tube (z, 0) := fun z => by
    rw [hAeq, hDsl0, Circle.exp_zero, mul_one]
  have hAK : ∀ x ∈ K.1.sphereImage, A x = x := fun x hx => by
    obtain ⟨z, rfl⟩ := T₂.coreCircle_tube.symm ▸ hx
    exact hA0 z
  set T₃ := T₂.transport A hAo ((image_congr hAK).trans (image_id' _))
  have hang₃ : T₃.angle = T₂.angle :=
    T₂.angle_comp_symm_of_slide (fun z w => ⟨_, hAeq z w⟩) hA0 hAfix
  have hcore₃ : ∀ s, tubeHeight T₃.tube (s, 0) = tubeHeight T₁.tube (s, 0) := fun s => by
    show (A (T₂.tube (Circle.exp s, 0))).1 3 = _
    rw [hA0]
    exact hcore₂ s
  have hd₁ : (fun u => tubeHeight T₃.tube (u, 0)) = fun u => tubeHeight T₁.tube (u, 0) :=
    funext hcore₃
  have hd₂ : (fun u => tubeHeight T₂.tube (u, 0)) = fun u => tubeHeight T₁.tube (u, 0) :=
    funext hcore₂
  have hslope₃ : ∀ s, deriv (fun u => tubeHeight T₃.tube (u, 0)) s = 0 →
      fderiv ℝ (tubeHeight T₃.tube) (s, 0) (0, 1) =
        fderiv ℝ (tubeHeight T₁.tube) (s, 0) (0, 1) := fun s hs => by
    rw [← hslope₂]
    exact fderiv_tubeHeight_eq_of_slide T₂.isLocalDiffeomorph.contMDiff
      (by rwa [hd₂, ← hd₁]) T₂.isOpenEmbedding T₂.isLocalDiffeomorph
      (fun z w => ⟨_, hAeq z w⟩) hA0 1
  -- near both ends the rays move as at the critical points
  have hend : ∀ s, deriv (fun u => tubeHeight T₃.tube (u, 0)) s = 0 →
      (tubeHeight T₃.tube (s, 0) ∈ Icc top b → tubeHeight T₃.tube (s, 0) = b ∧
        fderiv ℝ (tubeHeight T₃.tube) (s, 0) (0, 1) < 0) ∧
      (tubeHeight T₃.tube (s, 0) ∈ Icc a bot → tubeHeight T₃.tube (s, 0) = a ∧
        0 < fderiv ℝ (tubeHeight T₃.tube) (s, 0) (0, 1)) := fun s hs => by
    have hn := hrun.notMem_core T₃ hs
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e : tubeHeight T₃.tube (s, 0) = b := by
        refine h.2.eq_or_lt.resolve_right fun h' => hn ⟨?_, h'⟩
        linarith [h.1]
      exact ⟨e, (hslope₃ s hs).symm ▸
        hturn.down s (by rwa [← hd₁]) ((hcore₃ s).symm.trans e)⟩
    · have e : tubeHeight T₃.tube (s, 0) = a := by
        refine (h.1.eq_or_lt.resolve_right fun h' => hn ⟨h', ?_⟩).symm
        linarith [h.2]
      exact ⟨e, (hslope₃ s hs).symm ▸ hturn.up s (by rwa [← hd₁]) ((hcore₃ s).symm.trans e)⟩
  have hf₃ := T₃.isLocalDiffeomorph.contMDiff
  obtain ⟨δ₁, hδ₁, hrayT⟩ := exists_eventually_ray_pos hf₃ (σ := -1) (a := top) (b := b)
    fun s h hs => by linarith [((hend s hs).1 h).2]
  obtain ⟨δ₂, hδ₂, hrayB⟩ := exists_eventually_ray_pos hf₃ (σ := 1) (a := a) (b := bot)
    fun s h hs => by linarith [((hend s hs).2 h).2]
  have hradT := eventually_radial_sub_pos hf₃ (a := top) (b := b) (c := b) fun s h hs =>
    ⟨((hend s hs).1 h).1, ((hrun.second_core T₃ hs).2 ((hend s hs).1 h).1).ne,
      1, ((hend s hs).1 h).2.ne⟩
  have hradB := eventually_radial_sub_pos hf₃ (a := a) (b := bot) (c := a) fun s h hs =>
    ⟨((hend s hs).2 h).1, ((hrun.second_core T₃ hs).1 ((hend s hs).2 h).1).ne',
      1, ((hend s hs).2 h).2.ne'⟩
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.1 ((hrayT.and hrayB).and (hradT.and hradB))
  set r := min (min R ρ) (1 / 2)
  have hr : 0 < r := lt_min (lt_min hR hρ) (by norm_num)
  -- squeeze
  obtain ⟨B, hBo, hBK, hBang, hBtube, -⟩ := T₃.exists_squeezed
    ((A.toHomeomorph.isOpenMap _ (Θ.toHomeomorph.isOpenMap _
      (D₁.toHomeomorph.isOpenMap U₀ hU₀))))
    (((hne.image _).image _).image _) (by
      rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩ ⟨p, hp⟩
      exact hdisj y hy ⟨p, D₁.injective (Θ.injective (A.injective hp))⟩) hr
    ((min_le_right _ _).trans (by norm_num))
  set T₄ := T₃.transport B hBo ((image_congr hBK).trans (image_id' _))
  have h₄ : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → T₄.tube (z, w) = T₃.tube (z, r • w) := hBtube
  have hh₄ : ∀ s, ∀ w : ℂ, ‖w‖ ≤ 1 →
      tubeHeight T₄.tube (s, w) = tubeHeight T₃.tube (s, r • w) := fun s w hw =>
    congrArg (fun x : SphereThree => x.1 3) (h₄ _ w hw)
  have hline : ∀ s, ∀ w : ℂ, ‖w‖ < 1 →
      deriv (fun u => tubeHeight T₄.tube (u, w)) s =
        deriv (fun u => tubeHeight T₃.tube (u, r • w)) s := fun s w hw => by
    rw [show (fun u => tubeHeight T₄.tube (u, w)) = fun u => tubeHeight T₃.tube (u, r • w) from
      funext fun u => hh₄ u w hw.le]
  have hD₄ : ∀ s, ∀ w v : ℂ, ‖w‖ < 1 → fderiv ℝ (tubeHeight T₄.tube) (s, w) (0, v) =
      fderiv ℝ (tubeHeight T₃.tube) (s, r • w) (0, r • v) := fun s w v hw => by
    rw [fderiv_tubeHeight_scaled hf₃ h₄ hw]
  have hin : ∀ w : ℂ, ‖w‖ < 1 → dist (r • w) 0 < R := fun w hw => by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖w‖ < r * 1 := mul_lt_mul_of_pos_left hw hr
      _ = r := mul_one r
      _ ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  -- the discs at the ends
  obtain ⟨sM, hsM, hvM⟩ := hrun.exists_core_right T₄
  obtain ⟨sm, hsm, hvm⟩ := hrun.exists_core_left T₄
  have hcore₄ : (fun u => tubeHeight T₄.tube (u, 0)) = fun u => tubeHeight T₃.tube (u, 0) :=
    funext fun u => (hh₄ u 0 (by simp)).trans (by rw [smul_zero])
  have hslope₄ : ∀ s, fderiv ℝ (tubeHeight T₄.tube) (s, 0) (0, 1) =
      r * fderiv ℝ (tubeHeight T₃.tube) (s, 0) (0, 1) := fun s => by
    rw [hD₄ s 0 1 (by simp), smul_zero, ← smul_eq_mul, ← map_smul]
    simp
  have hv₄ : ∀ s, tubeHeight T₄.tube (s, 0) = tubeHeight T₃.tube (s, 0) := congrFun hcore₄
  have hV : ∀ s, T₄.tube '' (univ ×ˢ ball (0 : ℂ) (1 / 5)) ∈ 𝓝 (T₄.tube (Circle.exp s, 0)) :=
    fun s => (T₄.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).mem_nhds
      ⟨_, ⟨mem_univ _, mem_ball_self (by norm_num)⟩, rfl⟩
  have hpoles : ∀ z : Circle, (T₄.tube (z, 0)).1 3 ^ 2 ≠ 1 :=
    (finite_critical_tubeHeight_core T₄.isOpenEmbedding T₄.isLocalDiffeomorph
      T₄.coreCircle_tube hK).1
  have hdiscT := eventually_exists_levelDisc_near T₄.isOpenEmbedding T₄.isLocalDiffeomorph
    T₄.coreCircle_tube (σ := -1) (by norm_num) (hpoles _) hsM
    (by linarith [(hrun.second_core T₄ hsM).2 hvM]) (u₀ := 1)
    (by
      rw [Circle.coe_one, hslope₄, neg_one_mul, neg_pos]
      refine mul_neg_of_pos_of_neg hr ((hend sM (by rwa [← hcore₄])).1 ?_).2
      rw [← hv₄, hvM]
      exact ⟨htop.le, le_rfl⟩) (hV sM)
  have hdiscB := eventually_exists_levelDisc_near T₄.isOpenEmbedding T₄.isLocalDiffeomorph
    T₄.coreCircle_tube (σ := 1) (by norm_num) (hpoles _) hsm
    (by linarith [(hrun.second_core T₄ hsm).1 hvm]) (u₀ := 1)
    (by
      rw [Circle.coe_one, hslope₄, one_mul]
      refine mul_pos hr ((hend sm (by rwa [← hcore₄])).2 ?_).2
      rw [← hv₄, hvm]
      exact ⟨le_rfl, hbot.le⟩) (hV sm)
  obtain ⟨pT, hpT, qT, hqT, hT'⟩ := Filter.eventually_prod_iff.1 hdiscT
  obtain ⟨pB, hpB, qB, hqB, hB'⟩ := Filter.eventually_prod_iff.1 hdiscB
  obtain ⟨eT, heT, heT'⟩ := (hpT.and (Ioo_mem_nhdsGT (sub_pos.2 htop))).exists
  obtain ⟨eB, heB, heB'⟩ := (hpB.and (Ioo_mem_nhdsGT (sub_pos.2 hbot))).exists
  obtain ⟨δ₃, hδ₃, hq⟩ := Metric.eventually_nhds_iff.1 (hqT.and hqB)
  set δ := min (min δ₁ δ₂) δ₃
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hδ₃
  set tips : Set ℂ := {w | 1 / 5 < ‖w‖ ∧ ‖w‖ < 1 ∧ ‖w - (‖w‖ : ℂ)‖ < δ * ‖w‖}
  have htips : IsOpen tips := (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt
      (continuous_id.sub (Complex.continuous_ofReal.comp continuous_norm)).norm
      (continuous_const.mul continuous_norm)))
  -- the segment to a tip contains the disc in its direction
  have hseg : ∀ w ∈ tips, ∃ u : Circle, dist u 1 < δ ∧ ∀ D : Set SphereThree,
      D ⊆ T₄.tube '' (univ ×ˢ ball (0 : ℂ) (1 / 5)) ∩
        T₄.tube '' {p | ∃ s : ℝ, 0 ≤ s ∧ p.2 = (s : ℂ) * (u : ℂ)} →
      D ⊆ T₄.tube '' (univ ×ˢ segment ℝ 0 w) := by
    rintro w ⟨hw5, -, hwd⟩
    have hn : 0 < ‖w‖ := lt_trans (by norm_num) hw5
    refine ⟨⟨((‖w‖⁻¹ : ℝ) : ℂ) * w, mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn.ne'])⟩, ?_, fun D hD x hx => ?_⟩
    · show dist (((‖w‖⁻¹ : ℝ) : ℂ) * w) ((1 : Circle) : ℂ) < δ
      rw [Circle.coe_one, dist_eq_norm, show ((‖w‖⁻¹ : ℝ) : ℂ) * w - 1 =
        ((‖w‖⁻¹ : ℝ) : ℂ) * (w - (‖w‖ : ℂ)) by
          rw [mul_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hn]
      linarith [hwd, mul_comm δ ‖w‖]
    · obtain ⟨⟨p, ⟨-, hp⟩, rfl⟩, ⟨p', ⟨s, hs, hp'⟩, e⟩⟩ := hD hx
      obtain rfl := T₄.isOpenEmbedding.injective e
      refine ⟨p', ⟨mem_univ _, ?_⟩, rfl⟩
      have hs5 : s < 1 / 5 := by
        rw [mem_ball_zero_iff, hp', norm_mul, Complex.norm_real, Real.norm_of_nonneg hs,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hn.ne', mul_one] at hp
        exact hp
      rw [segment_eq_image]
      refine ⟨s / ‖w‖, ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one hn]; linarith
      · show (1 - s / ‖w‖) • (0 : ℂ) + (s / ‖w‖) • w = p'.2
        rw [smul_zero, zero_add, hp', Complex.real_smul]
        push_cast
        ring
  have hscale : ∀ w : ℂ, ‖r • w - (‖r • w‖ : ℂ)‖ = r * ‖w - (‖w‖ : ℂ)‖ := fun w => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, Complex.real_smul, Complex.ofReal_mul, ← mul_sub,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hray₄ : ∀ s, ∀ w ∈ tips, ∀ t ∈ Ioc (0 : ℝ) 1,
      deriv (fun u => tubeHeight T₄.tube (u, t • w)) s = 0 →
      (tubeHeight T₄.tube (s, t • w) ∈ Icc top b →
        fderiv ℝ (tubeHeight T₄.tube) (s, t • w) (0, w) < 0) ∧
      (tubeHeight T₄.tube (s, t • w) ∈ Icc a bot →
        0 < fderiv ℝ (tubeHeight T₄.tube) (s, t • w) (0, w)) := by
    intro s w hw t ht hd
    have htw : ‖t • w‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      nlinarith [hw.2.1, norm_nonneg w, ht.2]
    have hdir : ‖r • t • w - (‖r • t • w‖ : ℂ)‖ < δ * ‖r • t • w‖ := by
      rw [hscale, show ‖t • w - (‖t • w‖ : ℂ)‖ = t * ‖w - (‖w‖ : ℂ)‖ by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, Complex.real_smul, Complex.ofReal_mul,
          ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le],
        norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.1.le]
      nlinarith [hw.2.2, mul_pos hr ht.1]
    have hle : ∀ {d}, δ ≤ d → ‖r • t • w - (‖r • t • w‖ : ℂ)‖ < d * ‖r • t • w‖ := fun h =>
      hdir.trans_le (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    obtain ⟨⟨hT, hB⟩, -⟩ := hball (hin _ htw)
    rw [hline s _ htw] at hd
    have hv : fderiv ℝ (tubeHeight T₄.tube) (s, t • w) (0, w) =
        t⁻¹ * fderiv ℝ (tubeHeight T₃.tube) (s, r • t • w) (0, r • t • w) := by
      rw [hD₄ s _ w htw, ← smul_eq_mul, ← map_smul]
      congr 1
      refine Prod.ext (by simp) ?_
      show r • w = t⁻¹ • r • t • w
      rw [smul_comm r t w, inv_smul_smul₀ ht.1.ne']
    rw [hh₄ s _ htw.le]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hT s h hd (hle ((min_le_left _ _).trans (min_le_left _ _)))
      rw [hv]
      exact mul_neg_of_pos_of_neg (inv_pos.2 ht.1) (by linarith)
    · have := hB s h hd (hle ((min_le_left _ _).trans (min_le_right _ _)))
      rw [hv]
      exact mul_pos (inv_pos.2 ht.1) (by linarith)
  have hhigh : b - eT ∈ Ioo top b := ⟨by linarith [heT'.2], by linarith [heT'.1]⟩
  have hlow : a + eB ∈ Ioo a bot := ⟨by linarith [heB'.1], by linarith [heB'.2]⟩
  have hsub : Icc (a + eB) (b - eT) ⊆ Ioo a b := Icc_subset_Ioo hlow.1 hhigh.2
  -- the middle levels are straight
  have hstraight₄ : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 →
      (T₄.tube (z, w)).1 3 ∈ Icc bot top ∨ (T₄.tube (z, 0)).1 3 ∈ Icc bot top →
        (T₄.tube (z, w)).1 3 = (T₄.tube (z, 0)).1 3 := fun z w hw => by
    rw [h₄ z w hw, h₄ z 0 (by simp), smul_zero]
    show (A (T₂.tube (z, r • w))).1 3 ∈ _ ∨ (A (T₂.tube (z, 0))).1 3 ∈ _ →
      (A (T₂.tube (z, r • w))).1 3 = (A (T₂.tube (z, 0))).1 3
    rw [hA0]
    refine hstraight z _ ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le hw).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcrossing : ∀ z : Circle, (T₄.tube (z, 0)).1 3 ∈ Icc bot top →
      deriv (fun t => (T₄.tube (z * Circle.exp t, 0)).1 3) 0 ≠ 0 := fun z hz h0 => by
    obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    refine hrun.notMem_core T₄ (s := s) ?_ ⟨hbot.trans_le hz.1, hz.2.trans_lt htop⟩
    rw [show (fun t => (T₄.tube (Circle.exp s * Circle.exp t, 0)).1 3) =
      fun t => tubeHeight T₄.tube (s + t, 0) by
        funext t
        rw [← Circle.exp_add]
        rfl, deriv_comp_const_add (f := fun u => tubeHeight T₄.tube (u, 0))] at h0
    simpa using h0
  let W : Window K :=
    { tube := T₄.tube
      low := a + eB
      bottom := bot
      top := top
      high := b - eT
      tips := tips
      seifert := T₄.seifert
      neg_one_lt_low := hrun.neg_one_lt.trans hlow.1
      low_lt_bottom := hlow.2
      top_lt_high := hhigh.1
      high_lt_one := hhigh.2.trans hrun.lt_one
      straight :=
        { lt := hbt
          subset := fun c hc =>
            hrun.Icc_subset ⟨hbot.le.trans hc.1, hc.2.trans htop.le⟩
          continuous_core :=
            T₄.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
          straight := hstraight₄
          crossing := hcrossing
          meets := fun c hc => by
            have hcont : Continuous fun u => tubeHeight T₄.tube (u, 0) :=
              (contDiff_tubeHeight T₄.isLocalDiffeomorph.contMDiff).continuous.comp
                (by fun_prop)
            obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := sm) (b := sM) hcont.continuousOn
              (Icc_subset_uIcc ⟨hvm.le.trans (hbot.le.trans hc.1),
                (hc.2.trans htop.le).trans hvM.ge⟩)
            exact ⟨_, hu⟩ }
      noCritical := fun t ht h => hrun.notMem t h (hsub ht)
      isOpen_tips := htips
      norm_tips := fun w hw => ⟨fun h => by
        have := hw.1
        rw [h, norm_zero] at this
        linarith, hw.2.1⟩
      falling := fun s w hw t ht hz hd =>
        (hray₄ s w hw t ht hd).1 ⟨hz.1, hz.2.trans hhigh.2.le⟩
      rising := fun s w hw t ht hz hd =>
        (hray₄ s w hw t ht hd).2 ⟨hlow.1.le.trans hz.1, hz.2⟩
      high_disc := fun w hw => by
        obtain ⟨u, hu, hsegw⟩ := hseg w hw
        have h := hT' heT (hq (hu.trans_le (min_le_right _ _))).1
        rw [show b - eT = tubeHeight T₄.tube (sM, 0) + -1 * eT by rw [hvM]; ring]
        obtain ⟨D, hD, hDs⟩ := h
        exact ⟨D, fun z hz hz' => by linarith [hD z hz hz'], hsegw _ hDs⟩
      low_disc := fun w hw => by
        obtain ⟨u, hu, hsegw⟩ := hseg w hw
        have h := hB' heB (hq (hu.trans_le (min_le_right _ _))).2
        rw [show a + eB = tubeHeight T₄.tube (sm, 0) + 1 * eB by rw [hvm]; ring]
        obtain ⟨D, hD, hDs⟩ := h
        exact ⟨D, fun z hz hz' => by linarith [hD z hz hz'], hsegw _ hDs⟩ }
  set Ψ := ((D₁.trans Θ).trans A).trans B
  have hΨ : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      Ψ :=
    hBo.comp (hAo.comp (hΘ.comp hD₁ (Θ.contMDiff.mdifferentiable (by simp))
      (D₁.contMDiff.mdifferentiable (by simp))) (A.contMDiff.mdifferentiable (by simp))
      ((D₁.trans Θ).contMDiff.mdifferentiable (by simp))) (B.contMDiff.mdifferentiable (by simp))
      (((D₁.trans Θ).trans A).contMDiff.mdifferentiable (by simp))
  have hΨK : ∀ x ∈ K.1.sphereImage, Ψ x = x := fun x hx => by
    show B (A (Θ (D₁ x))) = x
    rw [hfix₁ x hx, hfixΘ x hx, hAK x hx, hBK x hx]
  have hΨang : S.angle ∘ Ψ.symm = S.angle ∘ D₁.symm ∘ Θ.symm := funext fun x => by
    have h3 : T₂.angle (A.symm (B.symm x)) = T₂.angle x := by
      have h1 : T₃.angle (B.symm x) = T₃.angle x := congrFun hBang x
      rw [hang₃] at h1
      exact (congrFun hang₃ (B.symm x)).trans h1
    exact h3
  refine ⟨Ψ, W, C, δ, hδ, hΨ, hΨK, fun p => rfl, fun w h1 h2 h3 => ⟨h1, h2, h3⟩,
    fun c hc => ⟨hbot' c (Finset.mem_insert_of_mem hc), htop' c (Finset.mem_insert_of_mem hc)⟩,
    fun s w hw hw0 hd hI => ?_, fun Q ψ hQ => ?_⟩
  · change deriv (fun u => tubeHeight T₄.tube (u, w)) s = 0 at hd
    change fderiv ℝ (tubeHeight T₄.tube) (s, w) (0, Complex.I * w) = 0 at hI
    obtain ⟨-, hT, hB⟩ := hball (hin w hw)
    rw [hline s w hw] at hd
    rw [hD₄ s w _ hw, ← mul_smul_comm] at hI
    have hne' : r • w ≠ 0 := smul_ne_zero hr.ne' hw0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · change tubeHeight T₄.tube (s, w) ∈ Icc top (b - eT) at h
      rw [hh₄ s w hw.le] at h
      show fderiv ℝ (tubeHeight T₄.tube) (s, w) (0, w) < 0
      rw [hD₄ s w w hw]
      have := hT s ⟨h.1, h.2.trans hhigh.2.le⟩ hd hne' hI
      rcases mul_pos_iff.1 this with ⟨h1, -⟩ | ⟨-, h2⟩
      · linarith [h.2, hhigh.2]
      · exact h2
    · change tubeHeight T₄.tube (s, w) ∈ Icc (a + eB) bot at h
      rw [hh₄ s w hw.le] at h
      show 0 < fderiv ℝ (tubeHeight T₄.tube) (s, w) (0, w)
      rw [hD₄ s w w hw]
      have := hB s ⟨hlow.1.le.trans h.1, h.2⟩ hd hne' hI
      rcases mul_pos_iff.1 this with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · linarith [h.1, hlow.1]
  · obtain ⟨h1, h2⟩ := hmorse Q ψ (fun x hx => by rw [← hΨang]; exact hQ x hx)
    have hI : Icc (a + eB) (b - eT) ⊆ Icc a b := hsub.trans Ioo_subset_Icc_self
    exact ⟨fun c hc => h1 c (hI hc), fun x hx hzx => h2 x hx ⟨hI hzx.1, hzx.2⟩⟩

end Canon.Sutured

end
