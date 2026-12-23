import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Exists
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window

/-!
# Generic windows of levels

Over a window the levels of both knots are straight in the tubes, so there they are meridian discs
and spirals of nonzero slope and are never tangent. The discs next to the ends avoid heights by a
margin, so a small move of the dual sphere fixing the tube keeps a smaller window and makes the
two heights generic over all of it.

## Main results

* `Canon.GordonLuecke.SurgeryPair.tube_notMem_tangencies`
* `Canon.GordonLuecke.LevelWindow.exists_isGenericOver`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open ThinPosition

/-- On a level interval the height of the core has nonzero derivative. -/
theorem IsLevelInterval.deriv_tubeHeight_ne_zero {f : Circle × ℂ → SphereThree} {lo hi : ℝ}
    (h : IsLevelInterval f lo hi) {s : ℝ} (hs : tubeHeight f (s, 0) ∈ Icc lo hi) :
    deriv (fun t => tubeHeight f (t, 0)) s ≠ 0 := by
  have he : (fun t => (f (Circle.exp s * Circle.exp t, 0)).1 3) =
      fun t => (fun u => tubeHeight f (u, 0)) (s + t) :=
    funext fun t => by simp [tubeHeight, Circle.exp_add]
  have hc := h.crossing (Circle.exp s) hs
  rw [he, deriv_comp_const_add (f := fun u => tubeHeight f (u, 0)), add_zero] at hc
  exact hc

variable {S : SurgeryPair}

/-- Over level intervals of the two knots the tube has no tangency. -/
theorem SurgeryPair.tube_notMem_tangencies {lo hi lo' hi' : ℝ}
    (h : IsLevelInterval S.tube lo hi) (h' : IsLevelInterval S.dualTube lo' hi') {z : Circle}
    {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1)
    (hx : S.heights (S.tube (z, w)) ∈ Ioo lo hi ×ˢ Ioo lo' hi') :
    S.tube (z, w) ∉ S.tangencies := by
  intro ht
  have hf₁ := S.seifert.1.isLocalDiffeomorph.contMDiff
  have hoff := S.isReciprocalGluing.isOpen_compl
  set k : ℝ := -(S.framing : ℝ)
  have hk : k ≠ 0 := neg_ne_zero.2 (Int.cast_ne_zero.2 S.framing_ne_zero)
  set u : ℝ → ℂ := fun θ => (‖w‖ : ℂ) * Complex.exp (θ * Complex.I)
  have hun : ∀ θ, ‖u θ‖ = ‖w‖ := fun θ => by
    simp [u, Complex.norm_exp_ofReal_mul_I]
  set φ : ℝ × ℝ → SphereThree := fun p => S.tube (Circle.exp p.1, u p.2)
  set p₀ : ℝ × ℝ := (Complex.arg z, w.arg)
  have hφp : φ p₀ = S.tube (z, w) := by
    simp [φ, p₀, u, Circle.exp_arg, Complex.norm_mul_exp_arg_mul_I]
  have hud : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, u p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp))
  have hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ φ :=
    hf₁.comp (contMDiff_unrollTube.comp hud.contMDiff)
  set a : ℝ → ℝ := fun t => tubeHeight S.tube (t, 0)
  set b : ℝ → ℝ := fun t => tubeHeight S.dualTube (t, 0)
  have hev : S.heights ∘ φ =ᶠ[𝓝 p₀] fun p => (a p.1, b (p.1 + k * p.2)) := by
    have hc : ContinuousAt (S.heights ∘ φ) p₀ :=
      (S.contMDiffOn_heights.continuousOn.continuousAt
        (hoff.mem_nhds (show φ p₀ ∈ _ by rw [hφp]; exact ht.1))).comp hφ.continuous.continuousAt
    filter_upwards [hc.preimage_mem_nhds ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show (S.heights ∘ φ) p₀ ∈ _ by rw [comp_apply, hφp]; exact hx))] with p hp
    have hu : u p.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [hun]; exact norm_ne_zero_iff.2 hw)
    have harg : Circle.exp (u p.2).arg = Circle.exp p.2 := by
      rw [show u p.2 = (‖w‖ : ℂ) * _ from rfl, Complex.arg_real_mul _ (norm_pos_iff.2 hw),
        ← Circle.coe_exp, Circle.exp_arg]
    have hm : S.map (φ p) = S.dualTube (Circle.exp (p.1 + k * p.2), u p.2) := by
      rw [S.map_tube _ _ hu, harg, ← Circle.exp_zsmul, ← Circle.exp_add]
      simp [k]
    have hle : ‖u p.2‖ ≤ 1 := (hun _).trans_le hw1
    have hp₂ := hp.2
    rw [comp_apply, SurgeryPair.heights, hm] at hp₂
    refine Prod.ext (h.straight _ _ hle (.inl (Ioo_subset_Icc_self hp.1))) ?_
    show (S.map (φ p)).1 3 = _
    rw [hm]
    exact h'.straight _ _ hle (.inl (Ioo_subset_Icc_self hp₂))
  have hval : (a p₀.1, b (p₀.1 + k * p₀.2)) ∈ Ioo lo hi ×ˢ Ioo lo' hi' := by
    have h0 : S.heights (φ p₀) = (a p₀.1, b (p₀.1 + k * p₀.2)) := hev.self_of_nhds
    rw [← h0, hφp]
    exact hx
  have ha := h.deriv_tubeHeight_ne_zero (Ioo_subset_Icc_self hval.1)
  have hb := h'.deriv_tubeHeight_ne_zero (Ioo_subset_Icc_self hval.2)
  have hda : HasDerivAt a (deriv a p₀.1) p₀.1 := (differentiableAt_of_deriv_ne_zero ha).hasDerivAt
  have hdb : HasDerivAt b (deriv b (p₀.1 + k * p₀.2)) (p₀.1 + k * p₀.2) :=
    (differentiableAt_of_deriv_ne_zero hb).hasDerivAt
  have hl : HasFDerivAt (fun p : ℝ × ℝ => p.1 + k * p.2)
      (ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ :=
    hasFDerivAt_fst.add (hasFDerivAt_snd.const_mul k)
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (S.heights ∘ φ) p₀
      ((deriv a p₀.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv b (p₀.1 + k * p₀.2) •
        (ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
    (((hda.comp_hasFDerivAt p₀ hasFDerivAt_fst).prodMk
      (hdb.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1 + k * p.2) p₀ hl)).congr_of_eventuallyEq
        hev).hasMFDerivAt
  have hcomp := ((S.contMDiffOn_heights.contMDiffAt (hoff.mem_nhds
    (show φ p₀ ∈ _ by rw [hφp]; exact ht.1))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.comp p₀
        (hφ.mdifferentiableAt (x := p₀) (by simp)).hasMFDerivAt
  refine ht.2 ?_
  rw [← hφp]
  rintro ⟨c, d⟩
  refine ⟨_, (DFunLike.congr_fun (hasMFDerivAt_unique hcomp hL)
    (c / deriv a p₀.1, (d / deriv b (p₀.1 + k * p₀.2) - c / deriv a p₀.1) / k)).trans ?_⟩
  refine Prod.ext (mul_div_cancel₀ (a := c) (b := deriv a p₀.1) ha) ?_
  show deriv b (p₀.1 + k * p₀.2) * (c / deriv a p₀.1 +
    k * ((d / deriv b (p₀.1 + k * p₀.2) - c / deriv a p₀.1) / k)) = d
  rw [mul_div_cancel₀ _ hk, add_sub_cancel, mul_div_cancel₀ _ hb]

/-- Two points of the sphere differ in height by at most their distance. -/
private theorem abs_height_sub_le (p q : SphereThree) : |p.1 3 - q.1 3| ≤ dist p q := by
  rw [Subtype.dist_eq, dist_eq_norm]
  exact (PiLp.norm_apply_le (p.1 - q.1) 3).trans_eq' rfl

/-- A part of a level interval is one. -/
theorem IsLevelInterval.mono {f : Circle × ℂ → SphereThree} {lo hi lo' hi' : ℝ}
    (h : IsLevelInterval f lo hi) (hlt : lo' < hi') (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    IsLevelInterval f lo' hi' :=
  have hsub := Icc_subset_Icc hlo hhi
  ⟨hlt, hsub.trans h.subset, h.continuous_core,
    fun z w hw e => h.straight z w hw (e.imp (fun u => hsub u) fun u => hsub u),
    fun z hz => h.crossing z (hsub hz), fun r hr => h.meets r (hsub hr)⟩

/-- Two levels inside an interval, next to its ends. -/
private theorem exists_inner {lo hi l m : ℝ} (h : lo < hi) (hl : lo < l) (hm : m < hi) :
    ∃ a b, lo < a ∧ a < b ∧ b < hi ∧ a < l ∧ m < b := by
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hl h)
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hm (ha'.trans_le (min_le_right _ _)))
  exact ⟨a, b, ha, (le_max_right _ _).trans_lt hb, hb', ha'.trans_le (min_le_left _ _),
    (le_max_left _ _).trans_lt hb⟩

namespace LevelWindow

/-- A small move of the dual sphere, fixing the tubes of radius one, makes the two heights generic
over a whole smaller window. -/
theorem exists_isGenericOver (W : LevelWindow S) :
    ∃ (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
      (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3)
        (ManifoldOrientation.sphere 3) D)
      (hK : D '' S.dual.1.sphereImage = S.dual.1.sphereImage)
      (W' : LevelWindow (S.moveDual D S.dual hD hK)),
      Icc W'.lo W'.hi ⊆ Ioo W.lo W.hi ∧ Icc W'.dualLo W'.dualHi ⊆ Ioo W.dualLo W.dualHi ∧
      (S.moveDual D S.dual hD hK).IsGenericOver
        (Icc W'.lo W'.hi ×ˢ Icc W'.dualLo W'.dualHi) := by
  obtain ⟨η₁, hη₁, h₁⟩ := W.lowDiscs_at_lo
  obtain ⟨η₂, hη₂, h₂⟩ := W.highDiscs_at_hi
  obtain ⟨η₃, hη₃, h₃⟩ := W.lowDiscs_at_dualLo
  obtain ⟨η₄, hη₄, h₄⟩ := W.highDiscs_at_dualHi
  obtain ⟨l, hl, hlη⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h₁
  obtain ⟨m, hm, hmη⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h₂
  obtain ⟨l', hl', hlη'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h₃
  obtain ⟨m', hm', hmη'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h₄
  obtain ⟨a₁, a₂, ha₁, ha, ha₂, ha₁l, hma₂⟩ := exists_inner W.knot_interval.lt hl hm
  obtain ⟨b₁, b₂, hb₁, hb, hb₂, hb₁l, hmb₂⟩ := exists_inner W.dual_interval.lt hl' hm'
  set A := Icc a₁ a₂ ×ˢ Icc b₁ b₂
  have hAW : A ⊆ W.pairs := prod_mono (Icc_subset_Ioo ha₁ ha₂) (Icc_subset_Ioo hb₁ hb₂)
  set η := min (min η₁ η₂) (min η₃ η₄) / 2
  have hη : 0 < η := half_pos (lt_min (lt_min hη₁ hη₂) (lt_min hη₃ hη₄))
  -- off the unit tube the first height is uniformly continuous on the dual sphere
  set T := (S.dualTube '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ
  have hTc : IsCompact T := (S.dual_seifert.1.isOpenEmbedding.isOpenMap _
    (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact
  have hT : ∀ q ∈ T, q ∉ coreCircle S.dualTube := fun q hq ⟨z, hz⟩ =>
    hq ⟨(z, 0), ⟨trivial, mem_ball_self one_pos⟩, hz⟩
  obtain ⟨ε, hε, hεT⟩ := uniformContinuousOn_iff.1 (hTc.uniformContinuousOn_of_continuous
    (f := fun q => (S.invMap q).1 3) fun q hq =>
      ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val).continuousAt.comp
        (S.contMDiffAt_invMap (hT q hq)).continuousAt |>.continuousWithinAt) η hη
  have hsq : ∀ {r : ℝ}, r ∈ Ioo (-1 : ℝ) 1 → r ^ 2 ≠ 1 := fun hr h => by nlinarith [hr.1, hr.2]
  obtain ⟨D, hD, hK, htube, hdist, hgen⟩ := SurgeryPair.exists_isGenericOver (S := S)
    (W := A) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => ⟨hsq (W.knot_interval.subset (Ioo_subset_Icc_self (hAW hp).1)),
      hsq (W.dual_interval.subset (Ioo_subset_Icc_self (hAW hp).2))⟩) one_pos
    (fun z w h0 hw hh => SurgeryPair.tube_notMem_tangencies W.knot_interval W.dual_interval h0 hw
      (hAW hh)) (lt_min hε hη)
  have hcore : ∀ z, D (S.dualTube (z, 0)) = S.dualTube (z, 0) := fun z => htube z 0 (by simp)
  have hknot : ∀ x, |(D (S.map x)).1 3 - (S.map x).1 3| ≤ η := fun x =>
    (abs_height_sub_le _ _).trans ((hdist _).le.trans (min_le_right _ _))
  have hinv : ∀ q ∉ coreCircle (S.moveDual D S.dual hD hK).dualTube,
      |((S.moveDual D S.dual hD hK).invMap q).1 3 - (S.invMap q).1 3| ≤ η := fun q hq => by
    obtain ⟨x, hx, he⟩ := (S.moveDual D S.dual hD hK).exists_map_eq hq
    rw [← he, SurgeryPair.invMap_map _ hx]
    show |x.1 3 - (S.invMap (D (S.map x))).1 3| ≤ η
    by_cases hin : S.map x ∈ T
    · have hin' : D (S.map x) ∈ T := fun ⟨⟨z, w⟩, hzw, e⟩ => hin ⟨(z, w), hzw,
        D.injective ((htube z w (mem_ball_zero_iff.1 hzw.2).le).trans e)⟩
      have h := (hεT _ hin' _ hin ((hdist _).trans_le (min_le_left _ _))).le
      rw [S.invMap_map hx, Real.dist_eq, abs_sub_comm] at h
      exact h
    · obtain ⟨⟨z, w⟩, hzw, e⟩ := not_not.1 hin
      rw [← e, htube z w (mem_ball_zero_iff.1 hzw.2).le, e, S.invMap_map hx, sub_self, abs_zero]
      exact hη.le
  have hmargin : ∀ {u v w η' : ℝ}, η + η ≤ η' → |v - u| ≤ η → η' ≤ |u - w| → η ≤ |v - w| :=
    fun {u v w _} h h' h'' => by linarith [abs_sub_le u v w, abs_sub_comm u v]
  have hmin := fun {η' : ℝ} (h : min (min η₁ η₂) (min η₃ η₄) ≤ η') =>
    (show η + η ≤ η' by simpa [η] using h)
  refine ⟨D, hD, hK,
    { lo := a₁
      hi := a₂
      dualLo := b₁
      dualHi := b₂
      knot_interval := W.knot_interval.mono ha ha₁.le ha₂.le
      dual_interval :=
        { lt := hb
          subset := (Icc_subset_Icc hb₁.le hb₂.le).trans W.dual_interval.subset
          continuous_core := D.continuous.comp W.dual_interval.continuous_core
          straight := fun z w hw => by
            show ((D (S.dualTube (z, w))).1 3 ∈ _ ∨ (D (S.dualTube (z, 0))).1 3 ∈ _) →
              (D (S.dualTube (z, w))).1 3 = (D (S.dualTube (z, 0))).1 3
            rw [htube z w hw, hcore]
            exact (W.dual_interval.mono hb hb₁.le hb₂.le).straight z w hw
          crossing := fun z => by
            show (D (S.dualTube (z, 0))).1 3 ∈ _ →
              deriv (fun t => (D (S.dualTube (z * Circle.exp t, 0))).1 3) 0 ≠ 0
            simp only [hcore]
            exact (W.dual_interval.mono hb hb₁.le hb₂.le).crossing z
          meets := fun r hr => ((W.dual_interval.mono hb hb₁.le hb₂.le).meets r hr).imp
            fun z hz => by
              show (D (S.dualTube (z, 0))).1 3 = r
              rw [hcore]
              exact hz }
      lowDiscs_at_lo := ⟨η, hη, mem_of_superset (Ioo_mem_nhdsGT ha₁l) fun a h b =>
        (hlη ⟨ha₁.trans h.1, h.2⟩ b).imp fun _ ⟨hE, hoff⟩ => ⟨hE, fun x hxE hx =>
          hmargin (hmin ((min_le_left _ _).trans (min_le_left _ _))) (hknot x) (hoff x hxE hx)⟩⟩
      highDiscs_at_hi := ⟨η, hη, mem_of_superset (Ioo_mem_nhdsLT hma₂) fun a h b =>
        (hmη ⟨h.1, h.2.trans ha₂⟩ b).imp fun _ ⟨hE, hoff⟩ => ⟨hE, fun x hxE hx =>
          hmargin (hmin ((min_le_left _ _).trans (min_le_right _ _))) (hknot x) (hoff x hxE hx)⟩⟩
      lowDiscs_at_dualLo := ⟨η, hη, mem_of_superset (Ioo_mem_nhdsGT hb₁l) fun b h a =>
        (hlη' ⟨hb₁.trans h.1, h.2⟩ a).imp fun _ ⟨hE, hoff⟩ => ⟨hE, fun q hqE hq =>
          hmargin (hmin ((min_le_right _ _).trans (min_le_left _ _))) (hinv q hq)
            (hoff q hqE fun ⟨z, hz⟩ => hq ⟨z, (hcore z).trans hz⟩)⟩⟩
      highDiscs_at_dualHi := ⟨η, hη, mem_of_superset (Ioo_mem_nhdsLT hmb₂) fun b h a =>
        (hmη' ⟨h.1, h.2.trans hb₂⟩ a).imp fun _ ⟨hE, hoff⟩ => ⟨hE, fun q hqE hq =>
          hmargin (hmin ((min_le_right _ _).trans (min_le_right _ _))) (hinv q hq)
            (hoff q hqE fun ⟨z, hz⟩ => hq ⟨z, (hcore z).trans hz⟩)⟩⟩ },
    Icc_subset_Ioo ha₁ ha₂, Icc_subset_Ioo hb₁ hb₂, hgen⟩

end LevelWindow

end Canon.GordonLuecke

end
