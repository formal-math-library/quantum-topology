import Canon.Other.Proofs.Lemmas.Analysis.CriticalBand
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window.Straight
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Moved
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.TwoCritical

/-!
# A surgery pair of thin knots has a window of levels

Between a minimum of the height on a thin knot and a maximum directly above it choose an interval
so close to both that, also for slid maps, low discs next to its bottom and high discs next to its
top avoid each height of the other sphere by a margin. Both tubes are straightened over the two
intervals by slides within that margin, and narrowed. As the knots are no unknots, no level of either interval meets its knot
twice only.

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_levelWindow`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition

variable {S : SurgeryPair}

/-- An interval between a minimum and a maximum directly above it, next to whose ends discs of one
kind avoid the heights also under slid maps. -/
private theorem exists_interval (hK : IsThin S.knot)
    (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    (hdual : HasSimpleCriticalPoints (height S.dual)) :
    ∃ lo hi δ : ℝ, lo < hi ∧ 0 < δ ∧ Icc lo hi ⊆ Ioo (-1 : ℝ) 1 ∧
      (∀ θ, tubeHeight S.tube (θ, 0) ∈ Icc lo hi →
        deriv (fun t => tubeHeight S.tube (t, 0)) θ ≠ 0) ∧
      (∀ r ∈ Icc lo hi, ∃ z, (S.tube (z, 0)).1 3 = r) ∧
      (∀ r ∈ Icc lo hi, levelCount S.knot r ≠ 2) ∧
      (∀ᶠ a in 𝓝[>] lo, ∀ b : ℝ, ∃ D : LevelDisc S.knot a, D.IsLow ∧ ∀ M, S.IsSlidMap δ M →
        ∀ x ∈ D.disc, x ∉ coreCircle S.tube → δ ≤ |(M x).1 3 - b|) ∧
      ∀ᶠ a in 𝓝[<] hi, ∀ b : ℝ, ∃ D : LevelDisc S.knot a, D.IsHigh ∧ ∀ M, S.IsSlidMap δ M →
        ∀ x ∈ D.disc, x ∉ coreCircle S.tube → δ ≤ |(M x).1 3 - b| := by
  set h := height S.knot
  obtain ⟨tm, tM, hd₁, hdd₁, hd₂, hdd₂, hlt, hgap⟩ :=
    hK.generic.simple.exists_minimum_below_maximum (contDiff_height S.knot) one_pos
      (periodic_height S.knot)
  obtain ⟨δ₁, hδ₁, hlow⟩ := eventually_exists_lowDisc hK.generic hdual hd₁ hdd₁
  obtain ⟨δ₂, hδ₂, hhigh⟩ := eventually_exists_highDisc hK.generic hdual hd₂ hdd₂
  obtain ⟨e₁, he₁, hsub₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hlow
  obtain ⟨e₂, he₂, hsub₂⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hhigh
  simp only [mem_Ioi, mem_Iio] at he₁ he₂
  obtain ⟨lo, hlo, hlo'⟩ := exists_between (lt_min he₁ hlt)
  obtain ⟨hi, hhi, hhi'⟩ :=
    exists_between (max_lt (max_lt he₂ hlt) (hlo'.trans_le (min_le_right _ _)))
  simp only [max_lt_iff] at hhi
  have hI : ∀ r ∈ Icc lo hi, r ∈ Ioo (h tm) (h tM) := fun r hr =>
    ⟨hlo.trans_le hr.1, hr.2.trans_lt hhi'⟩
  have habs : ∀ t, h t ∈ Icc (-1 : ℝ) 1 := fun t => by
    rw [mem_Icc, ← abs_le, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere _)
  refine ⟨lo, hi, min δ₁ δ₂, hhi.2, lt_min hδ₁ hδ₂, fun r hr =>
    ⟨(habs tm).1.trans_lt (hI r hr).1, (hI r hr).2.trans_le (habs tM).2⟩, fun θ hθ h0 => ?_,
    fun r hr => ?_, fun r hr h2 => hunk ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hts⟩ : S.tube (Circle.exp θ, 0) ∈ toSphereThree '' range S.knot.curve := by
      rw [← Knot.image_eq_range]
      exact S.coreCircle_tube.subset (⟨_, rfl⟩ : _ ∈ coreCircle S.tube)
    obtain ⟨t, rfl⟩ := hp
    obtain ⟨c, -, h1, -⟩ := exists_deriv_eq_mul S.seifert.1.isOpenEmbedding
      S.seifert.1.isLocalDiffeomorph S.coreCircle_tube hts
    refine hgap t (by rw [h1, h0, zero_mul]) ?_
    have e : height S.knot t = tubeHeight S.tube (θ, 0) :=
      congrArg (fun x : SphereThree => x.1 3) hts
    rw [e]
    exact hI _ hθ
  · obtain ⟨t, ht⟩ : r ∈ range h :=
      intermediate_value_univ tm tM (contDiff_height S.knot).continuous
        (Ioo_subset_Icc_self (hI r hr))
    obtain ⟨z, hz⟩ : toSphereThree (S.knot.curve t) ∈ coreCircle S.tube := by
      rw [S.coreCircle_tube]
      exact ⟨_, by rw [Knot.image_eq_range]; exact mem_range_self t, rfl⟩
    exact ⟨z, (congrArg (fun x : SphereThree => x.1 3) hz).trans ht⟩
  · have hper : Periodic (fun t => (h t, deriv h t, deriv (deriv h) t)) 1 := fun t => by
      have hd : Periodic (deriv h) 1 := periodic_deriv_height S.knot
      exact Prod.ext (periodic_height S.knot t) (Prod.ext (hd t) (by
        show deriv (deriv h) (t + 1) = _
        rw [← deriv_comp_add_const (deriv h) 1 t, funext hd]))
    obtain ⟨s, hs, es⟩ := hper.exists_mem_Ico₀ one_pos tm
    obtain ⟨u, hu, eu⟩ := hper.exists_mem_Ico₀ one_pos tM
    simp only [Prod.mk.injEq] at es eu
    refine isUnknotInSphere_of_levelCount_eq_two hK.generic (c := r)
      ⟨hs, es.2.1.symm.trans hd₁⟩ ⟨hu, eu.2.1.symm.trans hd₂⟩ (es.2.2.symm ▸ hdd₁ :)
      (eu.2.2.symm ▸ hdd₂ :) (lt_of_eq_of_lt es.1.symm (hI r hr).1)
      ((hI r hr).2.trans_eq eu.1) (fun t ht hm => hgap t ht.2 ?_) h2
    exact ⟨lt_of_eq_of_lt es.1 hm.1, hm.2.trans_eq eu.1.symm⟩
  · filter_upwards [Ioo_mem_nhdsGT (hlo'.trans_le (min_le_left _ _))] with a ha b
    obtain ⟨E, hE, hoff⟩ := hsub₁ ⟨hlo.trans ha.1, ha.2⟩ b
    exact ⟨E, hE, fun M hM x hx hc => (min_le_left _ _).trans (hoff M (fun z w hw =>
      let ⟨c, hc, e⟩ := hM z w hw
      ⟨c, hc.trans (min_le_left _ _), e⟩) x hx hc)⟩
  · filter_upwards [Ioo_mem_nhdsLT hhi.1.1] with a ha b
    obtain ⟨E, hE, hoff⟩ := hsub₂ ⟨ha.1, ha.2.trans hhi'⟩ b
    exact ⟨E, hE, fun M hM x hx hc => (min_le_right _ _).trans (hoff M (fun z w hw =>
      let ⟨c, hc, e⟩ := hM z w hw
      ⟨c, hc.trans (min_le_right _ _), e⟩) x hx hc)⟩

/-- A straightened and narrowed tube has a level interval. -/
private theorem isLevelInterval_straight {f : Circle × ℂ → SphereThree} (hfc : Continuous f)
    {A : SphereThree → SphereThree} {lo hi ρ : ℝ} (hρ : 0 < ρ) (hlt : lo < hi)
    (hsub : Icc lo hi ⊆ Ioo (-1 : ℝ) 1)
    (hcore : ∀ θ, tubeHeight f (θ, 0) ∈ Icc lo hi → deriv (fun t => tubeHeight f (t, 0)) θ ≠ 0)
    (hmeet : ∀ r ∈ Icc lo hi, ∃ z, (f (z, 0)).1 3 = r) (hA0 : ∀ z, A (f (z, 0)) = f (z, 0))
    (hA : ∀ z v, ‖v‖ ≤ ρ → ((A (f (z, v))).1 3 ∈ Icc lo hi ∨ (f (z, 0)).1 3 ∈ Icc lo hi) →
      (A (f (z, v))).1 3 = (f (z, 0)).1 3) :
    IsLevelInterval ((A ∘ f) ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze ρ q.2))
      lo hi := by
  have h0 : ∀ z, A (f (z, BorromeanTubes.squeeze ρ 0)) = f (z, 0) := fun z => by
    rw [BorromeanTubes.squeeze_zero, hA0]
  refine ⟨hlt, hsub, ?_, fun z w _ hz => ?_, fun z hz => ?_, fun r hr => ?_⟩
  · simp only [comp_apply, h0]
    exact hfc.comp (by fun_prop)
  · simp only [comp_apply, h0] at hz ⊢
    exact hA z _ (BorromeanTubes.norm_squeeze_lt hρ w).le hz
  · simp only [comp_apply, h0] at hz ⊢
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    rw [show (fun t => (f (Circle.exp θ * Circle.exp t, 0)).1 3) =
      fun t => tubeHeight f (θ + t, 0) from funext fun t => by
        rw [← Circle.exp_add]; rfl, deriv_comp_const_add (fun t => tubeHeight f (t, 0)),
      add_zero]
    exact hcore θ hz
  · simp only [comp_apply, h0]
    exact hmeet r hr

/-- A surgery pair of thin knots other than the unknot has, after moving the tubes and the map
but not the knots, a window of levels, none of which meets its knot twice only. -/
theorem exists_levelWindow (hK : IsThin S.knot) (hK' : IsThin S.dual)
    (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage)
    (hunk' : ¬IsUnknotInSphere S.dual.1.sphereImage) :
    ∃ T : SurgeryPair, T.knot = S.knot ∧ T.dual = S.dual ∧ T.framing = S.framing ∧
      ∃ W : LevelWindow T, (∀ a ∈ Icc W.lo W.hi, levelCount T.knot a ≠ 2) ∧
        ∀ b ∈ Icc W.dualLo W.dualHi, levelCount T.dual b ≠ 2 := by
  obtain ⟨lo, hi, δ₁, hlt, hδ₁, hsub, hcore, hmeet, hcount, hend₁, hend₂⟩ :=
    exists_interval hK hunk hK'.generic.simple
  obtain ⟨lo', hi', δ₂, hlt', hδ₂, hsub', hcore', hmeet', hcount', hend₁', hend₂'⟩ :=
    exists_interval (S := S.symm) hK' hunk' hK.generic.simple
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hfo := S.seifert.1.isOpenEmbedding
  have hgo := S.dual_seifert.1.isOpenEmbedding
  obtain ⟨A, D, ρ, hρ, hD, hD0, hA, hAfix, hAo, hAs⟩ :=
    exists_straightSlide hfo S.seifert.1.isLocalDiffeomorph hlt.le hcore (half_pos hδ)
  obtain ⟨A', D', ρ', hρ', hD', hD0', hA', hAfix', hAo', hAs'⟩ :=
    exists_straightSlide hgo S.dual_seifert.1.isLocalDiffeomorph hlt'.le hcore' (half_pos hδ)
  have hA0 : ∀ z, A (S.tube (z, 0)) = S.tube (z, 0) := fun z => by simp [hA, hD0]
  have hA0' : ∀ z, A' (S.dualTube (z, 0)) = S.dualTube (z, 0) := fun z => by simp [hA', hD0']
  have himg : A '' S.knot.1.sphereImage = S.knot.1.sphereImage := by
    rw [← S.coreCircle_tube, coreCircle, ← range_comp]
    exact congrArg range (funext hA0)
  have himg' : A' '' S.dual.1.sphereImage = S.dual.1.sphereImage := by
    rw [← S.coreCircle_dualTube, coreCircle, ← range_comp]
    exact congrArg range (funext hA0')
  set T := ((S.moveKnot A S.knot hAo himg).moveDual A' S.dual hAo' himg').narrow (lt_min hρ hρ')
  have hmap : ∀ x, T.map x = A' (S.map (A.symm x)) := fun x => rfl
  have hTcore : coreCircle T.tube = coreCircle S.tube := by
    rw [T.coreCircle_tube, S.coreCircle_tube]
    rfl
  -- the new map and its inverse are slid maps
  have hslid : S.IsSlidMap δ T.map := fun z w hw => by
    obtain ⟨η, -, hη⟩ := exists_symm_slide hfo hA hAfix
    obtain ⟨h₁, h₂⟩ := hη (z, w)
    set y := η (z, w)
    set u := Circle.exp w.arg ^ (-S.framing)
    refine ⟨D' (y * u, w) - D (y, w), (abs_sub _ _).trans ?_, ?_⟩
    · linarith [hD' (y * u, w), hD (y, w)]
    · rw [hmap, h₁, S.map_tube y w hw, hA', show z = y * Circle.exp (D (y, w)) from h₂.symm,
        Circle.exp_sub]
      congr 2
      show y * u * Circle.exp (D' (y * u, w)) = _
      simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, mul_inv_cancel_left]
  have hslid' : S.symm.IsSlidMap δ T.symm.map := fun z w hw => by
    obtain ⟨η, -, hη⟩ := exists_symm_slide hgo hA' hAfix'
    obtain ⟨h₁, h₂⟩ := hη (z, w)
    set y := η (z, w)
    set u := Circle.exp w.arg ^ S.framing
    refine ⟨D (y * u, w) - D' (y, w), (abs_sub _ _).trans ?_, ?_⟩
    · linarith [hD (y * u, w), hD' (y, w)]
    have hx : S.tube (y * u * Circle.exp (D (y * u, w)), w) ∉ coreCircle T.tube := by
      rw [hTcore]
      rintro ⟨z', hz'⟩
      exact hw (congrArg Prod.snd (hfo.injective hz')).symm
    have hTx : T.map (S.tube (y * u * Circle.exp (D (y * u, w)), w)) = S.dualTube (z, w) := by
      rw [hmap, ← hA, A.symm_apply_apply, S.map_tube _ w hw, mul_assoc,
        show u * Circle.exp w.arg ^ (-S.framing) = 1 by simp [u], mul_one, hA', h₂]
    show T.invMap (S.dualTube (z, w)) = S.tube _
    rw [← hTx, T.invMap_map hx, show z = y * Circle.exp (D' (y, w)) from h₂.symm, Circle.exp_sub]
    congr 2
    show _ = _ * Circle.exp w.arg ^ (- -S.framing)
    rw [neg_neg]
    simp only [u, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc,
      mul_inv_cancel_left]
  have hmono : ∀ {R : SurgeryPair} {M} {e : ℝ}, δ ≤ e → R.IsSlidMap δ M → R.IsSlidMap e M :=
    fun he h z w hw => let ⟨a, ha, e⟩ := h z w hw; ⟨a, ha.trans he, e⟩
  have hs₁ := hmono (min_le_left _ _) hslid
  have hs₂ := hmono (min_le_right _ _) hslid'
  have hTcore' : coreCircle T.symm.tube = coreCircle S.symm.tube := by
    rw [T.symm.coreCircle_tube, S.symm.coreCircle_tube]
    rfl
  exact ⟨T, rfl, rfl, rfl,
    { lo := lo
      hi := hi
      dualLo := lo'
      dualHi := hi'
      knot_interval := isLevelInterval_straight hfo.continuous (lt_min hρ hρ') hlt hsub hcore
        hmeet hA0 fun z v hv => hAs z v (hv.trans (min_le_left _ _))
      dual_interval := isLevelInterval_straight hgo.continuous (lt_min hρ hρ') hlt' hsub' hcore'
        hmeet' hA0' fun z v hv => hAs' z v (hv.trans (min_le_right _ _))
      lowDiscs_at_lo := ⟨δ₁, hδ₁, hend₁.mono fun _ h b => (h b).imp fun _ ⟨hE, hoff⟩ =>
        ⟨hE, fun x hx hc => hoff _ hs₁ x hx (hTcore ▸ hc)⟩⟩
      highDiscs_at_hi := ⟨δ₁, hδ₁, hend₂.mono fun _ h b => (h b).imp fun _ ⟨hE, hoff⟩ =>
        ⟨hE, fun x hx hc => hoff _ hs₁ x hx (hTcore ▸ hc)⟩⟩
      lowDiscs_at_dualLo := ⟨δ₂, hδ₂, hend₁'.mono fun _ h b => (h b).imp fun _ ⟨hE, hoff⟩ =>
        ⟨hE, fun x hx hc => hoff _ hs₂ x hx (hTcore' ▸ hc)⟩⟩
      highDiscs_at_dualHi := ⟨δ₂, hδ₂, hend₂'.mono fun _ h b => (h b).imp fun _ ⟨hE, hoff⟩ =>
        ⟨hE, fun x hx hc => hoff _ hs₂ x hx (hTcore' ▸ hc)⟩⟩ },
    hcount, hcount'⟩

end Canon.GordonLuecke.SurgeryPair

end
