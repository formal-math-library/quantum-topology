/-
Radial changes of the collars of a family of discs are moves of the surface.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.PointMoves
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Circles
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.InsertionParts

/-!
# Radial moves along collars

A change of the distance to the origin in the collars of disjoint discs in an oriented surface,
which is the identity near the inner ends of the collars, is a move of the whole surface.

## Main results

* `Links5.StringNet.exists_isMoveFamily_radialMap`: the moves.
* `Links5.StringNet.exists_isMoveFamily_collarShrink`: pushing inwards along the collars.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace Links5.StringNet

open Canon.StringNet

variable {T : Type*} [TopologicalSpace T] {o : Canon.SurfaceOrientation T}

/-- A positive injective map of an open set of the plane is a chart. -/
theorem exists_chart_of_isPositiveAt {V : Set ℂ} (hV : IsOpen V) {f : ℂ → T}
    (hf : ContinuousOn f V) (hi : InjOn f V) (hp : ∀ z ∈ V, o.IsPositiveAt f z) :
    ∃ P : OpenPartialHomeomorph ℂ T, P.source = V ∧ ⇑P = f := by
  have hX : Canon.HasPlaneCharts V := fun x =>
    have : Nonempty V := ⟨x⟩
    ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ x⟩
  have hY : Canon.HasPlaneCharts (Canon.manifoldInterior 2 T) := fun x =>
    have : Nonempty (Canon.manifoldInterior 2 T) := ⟨x⟩
    let ⟨e, _, he⟩ := o.exists_chart x x.2
    ⟨(Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e,
      mem_univ x, he⟩
  have hm : MapsTo f V (Canon.manifoldInterior 2 T) := fun z hz => (hp z hz).1
  have ho : IsOpenMap (V.domRestrict f) := fun W hW => by
    have := Canon.isOpen_manifoldInterior.isOpenMap_subtype_val _
      (Canon.isOpen_image_of_planeCharts hX hY hW (hf.mapsToRestrict hm).continuousOn
        (hm.restrict_inj.2 hi).injOn)
    rwa [← image_comp] at this
  exact ⟨.ofContinuousOpenRestrict (hi.toPartialEquiv f V) hf ho hV, rfl, rfl⟩

/-- A change of the radius `r ∈ [1, 2]` that is the identity near `1`, in terms of `2 / r`. -/
theorem exists_isRadiusChange_inv {f : ℝ → ℝ} (hf : IsRadiusChange f) {b : ℝ} (hb : b ∈ Ioc 1 2)
    (hfb : ∀ r ≤ b, f r = r) : ∃ g, IsRadiusChange g ∧ (∀ r ∈ Icc (1 : ℝ) 2, g (2 / r) = 2 / f r) ∧
      (∀ s, 2 / b ≤ s → g s = s) ∧ (f 2 = 2 → ∀ s ≤ 1, g s = s) := by
  have h0 : ∀ {r}, 0 < r → 0 < f r := fun h => hf.map_zero.symm.trans_lt (hf.strictMono h)
  have hc : Continuous fun s : ℝ => 2 / f (2 / max s 1) * min s 1 := by
    refine (continuous_const.div (hf.continuous.comp (continuous_const.div
      (continuous_id.max continuous_const) fun s => ?_)) fun s => ?_).mul
        (continuous_id.min continuous_const)
    · exact (lt_max_of_lt_right one_pos).ne'
    · exact (h0 (div_pos two_pos (lt_max_of_lt_right one_pos))).ne'
  have h1 : ∀ s : ℝ, s ≤ 1 → 2 / f (2 / max s 1) * min s 1 = 2 / f 2 * s := fun s hs => by
    rw [max_eq_right hs, min_eq_left hs, div_one]
  have h2 : ∀ s : ℝ, 1 ≤ s → 2 / f (2 / max s 1) * min s 1 = 2 / f (2 / s) := fun s hs => by
    rw [max_eq_left hs, min_eq_right hs, mul_one]
  refine ⟨_, ⟨hc, fun s t hst => ?_, by simp⟩, fun r hr => ?_, fun s hs => ?_, fun h s hs => ?_⟩
  · have hl : ∀ {s t : ℝ}, s < t → t ≤ 1 → 2 / f 2 * s < 2 / f 2 * t := fun h _ =>
      mul_lt_mul_of_pos_left h (div_pos two_pos (h0 two_pos))
    have hr : ∀ {s t : ℝ}, 1 ≤ s → s < t → 2 / f (2 / s) < 2 / f (2 / t) := fun h h' =>
      have := one_pos.trans_le h
      div_lt_div_of_pos_left two_pos (h0 (div_pos two_pos (this.trans h')))
        (hf.strictMono (div_lt_div_of_pos_left two_pos this h'))
    have h3 : 2 / f 2 * 1 = 2 / f (2 / 1) := by rw [mul_one, div_one]
    rcases le_or_gt t 1 with ht | ht
    · rw [h1 s (hst.le.trans ht), h1 t ht]
      exact hl hst ht
    · rw [h2 t ht.le]
      rcases lt_or_ge s 1 with hs | hs
      · rw [h1 s hs.le]
        exact (hl hs le_rfl).trans (h3.trans_lt (hr le_rfl ht))
      · rw [h2 s hs]
        exact hr hs hst
  · rw [h2 _ ((one_le_div (by linarith [hr.1])).2 hr.2), div_div_cancel₀ two_ne_zero]
  · have hs' : 0 < s := (div_pos two_pos (one_pos.trans hb.1)).trans_le hs
    rw [h2 s (((one_le_div (one_pos.trans hb.1)).2 hb.2).trans hs),
      hfb _ ((div_le_comm₀ hs' (one_pos.trans hb.1)).2 hs), div_div_cancel₀ two_ne_zero]
  · rw [h1 s hs, h, div_self two_ne_zero, one_mul]

section Collar

variable {A : Type} (d : DiscFamily o A)

theorem div_mem_closedBall {z : ℂ} (hz : z ∈ closedAnnulus) : 2 / z ∈ closedBall (0 : ℂ) 2 := by
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
  exact div_le_self zero_le_two hz.1

/-- The collars are injective and disjoint. -/
theorem injOn_collar : InjOn (fun x : A × ℂ => d.collar x.1 x.2) (univ ×ˢ closedAnnulus) :=
  fun x hx y hy h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (d.injOn (mk_mem_prod (mem_univ x.1) (div_mem_closedBall hx.2))
      (mk_mem_prod (mem_univ y.1) (div_mem_closedBall hy.2)) h)
    exact Prod.ext h1 (inv_injective (mul_left_cancel₀ two_ne_zero
      (by simpa [div_eq_mul_inv] using h2)))

theorem continuousOn_collar (a : A) : ContinuousOn (d.collar a) closedAnnulus :=
  (d.continuousOn a).comp (continuousOn_const.div continuousOn_id fun _ hz =>
    norm_pos_iff.1 (one_pos.trans_le hz.1)) fun _ => div_mem_closedBall

/-- The collars are positive. -/
theorem isPositiveAt_collar (a : A) {z : ℂ} (hz : 1 < ‖z‖) : o.IsPositiveAt (d.collar a) z := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  have hd : ∀ {w : ℂ}, w ≠ 0 → HasDerivAt (fun w : ℂ => 2 / w) (2 * -(w ^ 2)⁻¹) w := fun hw => by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hw).const_mul (2 : ℂ)
  have hm : 2 / z ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
    exact div_lt_self two_pos hz
  refine (d.positive a _ hm).comp (Canon.isPlaneOrientationPreservingAt_of_hasDerivAt (hd hz0)
    (by simp [hz0]) ?_) (hd hz0).continuousAt (isOpen_ball.mem_nhds hm)
    ((d.continuousOn a).mono ball_subset_closedBall) fun z hz w hw h => congrArg Prod.snd
      (d.injOn (mk_mem_prod (mem_univ a) (ball_subset_closedBall hz))
        (mk_mem_prod (mem_univ a) (ball_subset_closedBall hw)) h)
  filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using (hd hw).continuousAt

end Collar

variable [T2Space T] {A : Type} [Fintype A] (d : DiscFamily o A)

/-- **Radial changes of the collars**, the identity near their inner ends, are moves of the surface.
They fix what is left when the discs are removed and its collars are. -/
theorem exists_isMoveFamily_radialMap {f : ℝ → ℝ} (hf : IsRadiusChange f) {b : ℝ}
    (hb : b ∈ Ioc 1 2) (hfb : ∀ r ≤ b, f r = r) : ∃ H : ℝ → T → T, IsMoveFamily o univ ∅ H ∧
      (∀ a, ∀ z ∈ closedAnnulus, H 1 (d.collar a z) = d.collar a (radialMap f z)) ∧
      (∀ t x, (∀ a, ∀ z ∈ closedBall (0 : ℂ) 2, d.disc a z ≠ x) → H t x = x) ∧
      (f 2 = 2 → ∀ t, ∀ x ∉ d.holed, H t x = x) := by
  obtain ⟨g, hg, hgf, hgb, hg1⟩ := exists_isRadiusChange_inv hf hb hfb
  have hb' : 2 / b < 2 := div_lt_self two_pos hb.1
  have hsub : ball (0 : ℂ) 2 ⊆ closedBall 0 2 := ball_subset_closedBall
  choose P hPs hP using fun a => exists_chart_of_isPositiveAt (o := o) isOpen_ball
    ((d.continuousOn a).mono hsub) (fun z hz w hw h => congrArg Prod.snd
      (d.injOn (mk_mem_prod (mem_univ a) (hsub hz)) (mk_mem_prod (mem_univ a) (hsub hw)) h))
    (d.positive a)
  let p (t : ℝ) : ℝ := projIcc 0 1 zero_le_one t
  have hp : Continuous p := continuous_subtype_val.comp continuous_projIcc
  let R (t : ℝ) (r : ℝ) : ℝ := (1 - p t) * r + p t * g r
  have hR : ∀ t, IsRadiusChange (R t) := fun t => hg.interpolate (projIcc _ _ _ t).2
  have hRb : ∀ t s, g s = s → R t s = s := fun t s hs => by
    simp only [R, hs]
    ring
  have hK : closedBall (0 : ℂ) (2 / b) ⊆ ball 0 2 := closedBall_subset_ball hb'
  have hfix : ∀ t, ∀ z ∉ closedBall (0 : ℂ) (2 / b), radialMap (R t) z = z := fun t z hz =>
    (radialMap_congr (g := id) (hRb t _ (hgb _ (by simpa using hz : 2 / b < ‖z‖).le))).trans
      (radialMap_id z)
  have hH := fun a => exists_isMoveFamily_chartTransfer (o := o) (U := univ) (Q := ∅) (P a)
    (K := closedBall 0 (2 / b)) (Hc := fun t => radialMap (R t))
    (fun z hz => by rw [hP]; exact d.positive a z (hPs a ▸ hz)) (hPs a ▸ hK)
    (isCompact_closedBall 0 _) (by simp)
    ((continuous_radialMap_interpolate hg).comp ((hp.comp continuous_fst).prodMk continuous_snd))
    (fun t => radialMap_injective (hR t))
    (fun z => (radialMap_congr (g := id) (by simp [R, p])).trans (radialMap_id z)) hfix
  have hO : ∀ a t, ∀ x ∉ d.disc a '' ball 0 2, chartTransfer (P a) (radialMap (R t)) x = x :=
    fun a t x hx => chartTransfer_of_notMem (P a) (hfix t) fun h => hx (image_mono hK (hP a ▸ h))
  have hd : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint fun a => d.disc a '' ball 0 2 := by
    refine fun a _ a' _ h => disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact h (congrArg Prod.fst (d.injOn (mk_mem_prod (mem_univ a') (hsub hw))
      (mk_mem_prod (mem_univ a) (hsub hz)) hwz)).symm
  obtain ⟨H, hH, hHa, hHf⟩ := exists_isMoveFamily_union _ hd (fun a _ => hH a) fun a _ => hO a
  have hHd : ∀ a t, ∀ z ∈ ball (0 : ℂ) 2, H t (d.disc a z) = d.disc a (radialMap (R t) z) :=
    fun a t z hz => (hHa a (Finset.mem_univ a) t (mem_image_of_mem _ hz)).trans
      (by rw [← hP, chartTransfer_apply _ ((hPs a).ge hz)])
  have hHf : ∀ t x, (∀ a, x ∉ d.disc a '' ball 0 2) → H t x = x := fun t x hx =>
    hHf t x fun a _ => hx a
  refine ⟨H, hH, fun a z hz => ?_, fun t x hx => hHf t x fun a ⟨z, hz, h⟩ => hx a z (hsub hz) h,
    fun h t x hx => ?_⟩
  · rcases hz.1.eq_or_lt with h1 | h1
    · rw [radialMap_congr (g := id) (hfb _ (h1 ▸ hb.1.le)), radialMap_id]
      refine hHf 1 _ ?_
      rintro a' ⟨w, hw, h⟩
      obtain rfl := congrArg Prod.snd (d.injOn (mk_mem_prod (mem_univ a') (hsub hw))
        (mk_mem_prod (mem_univ a) (by simp [← h1] : 2 / z ∈ closedBall (0 : ℂ) 2)) h)
      simp [← h1] at hw
    · have hz0 : ‖z‖ ≠ 0 := (one_pos.trans h1).ne'
      rw [DiscFamily.collar, hHd a 1 _ (by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_ofNat]
        exact div_lt_self two_pos h1)]
      refine congrArg (d.disc a) ?_
      have h1 : R 1 (2 / ‖z‖) = 2 / f ‖z‖ := by
        simp only [R, p, projIcc_right, hgf _ hz]
        ring
      rw [radialMap, radialMap, norm_div, Complex.norm_ofNat, h1]
      push_cast
      field_simp
  · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 (notMem_compl_iff.1 hx)
    rw [hHd a t z (closedBall_subset_ball one_lt_two hz), radialMap_congr (g := id)
      (hRb t _ (hg1 h _ (mem_closedBall_zero_iff.1 hz))), radialMap_id]

/-- Pushing inwards along the collars is a move, seen off the discs. -/
theorem exists_isMoveFamily_collarShrink : ∃ H : ℝ → T → T, IsMoveFamily o univ ∅ H ∧
    ∀ x, (∀ a, ∀ z ∈ ball (0 : ℂ) 1, d.disc a z ≠ x) → H 1 x = collarShrink d.collar x := by
  obtain ⟨H, hH, h1, h2, -⟩ := exists_isMoveFamily_radialMap d isRadiusChange_innerRadius
    (b := 5 / 4) (by norm_num) fun r hr => min_eq_left (by linarith)
  refine ⟨H, hH, fun x hx => ?_⟩
  by_cases h : ∃ a, ∃ z ∈ closedAnnulus, d.collar a z = x
  · obtain ⟨a, z, hz, rfl⟩ := h
    rw [h1 a z hz, collarShrink_apply (injOn_collar d) a hz]
  · rw [collarShrink, dif_neg (by simpa using h)]
    refine h2 1 x fun a z hz hzx => ?_
    rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
    · exact hx a z (mem_ball_zero_iff.2 hz1) hzx
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz1)
      refine h ⟨a, 2 / z, ⟨?_, ?_⟩, ?_⟩
      · rw [norm_div, Complex.norm_ofNat]
        exact (one_le_div (norm_pos_iff.2 hz0)).2 (mem_closedBall_zero_iff.1 hz)
      · rw [norm_div, Complex.norm_ofNat]
        exact div_le_self zero_le_two hz1
      · rw [DiscFamily.collar, div_div_cancel₀ two_ne_zero, hzx]

end Links5.StringNet

end
