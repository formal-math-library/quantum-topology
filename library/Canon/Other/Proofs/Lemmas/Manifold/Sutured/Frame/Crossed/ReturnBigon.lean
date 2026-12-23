import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscBigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.OuterParts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TopArcs

/-!
# The bigon of a returning arc

An arc of the sheet on a square that joins two adjacent levels of one ray bounds with the finger a
bigon in the square. Inside, the bigon meets no core, no edge of the piece and no box of the finger
outside the band between the two levels.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.exists_returnBigon`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsFingerChart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ}
  {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A returning arc between adjacent levels of a ray and the finger between them bound a bigon in
the square, away from the edge, the other cores and the rest of the box. -/
theorem exists_returnBigon (he : F.IsFingerChart φ i M Lv e) (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    {v : ℂ} (hv : v ∈ M) {a b : ℝ} (ha : a ∈ Lv) (hb : b ∈ Lv) (hab : a < b)
    (hadj : ∀ x ∈ Lv, x ∉ Ioo a b)
    (hret : e (v, b) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a)))
    (hedge : Disjoint (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, a)))
      P.edge) :
    ∃ g : ℂ → N, IsBigon ((fun x => e (v, x)) '' Icc a b) (φ ⁻¹' {1}) g ∧
      g 1 = e (v, a) ∧ g (-1) = e (v, b) ∧
      (∀ y ∈ g '' closedBall 0 1, y ∈ discSet P F.core F.disc ∧ 0 < P.height y ∧
        (∀ j ≠ i, F.core j y < 0) ∧ (F.core i y = 0 → y ∈ (fun x => e (v, x)) '' Icc a b)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, F.core i (g z) < 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → F.core i (g z) < 0) ∧
      ∀ p ∈ fingerBox, 0 ≤ p.2 → e p ∈ g '' closedBall 0 1 → p.2 ∈ Icc a b := by
  set S := discSet P F.core F.disc
  set A₀ := connectedComponentIn (S ∩ φ ⁻¹' {1}) (e (v, a))
  have hv1 := he.norm_ray v hv
  have hI : ∀ {x}, x ∈ Icc a b → x ∈ Icc (0 : ℝ) 1 := fun {x} hx =>
    ⟨(he.levels ha).1.le.trans hx.1,
      hx.2.trans ((he.levels hb).2.le.trans (by norm_num))⟩
  have hbox : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → (v, x) ∈ fingerBox := fun {x} hx => by
    simpa using ray_mem_fingerBox hv1 (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hx
  have hcore : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → F.core i (e (v, x)) = 0 := fun {x} hx =>
    (he.core_iff _ (hbox hx) hx.1).2.2 hv1
  have hS : ∀ {x}, x ∈ Icc (0 : ℝ) 1 → e (v, x) ∈ S := fun {x} hx => by
    simpa using he.ray_mem_discSet hv (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hx
  have haI := he.level_mem_Icc ha
  have hbI := he.level_mem_Icc hb
  set D := connectedComponentIn S (e (v, a))
  have hD : D ∈ F.discs := mem_image_of_mem _ (hS haI)
  -- the arc
  obtain ⟨u, hu, x₁, hx₁, α, hα0, hα1, hαk, -⟩ := he.exists_arc_end hφ htr hv ha hedge
  have hend : ∀ y ∈ A₀, F.core i y = 0 → y = e (v, a) ∨ y = e (u, x₁) := fun y hy hk => by
    obtain ⟨t, ht⟩ := α.surjective ⟨y, hy⟩
    have hy' : (α t : N) = y := congrArg Subtype.val ht
    rcases hαk t (hy' ▸ hk) with h | h
    · exact .inl (hy'.symm.trans
        ((congrArg (fun s => (α s : N)) (Subtype.ext h : t = ⟨0, by simp⟩)).trans hα0))
    · exact .inr (hy'.symm.trans
        ((congrArg (fun s => (α s : N)) (Subtype.ext h : t = ⟨1, by simp⟩)).trans hα1))
  have hba : e (v, b) ≠ e (v, a) := fun h => hab.ne' (congrArg Prod.snd
    (e.injOn (he.box_subset (hbox hbI)) (he.box_subset (hbox haI)) h))
  have hub : e (u, x₁) = e (v, b) := ((hend _ hret (hcore hbI)).resolve_left hba).symm
  -- the square and the two arcs
  obtain ⟨d, hd, hdD, hrim⟩ := F.exists_param_rim hD
  have hA₀D : A₀ ⊆ D := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hS haI, (he.sheet_iff _ (hbox haI) haI.1).2 ha⟩)
    ((connectedComponentIn_subset _ _).trans inter_subset_left)
  have hseg : (fun x => e (v, x)) '' Icc a b ⊆ D := by
    refine (isPreconnected_Icc.image _ (e.continuousOn.comp (by fun_prop) fun x hx =>
      he.box_subset (hbox (hI hx)))).subset_connectedComponentIn ⟨a, left_mem_Icc.2 hab.le, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hS (hI hx)
  let α' : ℝ → N := fun t => α (projIcc 0 1 zero_le_one t)
  let σ : ℝ → N := fun t => e (v, a + t * (b - a))
  have hσI : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc a b := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hσ : σ '' Icc 0 1 = (fun x => e (v, x)) '' Icc a b := by
    refine Subset.antisymm (image_subset_iff.2 fun t ht => mem_image_of_mem _ (hσI t ht)) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(x - a) / (b - a), ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩, ?_⟩
    show e (v, a + (x - a) / (b - a) * (b - a)) = e (v, x)
    rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0), add_sub_cancel]
  have hσ0 : σ 0 = e (v, a) := by simp [σ]
  have hσ1 : σ 1 = e (v, b) := by simp [σ]
  have hα'0 : α' 0 = e (v, a) := by
    show (α (projIcc 0 1 zero_le_one 0) : N) = _
    exact (congrArg (fun s => (α s : N)) (projIcc_left zero_le_one)).trans hα0
  have hα'1 : α' 1 = e (v, b) := by
    show (α (projIcc 0 1 zero_le_one 1) : N) = _
    exact ((congrArg (fun s => (α s : N)) (projIcc_right zero_le_one)).trans hα1).trans hub
  have hα'A : ∀ t, α' t ∈ A₀ := fun t => (α _).2
  have hclash : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ α' '' Icc 0 1 := fun t ht ⟨s, _, hs⟩ => by
    have hx := hσI t (Ioo_subset_Icc_self ht)
    have h1 : φ (σ t) = 1 := hs ▸ (connectedComponentIn_subset _ _ (hα'A s)).2
    exact hadj _ ((he.sheet_iff _ (hbox (hI hx)) (hI hx).1).1 h1)
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hσi : InjOn σ (Icc 0 1) := fun s hs t ht h => by
    have := congrArg Prod.snd (e.injOn (he.box_subset (hbox (hI (hσI s hs))))
      (he.box_subset (hbox (hI (hσI t ht)))) h)
    exact mul_right_cancel₀ (by linarith : b - a ≠ 0) (by simpa using this)
  have hα'i : InjOn α' (Icc 0 1) := fun s hs t ht h => by
    have := α.injective (Subtype.ext h)
    simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using this
  obtain ⟨g, hg, hg1, hgm1, hgs, hgD, hgball, havoid⟩ := exists_isBigon_of_mapsTo hd
    (a := σ) (b := α')
    (e.continuousOn.comp (by fun_prop) fun t ht => he.box_subset (hbox (hI (hσI t ht))))
    ((continuous_subtype_val.comp (α.continuous.comp continuous_projIcc)).continuousOn)
    hσi hα'i (hσ0.trans hα'0.symm) (hσ1.trans hα'1.symm) hclash
    (fun t ht => hdD.ge (hseg (hσ.le (mem_image_of_mem σ ht))))
    (fun t _ => hdD.ge (hA₀D (hα'A t)))
  rw [hdD] at hgD
  have hlow : MapsTo g {z | ‖z‖ = 1 ∧ z.im ≤ 0} (φ ⁻¹' {1}) := fun z hz => by
    obtain ⟨t, -, ht⟩ := hg.lower hz
    exact ht ▸ (connectedComponentIn_subset _ _ (hα'A t)).2
  have hout : ∀ z ∈ ball (0 : ℂ) 1, 0 < P.height (g z) ∧ ∀ j, F.core j (g z) < 0 := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hgball (mem_image_of_mem g hz)
    have hws := F.subset_discSet hD (hgD (mem_image_of_mem g (ball_subset_closedBall hz)))
    have hne : ¬(P.height (g z) = 0 ∨ ∃ j, F.core j (g z) = 0) := fun h =>
      (mem_ball_zero_iff.1 hw).ne ((hrim w (mem_ball_zero_iff.1 hw).le).2 (hwz.symm ▸ h))
    exact ⟨hws.1.1.lt_of_ne fun h => hne (.inl h.symm),
      fun j => (hws.1.2 j).lt_of_ne fun h => hne (.inr ⟨j, h⟩)⟩
  have hrimg : ∀ y ∈ g '' sphere 0 1, y ∈ (fun x => e (v, x)) '' Icc a b ∨ y ∈ A₀ := fun y hy => by
    rcases hgs.le hy with h | ⟨t, -, rfl⟩
    exacts [.inl (hσ.le h), .inr (hα'A t)]
  refine ⟨g, ⟨hg.isDiscMap, fun z hz => hσ.le (hg.upper hz), hlow⟩, hg1.trans hσ0,
    hgm1.trans hσ1, fun y hy => ?_, fun z hz => (hout z hz).2 i, fun z hz hzi => ?_,
    fun p hp hp0 hpg => ?_⟩
  · have hyD := hgD hy
    refine ⟨F.subset_discSet hD hyD, ?_, fun j hj =>
      F.core_neg_of_mem_square hD (mem_connectedComponentIn (hS haI)) (hcore haI) hyD hj, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := hy
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact (hout z (mem_ball_zero_iff.2 h)).1
      rcases hrimg _ ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩ with ⟨x, hx, hxz⟩ | hA
      · rw [← hxz]
        exact (he.isLevelChart.pos_iff _ (he.box_subset (hbox (hI hx)))).2
          ((he.levels ha).1.trans_le hx.1)
      · exact (F.subset_discSet hD hyD).1.1.lt_of_ne fun h0 =>
          disjoint_left.1 hedge hA h0.symm
    · intro hk
      obtain ⟨z, hz, rfl⟩ := hy
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact absurd hk ((hout z (mem_ball_zero_iff.2 h)).2 i).ne
      rcases hrimg _ ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩ with h' | hA
      · exact h'
      · rcases hend _ hA hk with e' | e'
        · exact ⟨a, left_mem_Icc.2 hab.le, e'.symm⟩
        · exact ⟨b, right_mem_Icc.2 hab.le, (e'.trans hub).symm⟩
  · obtain ⟨t, ht, htz⟩ := hg.lower ⟨hz, hzi.le⟩
    refine (F.subset_discSet hD (hgD ⟨z, mem_closedBall_zero_iff.2 hz.le, rfl⟩)).1.2 i
      |>.lt_of_ne fun hk => ?_
    have key : ∀ w : ℂ, w.im = 0 → ‖w‖ = 1 → g z ≠ g w := fun w hw hw1 h => by
      rw [hg.isDiscMap.injOn (mem_closedBall_zero_iff.2 hz.le)
        (mem_closedBall_zero_iff.2 hw1.le) h] at hzi
      exact hzi.ne hw
    rcases hend _ (htz ▸ hα'A t) hk with e' | e'
    · exact key 1 (by simp) (by simp) (e'.trans (hg1.trans hσ0).symm)
    · exact key (-1) (by simp) (by simp) (e'.trans (hub.trans (hgm1.trans hσ1).symm))
  · -- a point of the box outside the band is joined to the core off the bigon
    by_contra hx
    have hpS := F.subset_discSet hD (hgD hpg)
    obtain ⟨h1, hu'⟩ := (he.disc_iff p hp hp0).1 hpS
    set w := p.1 / (‖p.1‖ : ℂ)
    set T := (fun r : ℝ => e ((r : ℂ) * w, p.2)) '' Icc 1 ‖p.1‖
    have hpI : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp0, (abs_le.1 hp.2).2⟩
    have hr : ∀ r ∈ Icc (1 : ℝ) ‖p.1‖, r ∈ Icc (1 : ℝ) 4 := fun r hr => ⟨hr.1, hr.2.trans hp.1⟩
    have hwb : (w, p.2) ∈ fingerBox := by
      have := ray_mem_fingerBox (he.norm_ray _ hu') (hr 1 (left_mem_Icc.2 h1)) hpI
      simpa using this
    have hTS : T ⊆ S := image_subset_iff.2 fun r hr' => he.ray_mem_discSet hu' (hr r hr') hpI
    have hTc : IsPreconnected T := isPreconnected_Icc.image _ (e.continuousOn.comp (by fun_prop)
      fun r hr' => he.box_subset (ray_mem_fingerBox (he.norm_ray _ hu') (hr r hr') hpI))
    have hpT : e p ∈ T := by
      refine ⟨‖p.1‖, right_mem_Icc.2 h1, congrArg e (Prod.ext ?_ rfl)⟩
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))
    have hTD : T ⊆ D := by
      rw [show D = connectedComponentIn S (e p) from connectedComponentIn_eq (hgD hpg)]
      exact hTc.subset_connectedComponentIn hpT hTS
    refine disjoint_left.1 (havoid T (hdD.symm ▸ hTD) hTc (disjoint_left.2 ?_) ?_) hpT hpg
    · rintro _ ⟨r, hr', rfl⟩ (h | ⟨t, -, ht⟩)
      · obtain ⟨x, hx', hxe⟩ := hσ.le h
        have := congrArg Prod.snd (e.injOn (he.box_subset (hbox (hI hx')))
          (he.box_subset (ray_mem_fingerBox (he.norm_ray _ hu') (hr r hr') hpI)) hxe)
        exact hx (show p.2 ∈ Icc a b from (show x = p.2 from this) ▸ hx')
      · have hA : e ((r : ℂ) * w, p.2) ∈ A₀ := by
          rw [← show α' t = e ((r : ℂ) * w, p.2) from ht]; exact hα'A t
        have hLv : p.2 ∈ Lv :=
          (he.sheet_iff _ (ray_mem_fingerBox (he.norm_ray _ hu') (hr r hr') hpI)
          hp0).1 (connectedComponentIn_subset _ _ hA).2
        have hfoot : e (w, p.2) ∈ A₀ := by
          rw [show A₀ = connectedComponentIn (S ∩ φ ⁻¹' {1}) (e ((r : ℂ) * w, p.2)) from
            connectedComponentIn_eq hA]
          refine hTc.subset_connectedComponentIn ⟨r, hr', rfl⟩
            (fun y hy => show y ∈ S ∩ φ ⁻¹' {1} from ⟨hTS hy, ?_⟩)
            ⟨1, left_mem_Icc.2 h1, by simp⟩
          obtain ⟨r', hr'', rfl⟩ := hy
          exact (he.sheet_iff _ (ray_mem_fingerBox (he.norm_ray _ hu') (hr r' hr'') hpI) hp0).2 hLv
        have hwk : F.core i (e (w, p.2)) = 0 := (he.core_iff _ hwb hp0).2.2 (he.norm_ray _ hu')
        rcases hend _ hfoot hwk with e' | e'
        · exact hx ((congrArg Prod.snd (e.injOn (he.box_subset hwb) (he.box_subset (hbox haI)) e'))
            ▸ left_mem_Icc.2 hab.le)
        · exact hx ((congrArg Prod.snd (e.injOn (he.box_subset hwb) (he.box_subset (hbox hbI))
            (e'.trans hub))) ▸ right_mem_Icc.2 hab.le)
    · refine ⟨e (w, p.2), ⟨1, left_mem_Icc.2 h1, by simp⟩, ?_⟩
      obtain ⟨c, hc, hcw⟩ := hdD.ge (hTD ⟨1, left_mem_Icc.2 h1, rfl⟩)
      refine ⟨c, mem_sphere_zero_iff_norm.2 ((hrim c (mem_closedBall_zero_iff.1 hc)).2
        (.inr ⟨i, ?_⟩)), hcw.trans (by simp)⟩
      rw [hcw]
      simp only [Complex.ofReal_one, one_mul]
      exact (he.core_iff _ hwb hp0).2.2 (he.norm_ray _ hu')

end Canon.Sutured.Frame.IsFingerChart

end
