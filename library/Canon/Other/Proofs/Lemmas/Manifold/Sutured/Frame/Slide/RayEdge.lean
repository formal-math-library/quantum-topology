import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.TopArcs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.BottomLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.Exists
import Canon.Other.Proofs.Lemmas.Topology.GateWords

/-!
# An arc of the top level reaches the edge

If no arc from the top level of a finger reached the edge of the piece, and none returned to
another level, the top cross-section of the core and these arcs would lie in a disc of the sheet.
With it, the bottom arc of a square would be homotopic in the piece to an arc on the rim of the
mouth, so the two would make a curve on the edge of the core that bounds a disc in the piece and is
not on the mouth.

## Main results

* `Canon.Sutured.Frame.exists_ray_reaching_edge`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval Real

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}
  {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {T : ℝ}

namespace IsFingerChart

variable (he : F.IsFingerChart φ i M Lv e)
include he

omit [T2Space N] in
/-- The top cross-section is on the sheet, in the open piece. -/
private theorem level_spec (hT : T ∈ Lv) {z : ℂ} (hz : ‖z‖ ≤ 4) :
    (z, T) ∈ e.source ∧ 0 < P.height (e (z, T)) ∧ φ (e (z, T)) = 1 := by
  have hb : ((z, T) : ℂ × ℝ) ∈ fingerBox :=
    ⟨hz, abs_le.2 ⟨by linarith [(he.level_mem_Icc hT).1], (he.level_mem_Icc hT).2⟩⟩
  exact ⟨he.box_subset hb, (he.isLevelChart.pos_iff _ (he.box_subset hb)).2 (he.levels hT).1,
    (he.sheet_iff _ hb (he.levels hT).1.le).2 hT⟩

omit [T2Space N] in
/-- A ray at a level lies in one arc of the sheet. -/
private theorem level_ray_mem (hT : T ∈ Lv) {v : ℂ} (hv : v ∈ M) {r : ℝ}
    (hr : r ∈ Icc (1 : ℝ) 4) :
    e ((r : ℂ) * v, T) ∈
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) := by
  have hn : ∀ s ∈ Icc (1 : ℝ) 4, ‖(s : ℂ) * v‖ ≤ 4 := fun s hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hs.1), he.norm_ray v hv,
      mul_one]
    exact hs.2
  refine (isPreconnected_Icc.image (fun s : ℝ => e ((s : ℂ) * v, T))
    (e.continuousOn.comp (by fun_prop) fun s hs =>
      (he.level_spec hT (hn s hs)).1)).subset_connectedComponentIn
    ⟨1, left_mem_Icc.2 (by norm_num), by simp⟩ ?_ (mem_image_of_mem _ hr)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨he.ray_mem_discSet hv hs (he.level_mem_Icc hT), (he.level_spec hT (hn s hs)).2.2⟩

omit [T2Space N] in
/-- Near the top cross-section the sheet at the cores and on the discs is the cross-section and
the rays at its level. -/
private theorem eventually_near_level (hT : T ∈ Lv) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 1) {Z : Set N}
    (hΔ : ∀ z : ℂ, ‖z‖ ≤ 1 → e (z, T) ∈ Z)
    (hA : ∀ v ∈ M, connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) ⊆ Z) :
    ∀ᶠ y in 𝓝 (e (z₀, T)), 0 < P.height y ∧
      (φ y = 1 → ((∃ j, 0 ≤ F.core j y) ∨ y ∈ discSet P F.core F.disc) → y ∈ Z) := by
  have hsrc := (he.level_spec hT (hz₀.trans (by norm_num))).1
  rw [← e.map_nhds_eq hsrc, eventually_map]
  have h1 : ∀ᶠ x in 𝓝 T, x ∈ Lv → x = T := by
    have h : ∀ᶠ x in 𝓝 T, ∀ r ∈ Lv, r ≠ T → x ≠ r :=
      Lv.eventually_all.2 fun r _ => by
        rcases eq_or_ne r T with rfl | h
        · exact .of_forall fun _ h => absurd rfl h
        · exact (eventually_ne_nhds h.symm).mono fun _ hx _ => hx
    exact h.mono fun x hx hxL => by_contra fun hne => hx x hxL hne rfl
  have h2 : ∀ᶠ x in 𝓝 T, x ∈ Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhds (he.levels hT).1 ((he.levels hT).2.trans (by norm_num))
  have h3 : ∀ᶠ z in 𝓝 z₀, ‖z‖ < 4 :=
    continuous_norm.continuousAt.eventually_lt_const (hz₀.trans_lt (by norm_num))
  rw [nhds_prod_eq]
  filter_upwards [h3.prod_mk (h1.and h2)] with ⟨z, x⟩ ⟨hz, hxT, hx⟩
  have hb : ((z, x) : ℂ × ℝ) ∈ fingerBox :=
    ⟨hz.le, abs_le.2 ⟨by linarith [hx.1], hx.2.le⟩⟩
  refine ⟨(he.isLevelChart.pos_iff _ (he.box_subset hb)).2 hx.1, fun hφ h => ?_⟩
  obtain rfl : x = T := hxT ((he.sheet_iff _ hb hx.1.le).1 hφ)
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · exact hΔ z hz1
  have hd : e (z, x) ∈ discSet P F.core F.disc := h.resolve_left fun ⟨j, hj⟩ => by
    rcases eq_or_ne j i with rfl | hne
    · exact hz1.not_ge ((he.core_iff _ hb hx.1.le).1.1 hj)
    · exact (he.core_neg j hne _ hb hx.1.le).not_ge hj
  obtain ⟨-, hM⟩ := (he.disc_iff _ hb hx.1.le).1 hd
  have := hA _ hM (he.level_ray_mem hT hM (r := ‖z‖) ⟨hz1.le, hz.le⟩)
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (zero_lt_one.trans hz1).ne')] at this

variable [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] in
/-- Near an arc off the core the sheet at the cores and on the discs is the arc. -/
private theorem eventually_near_arc (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (hT : T ∈ Lv) {v : ℂ} (hv : v ∈ M) {y : N}
    (hy : y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)))
    (hh : 0 < P.height y) (hk : F.core i y ≠ 0) :
    ∀ᶠ z in 𝓝 y, 0 < P.height z ∧ (φ z = 1 →
      ((∃ j, 0 ≤ F.core j z) ∨ z ∈ discSet P F.core F.disc) →
        z ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T))) := by
  set L := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  set A := connectedComponentIn L (e (v, T))
  have hyL : y ∈ L := connectedComponentIn_subset _ _ hy
  have hvb : ‖v‖ ≤ 4 := (he.norm_ray v hv).le.trans (by norm_num)
  have hvs : e (v, T) ∈ discSet P F.core F.disc := by
    simpa using he.ray_mem_discSet hv (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
      (he.level_mem_Icc hT)
  have hvk : F.core i (e (v, T)) = 0 := (he.core_iff _
    ⟨hvb, abs_le.2 ⟨by linarith [(he.level_mem_Icc hT).1], (he.level_mem_Icc hT).2⟩⟩
    (he.level_mem_Icc hT).1).2.2 (he.norm_ray v hv)
  have hyD : y ∈ connectedComponentIn (discSet P F.core F.disc) (e (v, T)) :=
    connectedComponentIn_mono _ inter_subset_left hy
  have hneg : ∀ j, F.core j y < 0 := fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact (hyL.1.1.2 j).lt_of_ne hk
    · exact F.core_neg_of_mem_square (mem_image_of_mem _ hvs) (mem_connectedComponentIn hvs) hvk
        hyD hne
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (F.disc z).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hev : ∀ᶠ z in 𝓝 y, (∀ j, F.core j z < 0) ∧ 0 < P.height z ∧ 0 < (φ z).re ∧
      ((F.disc z).im = 0 → z ∈ discSet P F.core F.disc) := by
    filter_upwards [F.eventually_mem_discSet_iff hyL.1,
      eventually_all.2 fun j => (F.continuous_core j).continuousAt.eventually_lt_const (hneg j),
      P.continuous_height.continuousAt.eventually_const_lt hh,
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually_const_lt
        (show (0 : ℝ) < (φ y).re by simp [show φ y = 1 from hyL.2])] with z hz hzk hz0 hzre
    exact ⟨hzk, hz0, hzre, fun h => hz.2 ⟨hz0.le, fun j hj => absurd hj (hneg j).ne, h⟩⟩
  obtain ⟨W, hW, hyW, hWO, -, -, hconv⟩ :=
    exists_submersion_box (hφ.contMDiff_im.prodMk_space hd) (htr y hyL.1 hyL.2) hev
  filter_upwards [hW.mem_nhds hyW, hev] with z hzW hz
  refine ⟨hz.2.1, fun hz1 h => ?_⟩
  have hzd : z ∈ discSet P F.core F.disc :=
    h.resolve_left fun ⟨j, hj⟩ => (hz.1 j).not_ge hj
  rw [show A = connectedComponentIn L y from connectedComponentIn_eq hy]
  refine (hconv _ (convex_singleton (0 : ℝ × ℝ))).1.subset_connectedComponentIn ⟨hyW, ?_⟩ ?_
    ⟨hzW, ?_⟩
  · simp [show φ y = 1 from hyL.2, show F.disc y = 1 from hyL.1.2]
  · intro u hu
    obtain ⟨-, hu0, hure, hud⟩ := hWO hu.1
    have h0 : (φ u).im = 0 ∧ (F.disc u).im = 0 := Prod.ext_iff.1 hu.2
    exact ⟨hud h0.2, hφ.eq_one_of_im_eq_zero hu0.le h0.1 hure.le⟩
  · simp [hz1, show F.disc z = 1 from hzd.2]

variable [SigmaCompactSpace N]

/-- The top cross-section and an arc between two rays of a square lie in no common disc of the
sheet. -/
private theorem false_of_disc (hT : T ∈ Lv) {v w : ℂ} (hv : v ∈ M) (hw : w ∈ M) (hwv : w ≠ v)
    (β : Icc (0 : ℝ) 1 ≃ₜ ↥(connectedComponentIn (discSet P F.core F.disc) (e (v, 0)) ∩
      {y | F.core i y = 0}))
    (hβ0 : (β ⟨0, by simp⟩ : N) = e (v, 0)) (hβ1 : (β ⟨1, by simp⟩ : N) = e (w, 0))
    (hβh : ∀ t, P.height (β t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (α : Icc (0 : ℝ) 1 ≃ₜ
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)))
    (hα0 : (α ⟨0, by simp⟩ : N) = e (v, T)) (hα1 : (α ⟨1, by simp⟩ : N) = e (w, T))
    {G : ℂ → N} (hG : IsDiscMap G) (hGP : G '' closedBall 0 1 ⊆ P.side)
    (hΔ : ∀ z : ℂ, ‖z‖ ≤ 1 → e (z, T) ∈ G '' closedBall 0 1)
    (hA : connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) ⊆
      G '' closedBall 0 1) : False := by
  obtain ⟨hvs, -⟩ := he.foot_spec hv
  let A := connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T))
  let D := connectedComponentIn (discSet P F.core F.disc) (e (v, 0))
  have h14 : (1 : ℝ) ∈ Icc (1 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  have hcomp : ∀ u ∈ M, ∀ x ∈ Icc (0 : ℝ) 1,
      connectedComponentIn (discSet P F.core F.disc) (e (u, x)) =
        connectedComponentIn (discSet P F.core F.disc) (e (u, 0)) ∧
      e (u, x) ∈ discSet P F.core F.disc := fun u hu x hx => by
    have h := he.connectedComponentIn_ray hu h14 hx
    have h' := he.ray_mem_discSet hu h14 hx
    simp only [Complex.ofReal_one, one_mul] at h h'
    exact ⟨h, h'⟩
  have hwD : e (w, 0) ∈ D := (congrArg (· ∈ D) hβ1).mp (β _).2.1
  have hrayD : ∀ u ∈ M, e (u, 0) ∈ D → ∀ x ∈ Icc (0 : ℝ) 1, e (u, x) ∈ D := fun u hu huD x hx => by
    rw [show D = connectedComponentIn (discSet P F.core F.disc) (e (u, x)) from
      (connectedComponentIn_eq huD).trans (hcomp u hu x hx).1.symm]
    exact mem_connectedComponentIn (hcomp u hu x hx).2
  have hDP : D ⊆ P.side := (connectedComponentIn_subset _ _).trans fun y hy => hy.1.1
  have hAD : A ⊆ D := by
    have hT' := hrayD v hv (mem_connectedComponentIn hvs) T (he.level_mem_Icc hT)
    rw [show D = connectedComponentIn (discSet P F.core F.disc) (e (v, T)) from
      connectedComponentIn_eq hT']
    exact connectedComponentIn_mono _ inter_subset_left
  -- the three simply connected parts
  set K : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc 0 1
  have hKbox : K ⊆ fingerBox := fun p hp => ⟨(mem_closedBall_zero_iff.1 hp.1).trans (by norm_num),
    abs_le.2 ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  have hKP : e '' K ⊆ P.side := by
    rintro _ ⟨p, hp, rfl⟩
    show (0 : ℝ) ≤ P.height (e p)
    rcases hp.2.1.eq_or_lt with h | h
    · exact ((he.isLevelChart.eq_zero_iff _ (he.box_subset (hKbox hp))).2 h.symm).ge
    · exact ((he.isLevelChart.pos_iff _ (he.box_subset (hKbox hp))).2 h).le
  have hDsc : IsSimplyConnected (Subtype.val ⁻¹' D : Set P.side) :=
    F.isSimplyConnected_preimage_disc hvs
  have hKsc : IsSimplyConnected (Subtype.val ⁻¹' (e '' K) : Set P.side) :=
    isSimplyConnected_preimage_image
      ((isCompact_closedBall 0 1).prod isCompact_Icc)
      ((convex_closedBall 0 1).prod (convex_Icc 0 1)) ⟨0, by simp⟩
      (e.continuousOn.mono fun p hp => he.box_subset (hKbox hp))
      (e.injOn.mono fun p hp => he.box_subset (hKbox hp)) hKP
  have hGsc : IsSimplyConnected (Subtype.val ⁻¹' (G '' closedBall 0 1) : Set P.side) :=
    isSimplyConnected_preimage_image (isCompact_closedBall 0 1)
      (convex_closedBall 0 1) (nonempty_closedBall.2 zero_le_one) hG.continuousOn hG.injOn hGP
  -- the angle between the rays
  set θ := (w / v).arg
  have hv1 := he.norm_ray v hv
  have hvne : v ≠ 0 := norm_pos_iff.1 (by rw [hv1]; exact one_pos)
  have hθw : v * (Circle.exp (θ * 1) : ℂ) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I (w / v)
    rw [norm_div, he.norm_ray w hw, hv1, div_one, Complex.ofReal_one, one_mul] at h
    rw [mul_one, Circle.coe_exp, h, mul_div_cancel₀ _ hvne]
  have hθ0 : θ ≠ 0 := fun h => hwv (by rw [← hθw, h]; simp)
  have harc : ∀ t : I, ‖v * (Circle.exp (θ * t) : ℂ)‖ = 1 := fun t => by
    rw [norm_mul, hv1, Circle.norm_coe, mul_one]
  have hcK : ∀ t : I, ((v * (Circle.exp (θ * t) : ℂ), 0) : ℂ × ℝ) ∈ K := fun t =>
    ⟨mem_closedBall_zero_iff.2 (harc t).le, left_mem_Icc.2 zero_le_one⟩
  have hseg : ∀ t : I, ‖(1 - (t : ℝ)) • v + (t : ℝ) • w‖ ≤ 1 := fun t => mem_closedBall_zero_iff.1
    (convex_closedBall (0 : ℂ) 1 (mem_closedBall_zero_iff.2 hv1.le)
      (mem_closedBall_zero_iff.2 (he.norm_ray w hw).le) (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel _ _))
  have hlK : ∀ u ∈ M, ∀ t : I, ((u, (t : ℝ) * T) : ℂ × ℝ) ∈ K := fun u hu t =>
    ⟨mem_closedBall_zero_iff.2 (he.norm_ray u hu).le, mul_nonneg t.2.1 (he.level_mem_Icc hT).1,
      mul_le_one₀ t.2.2 (he.level_mem_Icc hT).1 (he.level_mem_Icc hT).2⟩
  have hec : ∀ {f : I → ℂ × ℝ}, Continuous f → (∀ t, f t ∈ K) → Continuous fun t => e (f t) :=
    fun hf h => e.continuousOn.comp_continuous hf fun t => he.box_subset (hKbox (h t))
  -- the six paths
  let a : P.side := ⟨e (v, 0), hDP (mem_connectedComponentIn hvs)⟩
  let b : P.side := ⟨e (w, 0), hDP hwD⟩
  let p : P.side := ⟨e (v, T), hDP (hrayD v hv (mem_connectedComponentIn hvs) T
    (he.level_mem_Icc hT))⟩
  let q : P.side := ⟨e (w, T), hDP (hrayD w hw hwD T (he.level_mem_Icc hT))⟩
  let pβ : Path a b :=
    { toFun := fun t => ⟨β t, hDP (β t).2.1⟩
      continuous_toFun := (continuous_subtype_val.comp β.continuous).subtype_mk _
      source' := Subtype.ext hβ0
      target' := Subtype.ext hβ1 }
  let pα : Path p q :=
    { toFun := fun t => ⟨α t, hDP (hAD (α t).2)⟩
      continuous_toFun := (continuous_subtype_val.comp α.continuous).subtype_mk _
      source' := Subtype.ext hα0
      target' := Subtype.ext hα1 }
  let pm : Path a b :=
    { toFun := fun t => ⟨e (v * (Circle.exp (θ * t) : ℂ), 0), hKP (mem_image_of_mem _ (hcK t))⟩
      continuous_toFun := (hec (by fun_prop) hcK).subtype_mk _
      source' := Subtype.ext (by simp [a])
      target' := Subtype.ext (by simp only [b, Icc.coe_one, hθw]) }
  have hTK : ∀ t : I, (((1 - (t : ℝ)) • v + (t : ℝ) • w, T) : ℂ × ℝ) ∈ K := fun t =>
    ⟨mem_closedBall_zero_iff.2 (hseg t), he.level_mem_Icc hT⟩
  let pc : Path p q :=
    { toFun := fun t => ⟨e ((1 - (t : ℝ)) • v + (t : ℝ) • w, T), hKP (mem_image_of_mem _ (hTK t))⟩
      continuous_toFun := (hec (by fun_prop) hTK).subtype_mk _
      source' := Subtype.ext (by simp [p])
      target' := Subtype.ext (by simp [q]) }
  let lv : Path a p :=
    { toFun := fun t => ⟨e (v, t * T), hKP (mem_image_of_mem _ (hlK v hv t))⟩
      continuous_toFun := (hec (by fun_prop) (hlK v hv)).subtype_mk _
      source' := Subtype.ext (by simp [a])
      target' := Subtype.ext (by simp [p]) }
  let lw : Path b q :=
    { toFun := fun t => ⟨e (w, t * T), hKP (mem_image_of_mem _ (hlK w hw t))⟩
      continuous_toFun := (hec (by fun_prop) (hlK w hw)).subtype_mk _
      source' := Subtype.ext (by simp [b])
      target' := Subtype.ext (by simp [q]) }
  have htmul : ∀ t : I, (t : ℝ) * T ∈ Icc (0 : ℝ) 1 := fun t => (hlK v hv t).2
  have hlvD : range lv ⊆ Subtype.val ⁻¹' D := by
    rintro _ ⟨t, rfl⟩
    exact hrayD v hv (mem_connectedComponentIn hvs) _ (htmul t)
  have hlwD : range lw ⊆ Subtype.val ⁻¹' D := by
    rintro _ ⟨t, rfl⟩
    exact hrayD w hw hwD _ (htmul t)
  have h1 := IsSimplyConnected.mk_eq_mk hDsc pβ (lv.trans (pα.trans lw.symm)) (by
      rintro _ ⟨t, rfl⟩
      exact (β t).2.1) (by
    rw [Path.trans_range, Path.trans_range, Path.symm_range, union_subset_iff, union_subset_iff]
    exact ⟨hlvD, range_subset_iff.2 fun t => hAD (α t).2, hlwD⟩)
  have h2 := IsSimplyConnected.mk_eq_mk hGsc pα pc (range_subset_iff.2 fun t => hA (α t).2)
    (range_subset_iff.2 fun t => hΔ _ (hseg t))
  have h3 := IsSimplyConnected.mk_eq_mk hKsc (lv.trans (pc.trans lw.symm)) pm (by
    rw [Path.trans_range, Path.trans_range, Path.symm_range, union_subset_iff, union_subset_iff]
    exact ⟨range_subset_iff.2 fun t => mem_image_of_mem _ (hlK v hv t),
      range_subset_iff.2 fun t => mem_image_of_mem _ (hTK t),
      range_subset_iff.2 fun t => mem_image_of_mem _ (hlK w hw t)⟩)
    (range_subset_iff.2 fun t => mem_image_of_mem _ (hcK t))
  have hβm : pβ.Homotopic pm := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [h1, ← h3]
    simp only [Path.Homotopic.Quotient.mk_trans, h2]
  have hmh : ∀ t, P.height (pm t : N) = 0 := fun t =>
    (he.isLevelChart.eq_zero_iff _ (he.box_subset (hKbox (hcK t)))).2 rfl
  have hminj : Injective pm := fun s t hst => by
    have h : (pm s : N) = pm t := congrArg Subtype.val hst
    have h' := e.injOn (he.box_subset (hKbox (hcK s))) (he.box_subset (hKbox (hcK t))) h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective
      (mul_left_cancel₀ hvne (congrArg Prod.fst h')) : Circle.exp (θ * s) = Circle.exp (θ * t))
    have hlt : |θ * ((s : ℝ) - t)| ≤ π := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2
        ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩)).trans (Complex.abs_arg_le_pi _)
    obtain rfl : n = 0 := by
      by_contra hn0
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [show θ * ((s : ℝ) - t) = n * (2 * π) by rw [mul_sub, hn]; ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt
      nlinarith [Real.pi_pos]
    exact Subtype.ext (mul_left_cancel₀ hθ0 (by simpa using hn))
  exact F.not_homotopic_bottom (connectedComponentIn_subset _ _) β hβh pβ pm (fun _ => rfl) hmh
    (fun t => (he.core_iff _ (hKbox (hcK t)) le_rfl).2.2 (harc t)) hminj hβm

end IsFingerChart

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- Some square has at the top level an arc that reaches the edge of the piece, if none returns to
another level. -/
theorem exists_ray_reaching_edge [SimplyConnectedSpace N]
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (he : F.IsFingerChart φ i M Lv e) (hT : T ∈ Lv)
    (hret : ∀ v ∈ M, ∀ u ∈ M, ∀ x ∈ Lv,
      e (u, x) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) → x = T) :
    ∃ v ∈ M, (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e ((2 : ℂ) * v, T)) ∩ P.edge).Nonempty := by
  set L := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  by_contra! hnone
  have havoid : ∀ v ∈ M, Disjoint (connectedComponentIn L (e (v, T))) P.edge := fun v hv => by
    have h := he.level_ray_mem hT hv (r := 2) ⟨by norm_num, by norm_num⟩
    rw [Complex.ofReal_ofNat] at h
    rw [connectedComponentIn_eq h, disjoint_iff_inter_eq_empty]
    exact hnone v hv
  choose! w hw hwv hβ hα using fun v hv => he.exists_top_pairing hφ htr hT hret havoid (v := v) hv
  obtain ⟨v₀, hv₀⟩ : M.Nonempty := by
    obtain ⟨x, hx, hxk⟩ := F.exists_mem_discSet_core_eq_zero i
    obtain ⟨β, hβ⟩ := F.exists_bottom_arc (mem_image_of_mem _ hx) (mem_connectedComponentIn hx) hxk
    obtain ⟨u, hu, -⟩ := he.exists_ray_of_core_eq_zero
      (connectedComponentIn_subset _ _ (β ⟨0, by simp⟩).2.1) ((hβ _).2 (.inl rfl))
      (β ⟨0, by simp⟩).2.2
    exact ⟨u, hu⟩
  set Δ : Set N := (fun z => e (z, T)) '' closedBall 0 1
  set Z := Δ ∪ ⋃ v ∈ M, connectedComponentIn L (e (v, T))
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z‖ ≤ 4 := fun z hz =>
    (mem_closedBall_zero_iff.1 hz).trans (by norm_num)
  have hqc : ContinuousOn (fun z : ℂ => e (z, T)) (closedBall 0 1) :=
    e.continuousOn.comp (by fun_prop) fun z hz => (he.level_spec hT (hball z hz)).1
  have hΔZ : ∀ z : ℂ, ‖z‖ ≤ 1 → e (z, T) ∈ Z := fun z hz =>
    .inl ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  have hAZ : ∀ v ∈ M, connectedComponentIn L (e (v, T)) ⊆ Z := fun v hv =>
    (subset_biUnion_of_mem (u := fun v => connectedComponentIn L (e (v, T))) hv).trans
      subset_union_right
  have hpA : ∀ v ∈ M, e (v, T) ∈ connectedComponentIn L (e (v, T)) := fun v hv => by
    simpa using he.level_ray_mem hT hv (r := 1) ⟨le_rfl, by norm_num⟩
  have hZ1 : ∀ y ∈ Z, 0 < P.height y ∧ φ y = 1 := by
    rintro y (⟨z, hz, rfl⟩ | hy)
    · exact (he.level_spec hT (hball z hz)).2
    · obtain ⟨v, hv, hy⟩ := mem_iUnion₂.1 hy
      have hyL := connectedComponentIn_subset _ _ hy
      exact ⟨hyL.1.1.1.lt_of_ne fun h => disjoint_left.1 (havoid v hv) hy h.symm, hyL.2⟩
  have hLc : IsCompact L :=
    F.isCompact_discSet.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)
  have hZc : IsCompact Z := ((isCompact_closedBall 0 1).image_of_continuousOn hqc).union <|
    M.finite_toSet.isCompact_biUnion fun v hv => by
      have := isCompact_iff_compactSpace.2 ((hα v hv).choose.compactSpace)
      exact this
  have hZp : IsConnected Z := by
    refine ⟨⟨_, hΔZ 0 (by simp)⟩, isPreconnected_of_forall (e (0, T)) fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact ⟨Δ, subset_union_left, ⟨0, by simp, rfl⟩, hy,
        (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hqc⟩
    · obtain ⟨v, hv, hy⟩ := mem_iUnion₂.1 hy
      exact ⟨Δ ∪ connectedComponentIn L (e (v, T)), union_subset subset_union_left (hAZ v hv),
        .inl ⟨0, by simp, rfl⟩, .inr hy,
        ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ hqc).union (e (v, T))
          ⟨v, mem_closedBall_zero_iff.2 (he.norm_ray v hv).le, rfl⟩ (hpA v hv)
          isPreconnected_connectedComponentIn⟩
  -- a thin neighbourhood of the cross-section and the arcs
  let U := interior {y | 0 < P.height y ∧
    (φ y = 1 → ((∃ j, 0 ≤ F.core j y) ∨ y ∈ discSet P F.core F.disc) → y ∈ Z)}
  have hZU : Z ⊆ U := fun y hy => mem_interior_iff_mem_nhds.2 <| by
    rcases hy with ⟨z, hz, rfl⟩ | hy'
    · exact he.eventually_near_level hT (mem_closedBall_zero_iff.1 hz) hΔZ hAZ
    obtain ⟨v, hv, hyA⟩ := mem_iUnion₂.1 hy'
    by_cases hk : F.core i y = 0
    · obtain ⟨α, h0, h1, hαk⟩ := hα v hv
      obtain ⟨t, ht⟩ := α.surjective ⟨y, hyA⟩
      rcases hαk t (by rw [ht]; exact hk) with h | h
      · rw [show y = e (v, T) by rw [← h0, show (⟨0, _⟩ : Icc (0 : ℝ) 1) = t from
          Subtype.ext h.symm, ht]]
        exact he.eventually_near_level hT (he.norm_ray v hv).le hΔZ hAZ
      · rw [show y = e (w v, T) by rw [← h1, show (⟨1, _⟩ : Icc (0 : ℝ) 1) = t from
          Subtype.ext h.symm, ht]]
        exact he.eventually_near_level hT (he.norm_ray _ (hw v hv)).le hΔZ hAZ
    · exact (he.eventually_near_arc hφ htr hT hv hyA (hZ1 y (hAZ v hv hyA)).1 hk).mono
        fun z hz => ⟨hz.1, fun h1 h2 => hAZ v hv (hz.2 h1 h2)⟩
  have hthin : ∀ C ⊆ (U ∩ φ ⁻¹' {1}) \ Z, IsConnected C →
      ∃ R : Set N, C ⊆ R ∧ R ⊆ {y | 0 < P.height y} ∧ SimplyConnectedSpace R := by
    intro C hC hCc
    set Ω := {y | 0 < P.height y ∧ (∀ j, F.core j y < 0) ∧ F.disc y ≠ 1}
    have hCΩ : C ⊆ Ω := fun y hy => by
      obtain ⟨⟨hyU, hy1⟩, hyZ⟩ := hC hy
      obtain ⟨h0, h⟩ := interior_subset hyU
      have hk : ∀ j, F.core j y < 0 := fun j => not_le.1 fun hj => hyZ (h hy1 (.inl ⟨j, hj⟩))
      exact ⟨h0, hk, fun hd => hyZ (h hy1 (.inr ⟨⟨h0.le, fun j => (hk j).le⟩, hd⟩))⟩
    obtain ⟨x, hx⟩ := hCc.nonempty
    exact ⟨connectedComponentIn Ω x, hCc.2.subset_connectedComponentIn hx hCΩ,
      (connectedComponentIn_subset _ _).trans fun y hy => hy.1,
      F.simplyConnected x (hCΩ hx).1 (hCΩ hx).2.1 (hCΩ hx).2.2⟩
  obtain ⟨G, hG, hGY, hZG⟩ := hφ.exists_disc_superset hm hinc hZc hZp (fun y hy => (hZ1 y hy).2)
    isOpen_interior hZU (fun y hy => (interior_subset hy).1) hthin
  have hZG' := hZG.trans (image_mono ball_subset_closedBall)
  obtain ⟨β, hβ0, hβ1, hβh⟩ := hβ v₀ hv₀
  obtain ⟨α, hα0, hα1, -⟩ := hα v₀ hv₀
  exact he.false_of_disc hT hv₀ (hw v₀ hv₀) (hwv v₀ hv₀) β hβ0 hβ1 hβh α hα0 hα1 hG
    (image_subset_iff.2 fun z hz => (hGY hz).1.le) (fun z hz => hZG' (hΔZ z hz))
    ((hAZ v₀ hv₀).trans hZG')

end Canon.Sutured.Frame

end
