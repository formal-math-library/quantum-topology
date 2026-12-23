import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutNull
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Sides

/-!
# The wall of a disc cut

A disc cut of a side has the disc as a wall with a collar in the side, and what is left off the
open collar is carried to the cut side by stretching it vertically in the meridian chart.

## Main results

* `Canon.Chartwise.IsHandleCut.exists_wall`: the wall and the homeomorphism.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- The inverse of the glue function `exp (-1/x)`, extended by zero at zero. -/
def glueInv (u : ℝ) : ℝ := (-Real.log u)⁻¹

theorem continuousWithinAt_glueInv : ContinuousWithinAt glueInv (Ici 0) 0 := by
  have h : Tendsto glueInv (𝓝[≠] 0) (𝓝 (glueInv 0)) := by
    rw [show glueInv 0 = 0 by simp [glueInv]]
    exact (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero).inv_tendsto_atTop
  exact (continuousWithinAt_compl_self.1 h).continuousWithinAt

theorem continuousOn_glueInv : ContinuousOn glueInv (Icc 0 (2 * Real.exp 1)⁻¹) := fun u hu => by
  rcases hu.1.eq_or_lt with rfl | h
  · exact continuousWithinAt_glueInv.mono Icc_subset_Ici_self
  · have : Real.log u < 0 := Real.log_neg h (hu.2.trans_lt (inv_lt_one_of_one_lt₀ (by
      nlinarith [Real.add_one_le_exp 1])))
    exact ((Real.continuousAt_log h.ne').neg.inv₀ (neg_pos.2 this).ne').continuousWithinAt

theorem glueInv_mem {u : ℝ} (hu : u ∈ Icc 0 (2 * Real.exp 1)⁻¹) : glueInv u ∈ Ico 0 1 := by
  rcases hu.1.eq_or_lt with rfl | h
  · simp [glueInv]
  have h1 : Real.log u < -1 := by
    rw [Real.log_lt_iff_lt_exp h, Real.exp_neg]
    refine hu.2.trans_lt ((inv_lt_inv₀ (by positivity) (Real.exp_pos 1)).2 ?_)
    linarith [Real.exp_pos 1]
  exact ⟨inv_nonneg.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem expNegInvGlue_le_iff {u : ℝ} (hu : u ∈ Icc 0 (2 * Real.exp 1)⁻¹) (x : ℝ) :
    expNegInvGlue x ≤ u ↔ x ≤ glueInv u := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact iff_of_true hu.1 (hx.trans (glueInv_mem hu).1)
  rcases hu.1.eq_or_lt with rfl | h
  · exact iff_of_false (not_le.2 (expNegInvGlue.pos_of_pos hx))
      (by simpa [glueInv] using hx)
  have h1 : 0 < -Real.log u := neg_pos.2 (Real.log_neg h (hu.2.trans_lt
    (inv_lt_one_of_one_lt₀ (by nlinarith [Real.add_one_le_exp 1]))))
  rw [expNegInvGlue, if_neg (not_le.2 hx), ← Real.le_log_iff_exp_le h, glueInv,
    le_inv_comm₀ hx h1, neg_le]

variable {τ : ℝ}

/-- The height from which the model is not negative above a point of the unit disc. -/
def handleHeight (τ : ℝ) (w : ℂ) : ℝ :=
  τ * Real.sqrt (1 - glueInv ((1 - ‖w‖ ^ 2) / (2 * Real.exp 1)))

theorem handleHeight_arg_mem {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (1 - ‖w‖ ^ 2) / (2 * Real.exp 1) ∈ Icc 0 (2 * Real.exp 1)⁻¹ := by
  have := norm_nonneg w
  refine ⟨div_nonneg (by nlinarith) (by positivity), ?_⟩
  rw [inv_eq_one_div]
  gcongr
  nlinarith

theorem handleHeight_mem (hτ : 0 < τ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    handleHeight τ w ∈ Ioc 0 τ := by
  obtain ⟨h0, h1⟩ := glueInv_mem (handleHeight_arg_mem hw)
  refine ⟨mul_pos hτ (Real.sqrt_pos.2 (by linarith)), mul_le_of_le_one_right hτ.le ?_⟩
  exact Real.sqrt_le_one.2 (by linarith)

theorem continuousOn_handleHeight : ContinuousOn (handleHeight τ) (closedBall 0 1) :=
  continuousOn_const.mul ((continuousOn_const.sub (continuousOn_glueInv.comp
    ((continuous_const.sub (continuous_norm.pow 2)).div_const _).continuousOn fun _ hw =>
      handleHeight_arg_mem (mem_closedBall_zero_iff.1 hw))).sqrt)

/-- Over the unit disc the model is not negative from the handle's height on. -/
theorem handleModel_nonneg_iff (hτ : 0 < τ) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) :
    0 ≤ handleModel τ p ↔ handleHeight τ p.1 ≤ |p.2| := by
  have hu := handleHeight_arg_mem hp
  rw [handleModel, sub_nonneg, ← le_div_iff₀' (by positivity), expNegInvGlue_le_iff hu,
    handleHeight]
  set G := glueInv ((1 - ‖p.1‖ ^ 2) / (2 * Real.exp 1))
  have hG := glueInv_mem hu
  rw [← le_div_iff₀' hτ, Real.sqrt_le_left (by positivity), div_pow, div_pow, sq_abs]
  constructor <;> intro <;> linarith

/-- The band of half height `σ` over the unit disc. -/
def band (σ : ℝ) : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc (-σ) σ

/-- The vertical stretch of the heights `[a, σ]` onto `[b, σ]`, read on both signs. -/
def stretch (σ a b z : ℝ) : ℝ :=
  z / |z| * (b + (|z| - a) / (σ - a) * (σ - b))

theorem abs_stretch {σ a b z : ℝ} (ha : 0 < a) (haσ : a < σ) (hb : 0 < b) (hbσ : b < σ)
    (hz : a ≤ |z|) :
    |stretch σ a b z| = b + (|z| - a) / (σ - a) * (σ - b) := by
  have h1 : 0 ≤ (|z| - a) / (σ - a) * (σ - b) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
  rw [stretch, abs_mul, abs_div, abs_abs, div_self (by linarith), one_mul,
    abs_of_pos (by linarith)]

theorem stretch_mem {σ a b z : ℝ} (ha : 0 < a) (haσ : a < σ) (hb : 0 < b) (hbσ : b < σ)
    (hz : |z| ∈ Icc a σ) : |stretch σ a b z| ∈ Icc b σ := by
  rw [abs_stretch ha haσ hb hbσ hz.1]
  have h1 : (|z| - a) / (σ - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hz.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hz.2])⟩
  constructor <;> nlinarith [h1.1, h1.2]

theorem stretch_self_of_abs_eq {σ a b z : ℝ} (haσ : a < σ) (hσ : 0 < σ) (hz : |z| = σ) :
    stretch σ a b z = z := by
  rw [stretch, hz, div_self (show σ - a ≠ 0 by linarith), one_mul, add_sub_cancel,
    div_mul_cancel₀ z hσ.ne']

theorem stretch_stretch {σ a b z : ℝ} (ha : 0 < a) (haσ : a < σ) (hb : 0 < b) (hbσ : b < σ)
    (hz : |z| ∈ Icc a σ) : stretch σ b a (stretch σ a b z) = z := by
  have hm := stretch_mem ha haσ hb hbσ hz
  have h := abs_stretch ha haσ hb hbσ hz.1
  set m := b + (|z| - a) / (σ - a) * (σ - b) with hmd
  have hm0 : 0 < m := h ▸ lt_of_lt_of_le hb hm.1
  rw [show stretch σ b a (stretch σ a b z) = stretch σ a b z / |stretch σ a b z| *
    (a + (|stretch σ a b z| - b) / (σ - b) * (σ - a)) from rfl, h,
    show stretch σ a b z = z / |z| * m from rfl, mul_div_assoc, div_self hm0.ne', mul_one, hmd,
    add_sub_cancel_left, mul_div_assoc, div_self (show σ - b ≠ 0 by linarith), mul_one,
    div_mul_cancel₀ _ (show σ - a ≠ 0 by linarith), add_sub_cancel,
    div_mul_cancel₀ z (show |z| ≠ 0 by linarith [hz.1])]

theorem continuousOn_stretch {σ : ℝ} {a b : ℂ → ℝ} (ha : ContinuousOn a (closedBall 0 1))
    (hb : ContinuousOn b (closedBall 0 1)) (hpos : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < a w ∧ a w < σ) :
    ContinuousOn (fun p : ℂ × ℝ => (p.1, stretch σ (a p.1) (b p.1) p.2))
      {p ∈ band σ | a p.1 ≤ |p.2|} := by
  have hfst : MapsTo Prod.fst {p ∈ band σ | a p.1 ≤ |p.2|} (closedBall (0 : ℂ) 1) :=
    fun p hp => hp.1.1
  have hA := ha.comp continuousOn_fst hfst
  have hB := hb.comp continuousOn_fst hfst
  have habs : ContinuousOn (fun p : ℂ × ℝ => |p.2|) {p ∈ band σ | a p.1 ≤ |p.2|} :=
    continuous_snd.abs.continuousOn
  refine continuousOn_fst.prodMk ((continuousOn_snd.div habs fun p hp => ?_).mul
    (hB.add (((habs.sub hA).div (continuousOn_const.sub hA) fun p hp => ?_).mul
      (continuousOn_const.sub hB))))
  · linarith [(hpos _ hp.1.1).1, hp.2]
  · exact sub_ne_zero.2 (hpos _ hp.1.1).2.ne'

variable {N : Type*} [TopologicalSpace N] [T2Space N] {e : OpenPartialHomeomorph (ℂ × ℝ) N}

open Classical in
/-- A map of part of the band that fixes its two ends, read in the chart and extended by the
identity. -/
theorem exists_chartExtension {σ : ℝ} (hsrc : band σ ⊆ e.source) {Y : Set N} (hY : IsClosed Y)
    (hopen : ∃ O, IsOpen O ∧ O ∩ Y = e '' (closedBall 0 1 ×ˢ Ioo (-σ) σ) ∩ Y)
    {g : ℂ × ℝ → ℂ × ℝ} {S : Set (ℂ × ℝ)} (hS : IsCompact S) (hSb : S ⊆ band σ)
    (hYS : ∀ p ∈ band σ, e p ∈ Y → p ∈ S) (hg : ContinuousOn g S) (hgb : MapsTo g S (band σ))
    (hfix : ∀ p ∈ band σ, |p.2| = σ → g p = p) :
    ∃ G : N → N, ContinuousOn G Y ∧ (∀ p ∈ band σ, G (e p) = e (g p)) ∧
      ∀ x ∉ e '' band σ, G x = x := by
  let G : N → N := fun x => if x ∈ e '' band σ then e (g (e.symm x)) else x
  have hin : ∀ p ∈ band σ, G (e p) = e (g p) := fun p hp => by
    simp only [G, if_pos (mem_image_of_mem e hp), e.left_inv (hsrc hp)]
  refine ⟨G, ?_, hin, fun x hx => if_neg hx⟩
  obtain ⟨O, hO, hOY⟩ := hopen
  refine ((ContinuousOn.union_of_isClosed (s := e '' S) (t := Y \ O) ?_ ?_
    (hS.image_of_continuousOn (e.continuousOn.mono (hSb.trans hsrc))).isClosed
    (hY.sdiff hO))).mono fun x hx => ?_
  · have hsymm : MapsTo e.symm (e '' S) S := by
      rintro _ ⟨p, hp, rfl⟩
      rwa [e.left_inv (hsrc (hSb hp))]
    refine (e.continuousOn.comp (hg.comp (e.continuousOn_symm.mono (by
      rintro _ ⟨p, hp, rfl⟩; exact e.map_source (hsrc (hSb hp)))) hsymm)
      fun x hx => hsrc (hgb (hsymm hx))).congr ?_
    rintro _ ⟨p, hp, rfl⟩
    simp [hin p (hSb hp), e.left_inv (hsrc (hSb hp))]
  · refine continuousOn_id.congr fun x hx => ?_
    by_cases hb : x ∈ e '' band σ
    · obtain ⟨p, hp, rfl⟩ := hb
      have hz : |p.2| = σ := (abs_le.2 hp.2).eq_of_not_lt fun h =>
        hx.2 (hOY.ge ⟨⟨p, ⟨hp.1, abs_lt.1 h⟩, rfl⟩, hx.1⟩).1
      rw [hin p hp, hfix p hp hz]
      rfl
    · exact if_neg hb
  · by_cases hxO : x ∈ O
    · obtain ⟨⟨p, hp, rfl⟩, -⟩ := hOY.le ⟨hxO, hx⟩
      exact .inl ⟨p, hYS p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩ hx, rfl⟩
    · exact .inr ⟨hx, hxO⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h h₁ : N → ℝ} {P : Set N}

omit [T2Space N] in
/-- A band higher than the slab lies in the chart and in a part of the side that is closed and
open in it and contains the centre of the disc. -/
theorem IsHandleCut.exists_band (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hP : IsClosed P) (hPo : ∃ O, IsOpen O ∧ O ∩ {x | 0 ≤ h x} = P) (hdisc : e (0, 0) ∈ P) :
    ∃ σ, τ < σ ∧ band σ ⊆ e.source ∧ ∀ p ∈ band σ, e p ∈ P := by
  have hτ := hc.pos
  have hK : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hKs : closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ e.source := fun p hp => hc.slab_subset
    ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans (by linarith)), hp.2⟩
  obtain ⟨δ, hδ, hδs⟩ := hK.exists_cthickening_subset_open e.open_source hKs
  set σ := τ + δ
  have hσ : band σ ⊆ e.source := fun p hp => by
    let t : ℝ := projIcc (-τ) τ (by linarith) p.2
    have ht : t ∈ Icc (-τ) τ := Subtype.coe_prop _
    have hd : dist p (p.1, t) ≤ δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_le hδ.le (abs_le.2 ?_)
      obtain ⟨h1, h2⟩ := hp.2
      simp only [t, coe_projIcc]
      rcases le_total p.2 τ with h' | h'
      · rw [min_eq_right h']
        rcases le_total (-τ) p.2 with h'' | h''
        · rw [max_eq_right h'']
          constructor <;> linarith
        · rw [max_eq_left h'']
          constructor <;> linarith
      · rw [min_eq_left h', max_eq_right (by linarith)]
        constructor <;> linarith
    exact hδs (mem_cthickening_of_dist_le p (p.1, t) δ _ ⟨hp.1, ht⟩ hd)
  refine ⟨σ, lt_add_of_pos_right τ hδ, hσ, ?_⟩
  obtain ⟨O, hO, hOP⟩ := hPo
  have hcon : IsPreconnected (e '' band σ) :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Icc).image e
      (e.continuousOn.mono hσ)
  have hsub : e '' band σ ⊆ {x | 0 ≤ h x} := by
    rintro _ ⟨p, hp, rfl⟩
    exact (he.nonneg_iff (hσ hp)).2 (mem_closedBall_zero_iff.1 hp.1)
  intro p hp
  by_contra hne
  obtain ⟨x, hx, hxO, hxP⟩ := hcon O Pᶜ hO hP.isOpen_compl
    (fun x hx => (em (x ∈ P)).imp (fun h' => (hOP.ge h').1) id)
    ⟨e (0, 0), mem_image_of_mem e ⟨by simp, by constructor <;> linarith⟩, (hOP.ge hdisc).1⟩
    ⟨e p, mem_image_of_mem e hp, hne⟩
  exact hxP (hOP.le ⟨hxO, hsub hx⟩)

omit [T2Space N] in
/-- An open band over the disc is open in the side. -/
theorem IsMeridianChart.isOpen_preimage_band (he : IsMeridianChart h e) {σ : ℝ}
    (hσ : band σ ⊆ e.source) (hPX : P ⊆ {x | 0 ≤ h x}) {s : ℝ} (hs : s ≤ σ) :
    IsOpen (Subtype.val ⁻¹' (e '' (closedBall 0 1 ×ˢ Ioo (-s) s)) : Set P) := by
  have hsub : univ ×ˢ Ioo (-s) s ∩ e.source ⊆ e.source := inter_subset_right
  convert (e.isOpen_image_of_subset_source
    ((isOpen_univ.prod isOpen_Ioo).inter e.open_source) hsub).preimage
    (continuous_subtype_val (p := (· ∈ P))) using 1
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    exact ⟨p, ⟨⟨trivial, hp.2⟩, hσ ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩⟩, hpx⟩
  · rintro ⟨p, ⟨⟨-, hp⟩, hps⟩, hpx⟩
    exact ⟨p, ⟨mem_closedBall_zero_iff.2 ((he.nonneg_iff hps).1 (hpx ▸ hPX x.2)), hp⟩, hpx⟩

/-- What is left of the part of the side off an open collar of the disc, no higher than the slab,
is homeomorphic to the cut side in it. -/
theorem IsHandleCut.nonempty_homeomorph_diff (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hP : IsClosed P) (hPX : P ⊆ {x | 0 ≤ h x})
    (hPo : ∃ O, IsOpen O ∧ O ∩ {x | 0 ≤ h x} = P) (hdisc : e (0, 0) ∈ P) {a : ℝ} (ha₀ : 0 < a)
    (haτ : a ≤ τ) :
    Nonempty (↥(P \ e '' (closedBall 0 1 ×ˢ Ioo (-a) a)) ≃ₜ ↥({x | 0 ≤ h₁ x} ∩ P)) := by
  classical
  have hτ := hc.pos
  obtain ⟨σ, hτσ, hσ, hX⟩ := hc.exists_band he hP hPo hdisc
  set Y : Set N := P \ e '' (closedBall 0 1 ×ˢ Ioo (-a) a)
  set Q : Set N := {x | 0 ≤ h₁ x} ∩ P
  have hQband : ∀ p ∈ band σ, e p ∈ Q ↔ handleHeight τ p.1 ≤ |p.2| := fun p hp => by
    rw [← handleModel_nonneg_iff hτ (mem_closedBall_zero_iff.1 hp.1)]
    simp only [Q, mem_inter_iff, hX p hp, and_true, mem_ofPred_eq]
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hc.pos_iff_chart _ (hσ hp), eq_comm,
      hc.eq_zero_iff_chart _ (hσ hp), eq_comm]
  have hYband : ∀ p ∈ band σ, e p ∈ Y ↔ a ≤ |p.2| := fun p hp => by
    simp only [Y, Set.mem_sdiff, hX p hp, true_and]
    constructor
    · exact fun h' => not_lt.1 fun hlt => h' ⟨p, ⟨hp.1, abs_lt.1 hlt⟩, rfl⟩
    · rintro h' ⟨r, hr, hrp⟩
      have hrs : r ∈ band σ := ⟨hr.1, by constructor <;> linarith [hr.2.1, hr.2.2]⟩
      rw [e.injOn (hσ hrs) (hσ hp) hrp] at hr
      exact not_lt.2 h' (abs_lt.2 hr.2)
  have hQout : ∀ x ∈ P, x ∉ e '' band σ → x ∈ Q ∧ x ∈ Y := fun x hx hxb => by
    have hns : x ∉ e '' slab τ := fun ⟨p, hp, hpx⟩ => hxb ⟨p, ⟨mem_closedBall_zero_iff.2
      ((he.nonneg_iff (hc.slab_subset hp)).1 (hpx ▸ hPX hx)),
        by constructor <;> linarith [hp.2.1, hp.2.2]⟩, hpx⟩
    refine ⟨⟨?_, hx⟩, hx, fun ⟨p, hp, hpx⟩ => hxb ⟨p, ⟨hp.1, ?_⟩, hpx⟩⟩
    · have hx' : 0 ≤ h x := hPX hx
      show 0 ≤ h₁ x
      rwa [le_iff_lt_or_eq, hc.pos_iff x hns, eq_comm, hc.eq_zero_iff x hns, eq_comm,
        ← le_iff_lt_or_eq]
    · constructor <;> linarith [hp.2.1, hp.2.2]
  have hopenY : ∀ Z : Set N, Z ⊆ P →
      ∃ O, IsOpen O ∧ O ∩ Z = e '' (closedBall 0 1 ×ˢ Ioo (-σ) σ) ∩ Z := fun Z hZ => by
    obtain ⟨O, hO, hOb⟩ := isOpen_induced_iff.1 (he.isOpen_preimage_band hσ hPX (le_refl σ))
    refine ⟨O, hO, Set.ext fun x => and_congr_left fun hxZ => ?_⟩
    exact Set.ext_iff.1 hOb ⟨x, hZ hxZ⟩
  have ha : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < a ∧ a < σ := fun _ _ =>
    ⟨ha₀, by linarith⟩
  have hbb : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < handleHeight τ w ∧ handleHeight τ w < σ := fun w hw =>
    ⟨(handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1,
      (handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).2.trans_lt hτσ⟩
  have hband : IsCompact (band σ) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hcpt : ∀ f : ℂ → ℝ, ContinuousOn f (closedBall 0 1) →
      IsCompact {p ∈ band σ | f p.1 ≤ |p.2|} := fun f ha' =>
    hband.of_isClosed_subset (hband.isClosed.isClosed_le
      (ha'.comp continuousOn_fst fun p hp => hp.1) continuous_snd.abs.continuousOn)
      fun p hp => hp.1
  have hmaps : ∀ a b : ℂ → ℝ, (∀ w ∈ closedBall (0 : ℂ) 1, 0 < a w ∧ a w < σ) →
      (∀ w ∈ closedBall (0 : ℂ) 1, 0 < b w ∧ b w < σ) →
      ∀ p ∈ {p ∈ band σ | a p.1 ≤ |p.2|}, (p.1, stretch σ (a p.1) (b p.1) p.2) ∈ band σ ∧
        b p.1 ≤ |stretch σ (a p.1) (b p.1) p.2| := fun a b hA hB p hp => by
    obtain ⟨h1, h2⟩ := stretch_mem (hA _ hp.1.1).1 (hA _ hp.1.1).2 (hB _ hp.1.1).1 (hB _ hp.1.1).2
      ⟨hp.2, abs_le.2 hp.1.2⟩
    exact ⟨⟨hp.1.1, abs_le.1 h2⟩, h1⟩
  have hYclosed : IsClosed Y := by
    have h' := hP.isClosedEmbedding_subtypeVal.isClosedMap _
      (he.isOpen_preimage_band hσ hPX (show a ≤ σ by linarith)).isClosed_compl
    rwa [← preimage_compl, Subtype.image_preimage_coe, ← Set.sdiff_eq] at h'
  obtain ⟨G, hGc, hGin, hGout⟩ := exists_chartExtension hσ hYclosed (hopenY Y sdiff_subset)
    (g := fun p => (p.1, stretch σ a (handleHeight τ p.1) p.2))
    (hcpt (fun _ => a) continuousOn_const) (fun p hp => hp.1)
    (fun p hp hpY => ⟨hp, (hYband p hp).1 hpY⟩)
    (continuousOn_stretch (σ := σ) (a := fun _ => a) continuousOn_const
      continuousOn_handleHeight ha)
    (fun p hp => (hmaps (fun _ => a) _ ha hbb p hp).1)
    fun p hp hz => Prod.ext rfl (stretch_self_of_abs_eq (ha _ hp.1).2 (by linarith) hz)
  obtain ⟨H, hHc, hHin, hHout⟩ := exists_chartExtension hσ
    ((isClosed_le continuous_const hc.contMDiff.continuous).inter hP : IsClosed Q)
    (hopenY Q inter_subset_right)
    (g := fun p => (p.1, stretch σ (handleHeight τ p.1) a p.2))
    (hcpt _ continuousOn_handleHeight) (fun p hp => hp.1)
    (fun p hp hpQ => ⟨hp, (hQband p hp).1 hpQ⟩)
    (continuousOn_stretch (σ := σ) (b := fun _ => a) continuousOn_handleHeight
      continuousOn_const hbb)
    (fun p hp => (hmaps _ (fun _ => a) hbb ha p hp).1)
    fun p hp hz => Prod.ext rfl (stretch_self_of_abs_eq (hbb _ hp.1).2 (by linarith) hz)
  have hGH : ∀ x ∈ Y, G x ∈ Q ∧ H (G x) = x := fun x hx => by
    by_cases hb : x ∈ e '' band σ
    · obtain ⟨p, hp, rfl⟩ := hb
      have hz := (hYband p hp).1 hx
      obtain ⟨h1, h2⟩ := hmaps (fun _ => a) _ ha hbb p ⟨hp, hz⟩
      rw [hGin p hp, hHin _ h1]
      refine ⟨(hQband _ h1).2 h2, congrArg e (Prod.ext rfl ?_)⟩
      exact stretch_stretch (ha _ hp.1).1 (ha _ hp.1).2 (hbb _ hp.1).1 (hbb _ hp.1).2
        ⟨hz, abs_le.2 hp.2⟩
    · rw [hGout x hb, hHout x hb]
      exact ⟨(hQout x hx.1 hb).1, rfl⟩
  have hHG : ∀ x ∈ Q, H x ∈ Y ∧ G (H x) = x := fun x hx => by
    by_cases hb : x ∈ e '' band σ
    · obtain ⟨p, hp, rfl⟩ := hb
      have hz := (hQband p hp).1 hx
      obtain ⟨h1, h2⟩ := hmaps _ (fun _ => a) hbb ha p ⟨hp, hz⟩
      rw [hHin p hp, hGin _ h1]
      refine ⟨(hYband _ h1).2 h2, congrArg e (Prod.ext rfl ?_)⟩
      exact stretch_stretch (hbb _ hp.1).1 (hbb _ hp.1).2 (ha _ hp.1).1 (ha _ hp.1).2
        ⟨hz, abs_le.2 hp.2⟩
    · rw [hHout x hb, hGout x hb]
      exact ⟨(hQout x hx.2 hb).2, rfl⟩
  exact ⟨
    { toFun := fun x => ⟨G x.1, (hGH _ x.2).1⟩
      invFun := fun x => ⟨H x.1, (hHG _ x.2).1⟩
      left_inv := fun x => Subtype.ext (hGH _ x.2).2
      right_inv := fun x => Subtype.ext (hHG _ x.2).2
      continuous_toFun := (hGc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
      continuous_invFun := (hHc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _ }⟩

/-- A disc cut of a part `P` of a side, closed and open in it, that contains the disc: the disc
is a collared wall of `P` and what is left of `P` off the open collar is homeomorphic to the cut
side in `P`. -/
theorem IsHandleCut.exists_wall (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hP : IsClosed P) (hPX : P ⊆ {x | 0 ≤ h x})
    (hPo : ∃ O, IsOpen O ∧ O ∩ {x | 0 ≤ h x} = P) (hdisc : e (0, 0) ∈ P) :
    ∃ 𝒲 : CollaredWalls Unit P,
      Nonempty (closedBall (0 : ℂ) 1 ≃ₜ 𝒲.wall ()) ∧
      Nonempty (𝒲.core ∅ ≃ₜ ↥({x | 0 ≤ h₁ x} ∩ P)) := by
  classical
  have hτ := hc.pos
  obtain ⟨σ, hτσ, hσ, hX⟩ := hc.exists_band he hP hPo hdisc
  -- the wall and its collar
  have hb0 : ∀ (w : closedBall (0 : ℂ) 1) {z : ℝ}, |z| ≤ σ → ((w : ℂ), z) ∈ band σ :=
    fun w z hz => ⟨w.2, abs_le.1 hz⟩
  have hhalf : ∀ t : Icc (-2 : ℝ) 2, |τ * t / 2| ≤ τ := fun t => by
    rw [abs_div, abs_mul, abs_of_pos hτ, abs_two, div_le_iff₀ two_pos]
    nlinarith [abs_le.2 t.2]
  let F : closedBall (0 : ℂ) 1 × Icc (-2 : ℝ) 2 → P := fun q =>
    ⟨e (q.1, τ * q.2 / 2), hX _ (hb0 q.1 ((hhalf q.2).trans hτσ.le))⟩
  have hFc : Continuous F := Continuous.subtype_mk (e.continuousOn.comp_continuous
    (f := fun q : closedBall (0 : ℂ) 1 × Icc (-2 : ℝ) 2 => ((q.1 : ℂ), τ * (q.2 : ℝ) / 2))
    (by fun_prop) fun q => hσ (hb0 q.1 ((hhalf q.2).trans hτσ.le))) _
  have hFi : Injective F := fun q r hqr => by
    have h' := Prod.ext_iff.1 (e.injOn (hσ (hb0 q.1 ((hhalf q.2).trans hτσ.le)))
      (hσ (hb0 r.1 ((hhalf r.2).trans hτσ.le))) (congrArg Subtype.val hqr))
    have h2 : τ * (q.2 : ℝ) / 2 = τ * r.2 / 2 := h'.2
    exact Prod.ext (Subtype.ext h'.1) (Subtype.ext (mul_left_cancel₀ hτ.ne' (by linarith)))
  let z0 : Icc (-2 : ℝ) 2 := ⟨0, by norm_num⟩
  let D : Set P := range fun w => F (w, z0)
  have hD : IsEmbedding fun w => F (w, z0) := ((hFc.comp (by fun_prop)).isClosedEmbedding
    (hFi.comp (Prod.mk_left_injective z0))).isEmbedding
  have himg : ∀ r ≤ (2 : ℝ), 0 < r → (F ∘ Prod.map hD.toHomeomorph.symm id) ''
      {q | |(q.2 : ℝ)| < r} =
        Subtype.val ⁻¹' (e '' (closedBall 0 1 ×ˢ Ioo (-(τ * r / 2)) (τ * r / 2))) :=
      fun r hr hr0 => by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨((hD.toHomeomorph.symm q.1 : ℂ), τ * q.2 / 2), ⟨Subtype.coe_prop _, abs_lt.1 ?_⟩, rfl⟩
      show |τ * (q.2 : ℝ) / 2| < τ * r / 2
      rw [abs_div, abs_mul, abs_of_pos hτ, abs_two]
      have : |(q.2 : ℝ)| < r := hq
      gcongr
    · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, hwz⟩
      have ht : |2 * z / τ| < r := by
        rw [abs_div, abs_mul, abs_two, abs_of_pos hτ, div_lt_iff₀ hτ]
        linarith [abs_lt.2 hz]
      refine ⟨(hD.toHomeomorph ⟨w, hw⟩, ⟨2 * z / τ, abs_le.1 (ht.le.trans hr)⟩), ht, ?_⟩
      refine Subtype.ext ?_
      show e ((hD.toHomeomorph.symm (hD.toHomeomorph ⟨w, hw⟩) : ℂ), τ * (2 * z / τ) / 2) = x
      rw [hD.toHomeomorph.symm_apply_apply, ← hwz]
      congr 2
      field_simp
  let 𝒲 : CollaredWalls Unit P :=
    { wall := fun _ => D
      collar := fun _ => F ∘ Prod.map hD.toHomeomorph.symm id
      isConnected := fun _ => by
        have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
          Subtype.connectedSpace ⟨nonempty_closedBall.2 zero_le_one,
            (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
        exact isConnected_range hD.continuous
      isClosedEmbedding := fun _ => (hFc.isClosedEmbedding hFi).comp
        (hD.toHomeomorph.symm.prodCongr (Homeomorph.refl _)).isClosedEmbedding
      collar_zero := fun _ x => congrArg Subtype.val (hD.toHomeomorph.apply_symm_apply x)
      isOpen_inside := fun _ => by
        rw [himg 2 le_rfl two_pos]
        exact he.isOpen_preimage_band hσ hPX (by linarith)
      disjoint := fun i j hij => absurd rfl hij
      locallyFinite := locallyFinite_of_finite _ }
  refine ⟨𝒲, ⟨hD.toHomeomorph⟩, ?_⟩
  have hcore : ∀ x : P, x ∈ 𝒲.core ∅ ↔
      (x : N) ∉ e '' (closedBall 0 1 ×ˢ Ioo (-(τ / 2)) (τ / 2)) := fun x => by
    rw [CollaredWalls.mem_core]
    have hs : ∀ i : Unit, 𝒲.slab i =
        Subtype.val ⁻¹' (e '' (closedBall 0 1 ×ˢ Ioo (-(τ / 2)) (τ / 2))) := fun _ => by
      have := himg 1 one_le_two one_pos
      rwa [mul_one] at this
    simp [hs]
  obtain ⟨e'⟩ := hc.nonempty_homeomorph_diff he hP hPX hPo hdisc (half_pos hτ) (by linarith)
  let k : 𝒲.core ∅ ≃ₜ ↥(P \ e '' (closedBall 0 1 ×ˢ Ioo (-(τ / 2)) (τ / 2))) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, (hcore x.1).1 x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, (hcore _).2 x.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨k.trans e'⟩

end Canon.Chartwise
