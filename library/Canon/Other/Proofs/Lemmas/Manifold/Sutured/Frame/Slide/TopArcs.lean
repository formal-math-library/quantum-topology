import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.Bottom

/-!
# The top arcs at a crossed mouth

A square at the mouth of a finger has two rays. An arc of the trace of the sheet that misses the
edge of the piece joins two points of rays at levels. So, if none of the arcs from the top level
reaches the edge or returns to another level, each joins the top points of the two rays of a
square.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.exists_rays`
* `Canon.Sutured.Frame.IsFingerChart.exists_arc_end`
* `Canon.Sutured.Frame.IsFingerChart.exists_top_pairing`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame.IsFingerChart

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ}
  {Lv : Finset ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsFingerChart φ i M Lv e)
include he

omit he in
/-- The points of a ray in the box. -/
theorem ray_mem_fingerBox {v : ℂ} (hv : ‖v‖ = 1) {r x : ℝ} (hr : r ∈ Icc (1 : ℝ) 4)
    (hx : x ∈ Icc (0 : ℝ) 1) : (((r : ℂ) * v, x) : ℂ × ℝ) ∈ fingerBox := by
  refine ⟨?_, abs_le.2 ⟨by linarith [hx.1], hx.2⟩⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr.1), hv, mul_one]
  exact hr.2

/-- A level lies between zero and a half. -/
theorem level_mem_Icc {x : ℝ} (hx : x ∈ Lv) : x ∈ Icc (0 : ℝ) 1 :=
  ⟨(he.levels hx).1.le, (he.levels hx).2.le.trans (by norm_num)⟩

/-- The rays lie in the discs. -/
theorem ray_mem_discSet {v : ℂ} (hv : v ∈ M) {r x : ℝ} (hr : r ∈ Icc (1 : ℝ) 4)
    (hx : x ∈ Icc (0 : ℝ) 1) : e ((r : ℂ) * v, x) ∈ discSet P F.core F.disc := by
  have hn : ‖(r : ℂ) * v‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr.1), he.norm_ray v hv,
      mul_one]
  refine (he.disc_iff _ (ray_mem_fingerBox (he.norm_ray v hv) hr hx) hx.1).2 ⟨hn.symm ▸ hr.1, ?_⟩
  show (r : ℂ) * v / (‖(r : ℂ) * v‖ : ℂ) ∈ M
  rwa [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [hr.1] : r ≠ 0))]

/-- A ray is in the disc of its foot. -/
theorem connectedComponentIn_ray {v : ℂ} (hv : v ∈ M) {r x : ℝ} (hr : r ∈ Icc (1 : ℝ) 4)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (discSet P F.core F.disc) (e ((r : ℂ) * v, x)) =
      connectedComponentIn (discSet P F.core F.disc) (e (v, 0)) := by
  have hK : IsPreconnected ((fun q : ℝ × ℝ => e ((q.1 : ℂ) * v, q.2)) '' Icc 1 4 ×ˢ Icc 0 1) :=
    ((convex_Icc (1 : ℝ) 4).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image _
      (e.continuousOn.comp (by fun_prop) fun q hq =>
        he.box_subset (ray_mem_fingerBox (he.norm_ray v hv) hq.1 hq.2))
  refine connectedComponentIn_eq (hK.subset_connectedComponentIn (mem_image_of_mem _
    (show (r, x) ∈ Icc 1 4 ×ˢ Icc 0 1 from ⟨hr, hx⟩)) ?_ ⟨(1, 0), by norm_num, by simp⟩)
  rintro _ ⟨q, hq, rfl⟩
  exact he.ray_mem_discSet hv hq.1 hq.2

/-- A foot of a ray is on the mouth and on the edge of the core. -/
theorem foot_spec {v : ℂ} (hv : v ∈ M) :
    e (v, 0) ∈ discSet P F.core F.disc ∧ P.height (e (v, 0)) = 0 ∧ F.core i (e (v, 0)) = 0 := by
  have hb : ((v, 0) : ℂ × ℝ) ∈ fingerBox := by simp [fingerBox, he.norm_ray v hv]
  refine ⟨?_, (he.isLevelChart.eq_zero_iff _ (he.box_subset hb)).2 rfl,
    ((he.core_iff _ hb le_rfl).2).2 (he.norm_ray v hv)⟩
  simpa using he.ray_mem_discSet hv (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
    (left_mem_Icc.2 zero_le_one)

/-- The foot of a ray is on no other ray. -/
theorem foot_injOn : InjOn (fun v => e (v, 0)) M := fun u hu v hv h => by
  have := e.injOn (he.box_subset (show ((u, 0) : ℂ × ℝ) ∈ fingerBox by
      simp [fingerBox, he.norm_ray u hu]))
    (he.box_subset (show ((v, 0) : ℂ × ℝ) ∈ fingerBox by simp [fingerBox, he.norm_ray v hv])) h
  exact congrArg Prod.fst this

/-- A point of the discs on the edge of the core and of the piece is the foot of a ray. -/
theorem exists_ray_of_core_eq_zero {y : N} (hy : y ∈ discSet P F.core F.disc)
    (h0 : P.height y = 0) (hk : F.core i y = 0) : ∃ u ∈ M, e (u, 0) = y := by
  obtain ⟨⟨z, x⟩, hp, rfl⟩ := he.mouth_subset y h0 hk.ge
  obtain rfl : x = 0 := (he.isLevelChart.eq_zero_iff _ (he.box_subset hp)).1 h0
  have hn : ‖z‖ = 1 := (he.core_iff _ hp le_rfl).2.1 hk
  have hM := ((he.disc_iff _ hp le_rfl).1 hy).2
  simp only [hn, Complex.ofReal_one, div_one] at hM
  exact ⟨z, hM, rfl⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A square at the mouth has two rays. -/
theorem exists_rays {v : ℂ} (hv : v ∈ M) :
    ∃ w ∈ M, w ≠ v ∧
      (∃ β : Icc (0 : ℝ) 1 ≃ₜ ↥(connectedComponentIn (discSet P F.core F.disc) (e (v, 0)) ∩
          {y | F.core i y = 0}),
        (β ⟨0, by simp⟩ : N) = e (v, 0) ∧ (β ⟨1, by simp⟩ : N) = e (w, 0) ∧
          ∀ t, P.height (β t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∀ u ∈ M, e (u, 0) ∈ connectedComponentIn (discSet P F.core F.disc) (e (v, 0)) →
        u = v ∨ u = w := by
  obtain ⟨hvs, hv0, hvk⟩ := he.foot_spec hv
  set D := connectedComponentIn (discSet P F.core F.disc) (e (v, 0))
  have hD : D ∈ F.discs := mem_image_of_mem _ hvs
  obtain ⟨β₀, hβ⟩ := F.exists_bottom_arc hD (mem_connectedComponentIn hvs) hvk
  let vC : ↥(D ∩ {y | F.core i y = 0}) := ⟨e (v, 0), mem_connectedComponentIn hvs, hvk⟩
  -- the arc, run from the given foot
  obtain ⟨β, hβ0, hβ'⟩ : ∃ β : Icc (0 : ℝ) 1 ≃ₜ ↥(D ∩ {y | F.core i y = 0}),
      β ⟨0, by simp⟩ = vC ∧ ∀ t, P.height (β t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
    rcases (hβ (β₀.symm vC)).1 (by rw [β₀.apply_symm_apply]; exact hv0) with h | h
    · exact ⟨β₀, by rw [← β₀.apply_symm_apply vC]; exact congrArg β₀ (Subtype.ext h.symm), hβ⟩
    · refine ⟨unitInterval.symmHomeomorph.trans β₀, ?_, fun t => ?_⟩
      · rw [← β₀.apply_symm_apply vC, Homeomorph.trans_apply]
        refine congrArg β₀ (Subtype.ext ?_)
        rw [h]
        simp [unitInterval.symmHomeomorph]
      · rw [Homeomorph.trans_apply, hβ]
        show 1 - (t : ℝ) = 0 ∨ 1 - (t : ℝ) = 1 ↔ _
        constructor <;> rintro (h | h) <;> first | (left; linarith) | (right; linarith)
  obtain ⟨w, hw, hwe⟩ := he.exists_ray_of_core_eq_zero
    (F.subset_discSet hD (β ⟨1, by simp⟩).2.1) ((hβ' _).2 (.inr rfl)) (β ⟨1, by simp⟩).2.2
  refine ⟨w, hw, fun h => ?_, ⟨β, congrArg Subtype.val hβ0, hwe.symm, fun t => (hβ' t).1⟩,
    fun u hu huD => ?_⟩
  · subst h
    have := β.injective (hβ0.trans (Subtype.ext hwe : vC = β ⟨1, by simp⟩))
    simp at this
  · obtain ⟨-, hu0, huk⟩ := he.foot_spec hu
    obtain ⟨t, ht⟩ := β.surjective ⟨e (u, 0), huD, huk⟩
    rcases (hβ' t).1 (by rw [ht]; exact hu0) with h | h
    · left
      refine he.foot_injOn hu hv (show e (u, 0) = (vC : N) from ?_)
      rw [← hβ0, show (⟨0, _⟩ : Icc (0 : ℝ) 1) = t from Subtype.ext h.symm, ht]
    · right
      refine he.foot_injOn hu hw (show e (u, 0) = e (w, 0) from ?_)
      rw [hwe, show (⟨1, _⟩ : Icc (0 : ℝ) 1) = t from Subtype.ext h.symm, ht]

omit [SigmaCompactSpace N] in
/-- An arc of the sheet on a square that starts at a level of a ray and misses the edge of the
piece ends at another such point. -/
theorem exists_arc_end (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    {v : ℂ} (hv : v ∈ M) {x₀ : ℝ} (hx₀ : x₀ ∈ Lv)
    (havoid : Disjoint (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e (v, x₀))) P.edge) :
    ∃ u ∈ M, ∃ x₁ ∈ Lv,
      ∃ α : Icc (0 : ℝ) 1 ≃ₜ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, x₀)),
      (α ⟨0, by simp⟩ : N) = e (v, x₀) ∧ (α ⟨1, by simp⟩ : N) = e (u, x₁) ∧
      (∀ t, F.core i (α t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧ e (v, x₀) ≠ e (u, x₁) := by
  set L := discSet P F.core F.disc ∩ φ ⁻¹' {1}
  have hx₀' := he.level_mem_Icc hx₀
  have hpd : e (v, x₀) ∈ discSet P F.core F.disc := by
    simpa using he.ray_mem_discSet hv (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4)) hx₀'
  have hbox : ((v, x₀) : ℂ × ℝ) ∈ fingerBox := by
    simpa using ray_mem_fingerBox (he.norm_ray v hv) (left_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 4))
      hx₀'
  have hp1 : φ (e (v, x₀)) = 1 := (he.sheet_iff _ hbox hx₀'.1).2 hx₀
  have hpk : F.core i (e (v, x₀)) = 0 := (he.core_iff _ hbox hx₀'.1).2.2 (he.norm_ray v hv)
  set A := connectedComponentIn L (e (v, x₀))
  have hAL : A ⊆ L := connectedComponentIn_subset _ _
  have hpA : e (v, x₀) ∈ A := mem_connectedComponentIn ⟨hpd, hp1⟩
  set D := connectedComponentIn (discSet P F.core F.disc) (e (v, x₀))
  have hD : D ∈ F.discs := mem_image_of_mem _ hpd
  have hAD : A ⊆ D := isPreconnected_connectedComponentIn.subset_connectedComponentIn hpA
    (hAL.trans inter_subset_left)
  have hpos : ∀ y ∈ A, 0 < P.height y := fun y hy =>
    (hAL hy).1.1.1.lt_of_ne fun h => disjoint_left.1 havoid hy h.symm
  have hone : OneManifoldBoundary fun y : A => -F.core i y.1 := by
    refine ⟨((F.continuous_core i).comp continuous_subtype_val).neg,
      fun y => neg_nonneg.2 ((hAL y.2).1.1.2 i), fun y hy => ?_, fun y hy => ?_⟩
    · -- inside the piece off the cores
      have hneg : ∀ j, F.core j y.1 < 0 := fun j => by
        rcases eq_or_ne j i with rfl | h
        exacts [neg_pos.1 hy, F.core_neg_of_mem_square hD (mem_connectedComponentIn hpd) hpk
          (hAD y.2) h]
      have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (F.disc z).im :=
        Complex.imCLM.contMDiff.comp F.contMDiff
      let U := interior {z | (∀ j, F.core j z < 0) ∧ 0 < P.height z ∧
        ((φ z).im = 0 → (F.disc z).im = 0 → 0 ≤ P.height z → z ∈ L)}
      have hyU : y.1 ∈ U := mem_interior_iff_mem_nhds.2 <| by
        filter_upwards [F.eventually_mem_discSet_iff (hAL y.2).1,
          eventually_all.2 fun j => (F.continuous_core j).continuousAt.eventually_lt_const (hneg j),
          P.continuous_height.continuousAt.eventually_const_lt (hpos _ y.2),
          (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually_const_lt
            (show (0 : ℝ) < (φ y.1).re by simp [show φ y.1 = 1 from (hAL y.2).2])]
          with z hz hzk hz0 hzre
        exact ⟨hzk, hz0, fun h1 h2 h3 => ⟨hz.2 ⟨h3, fun j hj => absurd hj (hneg j).ne, h2⟩,
          hφ.eq_one_of_im_eq_zero h3 h1 hzre.le⟩⟩
      set C' := {z | z ∈ U ∧ (φ z).im = 0 ∧ (F.disc z).im = 0 ∧ 0 ≤ P.height z}
      have hC'L : C' ⊆ L := fun z hz => (interior_subset hz.1).2.2 hz.2.1 hz.2.2.1 hz.2.2.2
      have hLC' : ∀ z ∈ L, z ∈ U → z ∈ C' := fun z hz hzU =>
        ⟨hzU, by simp [show φ z = 1 from hz.2], by simp [show F.disc z = 1 from hz.1.2], hz.1.1.1⟩
      obtain ⟨g, hgc, hgi, hg0, hgo, -⟩ := (oneManifoldBoundary_pairLevel hφ.contMDiff_im hd
        P.isCompactSide.contMDiff isOpen_interior (C := C') rfl
        (fun z hz => htr z (hC'L hz).1 (hC'L hz).2)
        fun z hz h0 => absurd h0 (interior_subset hz.1).2.1.ne').arc
        ⟨y.1, hLC' _ (hAL y.2) hyU⟩ (hpos _ y.2)
      have hgA : ∀ t ∈ Icc (-1 : ℝ) 1, (g t : N) ∈ A := fun t ht => by
        rw [show A = connectedComponentIn L y.1 from connectedComponentIn_eq y.2]
        exact (isPreconnected_Icc.image _ (continuous_subtype_val.comp_continuousOn hgc))
          |>.subset_connectedComponentIn ⟨0, by norm_num, congrArg Subtype.val hg0⟩
            (image_subset_iff.2 fun s _ => hC'L (g s).2) (mem_image_of_mem _ ht)
      classical
      let G : ℝ → A := fun t => if h : t ∈ Icc (-1 : ℝ) 1 then ⟨g t, hgA t h⟩ else y
      have hG : ∀ t ∈ Icc (-1 : ℝ) 1, (G t : N) = g t := fun t ht => by simp only [G, dif_pos ht]
      obtain ⟨W, hW, hgW⟩ := isOpen_induced_iff.1 hgo
      refine ⟨G, IsInducing.subtypeVal.continuousOn_iff.2
        ((continuous_subtype_val.comp_continuousOn hgc).congr hG),
        fun a ha b hb h => hgi ha hb (Subtype.ext (by rw [← hG a ha, ← hG b hb, h])),
        Subtype.ext ((hG 0 (by norm_num)).trans (congrArg Subtype.val hg0)), ?_, fun t ht => ?_⟩
      · rw [show G '' Ioo (-1) 1 = Subtype.val ⁻¹' (U ∩ W) from ?_]
        · exact (isOpen_interior.inter hW).preimage continuous_subtype_val
        ext z
        constructor
        · rintro ⟨t, ht, rfl⟩
          rw [mem_preimage, hG t (Ioo_subset_Icc_self ht)]
          exact ⟨(g t).2.1, hgW.ge (mem_image_of_mem g ht)⟩
        · rintro ⟨hzU, hzW⟩
          obtain ⟨t, ht, htz⟩ := hgW.le (show (⟨z.1, hLC' _ (hAL z.2) hzU⟩ : C') ∈
            Subtype.val ⁻¹' W from hzW)
          exact ⟨t, ht, Subtype.ext
            ((hG t (Ioo_subset_Icc_self ht)).trans (congrArg Subtype.val htz))⟩
      · rw [hG t (Ioo_subset_Icc_self ht), neg_pos]
        exact (interior_subset (g t).2.1).1 i
    · -- at the core
      have hk : F.core i y.1 = 0 := neg_eq_zero.1 hy
      obtain ⟨⟨z, x⟩, hp, hzy⟩ := he.sections_subset y.1 (hpos _ y.2).le hk.ge (hAL y.2).2
      have hx : 0 < x := (he.isLevelChart.pos_iff _ (he.box_subset hp)).1 (hzy ▸ hpos _ y.2)
      have hxL : x ∈ Lv := (he.sheet_iff _ hp hx.le).1 (hzy ▸ (hAL y.2).2)
      have hn : ‖z‖ = 1 := (he.core_iff _ hp hx.le).2.1 (hzy ▸ hk)
      have hzM : z ∈ M := by
        have := ((he.disc_iff _ hp hx.le).1 (hzy ▸ (hAL y.2).1)).2
        simpa only [hn, Complex.ofReal_one, div_one] using this
      have hxI := he.level_mem_Icc hxL
      have hb : ∀ t ∈ Icc (0 : ℝ) 1, (((1 + t : ℝ) : ℂ) * z, x) ∈ fingerBox := fun t ht =>
        ray_mem_fingerBox hn ⟨by linarith [ht.1], by linarith [ht.2]⟩ hxI
      let f : ℝ → N := fun t => e (((1 + t : ℝ) : ℂ) * z, x)
      have hfc : ContinuousOn f (Icc 0 1) :=
        e.continuousOn.comp (by fun_prop) fun t ht => he.box_subset (hb t ht)
      have hfL : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ L := fun t ht =>
        ⟨he.ray_mem_discSet hzM ⟨by linarith [ht.1], by linarith [ht.2]⟩ hxI,
          (he.sheet_iff _ (hb t ht) hx.le).2 hxL⟩
      have hf0 : f 0 = y.1 := by simp [f, ← hzy]
      have hfA : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ A := fun t ht => by
        rw [show A = connectedComponentIn L y.1 from connectedComponentIn_eq y.2]
        exact (isPreconnected_Icc.image _ hfc).subset_connectedComponentIn
          ⟨0, left_mem_Icc.2 zero_le_one, hf0⟩ (image_subset_iff.2 hfL) (mem_image_of_mem _ ht)
      classical
      let G : ℝ → A := fun t => if h : t ∈ Icc (0 : ℝ) 1 then ⟨f t, hfA t h⟩ else y
      have hG : ∀ t ∈ Icc (0 : ℝ) 1, (G t : N) = f t := fun t ht => by simp only [G, dif_pos ht]
      obtain ⟨δ, hδ, hδM, hδL⟩ : ∃ δ > 0, (∀ u ∈ M, ‖u - z‖ < δ → u = z) ∧
          ∀ r ∈ Lv, |r - x| < δ → r = x := by
        have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ u ∈ M, ‖u - z‖ < δ → u = z :=
          M.eventually_all.2 fun u _ => by
            rcases eq_or_ne u z with rfl | h
            · exact .of_forall fun _ _ => rfl
            · exact (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 h))).mono
                fun δ hδ h' => absurd (h'.trans hδ) (lt_irrefl _)
        have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ r ∈ Lv, |r - x| < δ → r = x :=
          Lv.eventually_all.2 fun r _ => by
            rcases eq_or_ne r x with rfl | h
            · exact .of_forall fun _ _ => rfl
            · exact (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 h))).mono
                fun δ hδ h' => absurd (h'.trans hδ) (lt_irrefl _)
        obtain ⟨δ, h, hδ⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
        exact ⟨δ, hδ, h⟩
      let B : Set (ℂ × ℝ) := e.source ∩ ({p | ‖p.1‖ < 2} ∩ ({p | ‖p.1 - (‖p.1‖ : ℂ) * z‖ < δ} ∩
        ({p | |p.2 - x| < δ} ∩ Prod.snd ⁻¹' Ioo 0 1)))
      have hB : IsOpen B := e.open_source.inter <| by
        refine (isOpen_lt (by fun_prop) continuous_const).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            ((isOpen_lt (by fun_prop) continuous_const).inter ?_))
        exact isOpen_Ioo.preimage continuous_snd
      have hnorm : ∀ t, 0 ≤ t → ‖((1 + t : ℝ) : ℂ) * z‖ = 1 + t := fun t ht => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hn, mul_one]
      refine ⟨G, IsInducing.subtypeVal.continuousOn_iff.2 (hfc.congr hG), fun a ha b hb' h => ?_,
        Subtype.ext ((hG 0 (left_mem_Icc.2 zero_le_one)).trans hf0), ?_, fun t ht => ?_⟩
      · have h' : f a = f b := by rw [← hG a ha, ← hG b hb', h]
        have := congrArg (fun p => ‖p.1‖)
          (e.injOn (he.box_subset (hb a ha)) (he.box_subset (hb b hb')) h')
        simp only [hnorm a ha.1, hnorm b hb'.1] at this
        linarith
      · rw [show G '' Ico 0 1 = Subtype.val ⁻¹' (e '' B) from ?_]
        · exact (e.isOpen_image_of_subset_source hB inter_subset_left).preimage
            continuous_subtype_val
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          rw [mem_preimage, hG t (Ico_subset_Icc_self ht)]
          refine mem_image_of_mem _ ⟨he.box_subset (hb t (Ico_subset_Icc_self ht)), ?_, ?_, ?_,
            hx, (he.levels hxL).2.trans (by norm_num)⟩
          · show ‖((1 + t : ℝ) : ℂ) * z‖ < 2
            rw [hnorm t ht.1]; linarith [ht.2]
          · show ‖((1 + t : ℝ) : ℂ) * z - (‖((1 + t : ℝ) : ℂ) * z‖ : ℂ) * z‖ < δ
            rw [hnorm t ht.1, sub_self, norm_zero]; exact hδ
          · show |x - x| < δ
            simpa using hδ
        · rintro ⟨⟨q, r⟩, ⟨-, hq2, hqz, hrx, hr⟩, hw⟩
          have hbox' : ((q, r) : ℂ × ℝ) ∈ fingerBox :=
            ⟨(show ‖q‖ ≤ 4 by linarith [show ‖q‖ < 2 from hq2]),
              abs_le.2 ⟨by linarith [show (0 : ℝ) < r from hr.1], hr.2.le⟩⟩
          obtain rfl : r = x :=
            hδL r ((he.sheet_iff _ hbox' hr.1.le).1 (hw ▸ (hAL w.2).2)) hrx
          obtain ⟨h1, hM⟩ := (he.disc_iff _ hbox' hr.1.le).1 (hw ▸ (hAL w.2).1)
          have hq0 : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith : ‖q‖ ≠ 0)
          have hqu : q = (‖q‖ : ℂ) * z := by
            have : q / (‖q‖ : ℂ) = z := hδM _ hM (lt_of_le_of_lt ?_ hqz)
            · rwa [div_eq_iff hq0, mul_comm] at this
            · rw [show q - (‖q‖ : ℂ) * z = (‖q‖ : ℂ) * (q / (‖q‖ : ℂ) - z) by
                rw [mul_sub, mul_div_cancel₀ _ hq0], norm_mul, Complex.norm_real, norm_norm]
              exact le_mul_of_one_le_left (norm_nonneg _) h1
          have ht : ‖q‖ - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [show 1 ≤ ‖q‖ from h1],
            by linarith [show ‖q‖ < 2 from hq2]⟩
          refine ⟨‖q‖ - 1, ht, Subtype.ext ((hG _ (Ico_subset_Icc_self ht)).trans ?_)⟩
          rw [← hw]
          show e (((1 + (‖q‖ - 1) : ℝ) : ℂ) * z, _) = _
          rw [add_sub_cancel, ← hqu]
      · rw [hG t (Ioc_subset_Icc_self ht), neg_pos]
        refine lt_of_le_of_ne ((hfL t (Ioc_subset_Icc_self ht)).1.1.2 i) fun h => ?_
        have := (he.core_iff _ (hb t (Ioc_subset_Icc_self ht)) hx.le).2.1 h
        rw [hnorm t ht.1.le] at this
        linarith [ht.1]
  have hLc : IsCompact L :=
    F.isCompact_discSet.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)
  have : CompactSpace A := isCompact_iff_compactSpace.1 (hLc.of_isClosed_subset
    (isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure hpA)
        (closure_minimal hAL hLc.isClosed))) hAL)
  have : PreconnectedSpace A := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  let pA : A := ⟨_, hpA⟩
  rcases hone.arc_or_circle pA with ⟨α, hα⟩ | ⟨-, hpos'⟩
  swap
  · exact absurd (hpos' pA mem_connectedComponent) (by simp [pA, hpk])
  let α' := α.trans ((Homeomorph.setCongr
    (PreconnectedSpace.connectedComponent_eq_univ pA)).trans (Homeomorph.Set.univ A))
  have hα' : ∀ t, F.core i (α' t) = 0 ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := fun t =>
    neg_eq_zero.symm.trans (hα t)
  obtain ⟨γ, hγ0, hγ1, hγk⟩ : ∃ γ : Icc (0 : ℝ) 1 ≃ₜ A, γ ⟨0, by simp⟩ = pA ∧
      F.core i (γ ⟨1, by simp⟩) = 0 ∧ ∀ t, F.core i (γ t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
    rcases (hα' (α'.symm pA)).1 (by rw [α'.apply_symm_apply]; exact hpk) with h | h
    · exact ⟨α', by rw [← α'.apply_symm_apply pA]; exact congrArg α' (Subtype.ext h.symm),
        (hα' _).2 (.inr rfl), fun t => (hα' t).1⟩
    · refine ⟨unitInterval.symmHomeomorph.trans α', ?_, (hα' _).2 ?_, fun t ht => ?_⟩
      · rw [← α'.apply_symm_apply pA, Homeomorph.trans_apply]
        refine congrArg α' (Subtype.ext ?_)
        rw [h]
        simp [unitInterval.symmHomeomorph]
      · simp [unitInterval.symmHomeomorph]
      · rw [Homeomorph.trans_apply, hα'] at ht
        change 1 - (t : ℝ) = 0 ∨ 1 - (t : ℝ) = 1 at ht
        exact ht.symm.imp (fun h => by linarith) fun h => by linarith
  have hq := hAL (γ ⟨1, by simp⟩).2
  obtain ⟨⟨u, x₁⟩, hp, hu⟩ := he.sections_subset _ (hpos _ (γ ⟨1, by simp⟩).2).le hγ1.ge hq.2
  have hx₁ : 0 < x₁ :=
    (he.isLevelChart.pos_iff _ (he.box_subset hp)).1 (hu ▸ hpos _ (γ ⟨1, by simp⟩).2)
  have hn : ‖u‖ = 1 := (he.core_iff _ hp hx₁.le).2.1 (hu ▸ hγ1)
  have huM := ((he.disc_iff _ hp hx₁.le).1 (hu ▸ hq.1)).2
  simp only [hn, Complex.ofReal_one, div_one] at huM
  refine ⟨u, huM, x₁, (he.sheet_iff _ hp hx₁.le).1 (hu ▸ hq.2), γ, congrArg Subtype.val hγ0,
    hu.symm, hγk, fun h => ?_⟩
  have := γ.injective (hγ0.trans (Subtype.ext (h.trans hu) : pA = γ ⟨1, by simp⟩))
  simp at this

/-- If no arc of the sheet from the top level reaches the edge of the piece or returns to another
level, each joins the top points of the two rays of a square. -/
theorem exists_top_pairing (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    {T : ℝ} (hT : T ∈ Lv)
    (hret : ∀ v ∈ M, ∀ u ∈ M, ∀ x ∈ Lv,
      e (u, x) ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) → x = T)
    (havoid : ∀ u ∈ M, Disjoint (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1})
      (e (u, T))) P.edge) {v : ℂ} (hv : v ∈ M) :
    ∃ w ∈ M, w ≠ v ∧
      (∃ β : Icc (0 : ℝ) 1 ≃ₜ ↥(connectedComponentIn (discSet P F.core F.disc) (e (v, 0)) ∩
          {y | F.core i y = 0}),
        (β ⟨0, by simp⟩ : N) = e (v, 0) ∧ (β ⟨1, by simp⟩ : N) = e (w, 0) ∧
          ∀ t, P.height (β t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
      ∃ α : Icc (0 : ℝ) 1 ≃ₜ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)),
        (α ⟨0, by simp⟩ : N) = e (v, T) ∧ (α ⟨1, by simp⟩ : N) = e (w, T) ∧
          ∀ t, F.core i (α t) = 0 → (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  obtain ⟨w, hw, hwv, hβ, hrays⟩ := he.exists_rays hv
  obtain ⟨u, hu, x₁, hx₁, α, h0, h1, hαk, hne⟩ := he.exists_arc_end hφ htr hv hT (havoid v hv)
  have hA : e (u, x₁) ∈
      connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) (e (v, T)) :=
    (congrArg (· ∈ connectedComponentIn _ _) h1).mp (α ⟨1, by simp⟩).2
  obtain rfl : x₁ = T := hret v hv u hu x₁ hx₁ hA
  have hone : (1 : ℝ) ∈ Icc (1 : ℝ) 4 := ⟨le_rfl, by norm_num⟩
  have hray : ∀ u ∈ M, connectedComponentIn (discSet P F.core F.disc) (e (u, x₁)) =
      connectedComponentIn (discSet P F.core F.disc) (e (u, 0)) := fun u hu => by
    simpa using he.connectedComponentIn_ray hu hone (he.level_mem_Icc hT)
  have huD : e (u, 0) ∈ connectedComponentIn (discSet P F.core F.disc) (e (v, 0)) := by
    rw [← hray v hv, connectedComponentIn_eq (connectedComponentIn_mono _ inter_subset_left hA),
      hray u hu]
    exact mem_connectedComponentIn (he.foot_spec hu).1
  obtain rfl : u = w := (hrays u hu huD).resolve_left fun h => hne (by rw [h])
  exact ⟨u, hu, hwv, hβ, α, h0, h1, hαk⟩

end Canon.Sutured.Frame.IsFingerChart

end
