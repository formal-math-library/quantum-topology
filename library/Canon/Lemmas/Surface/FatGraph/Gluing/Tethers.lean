/-
Paths from the regular points of the short sides to the vertices, in the thickening.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Identify
import Canon.Lemmas.Surface.FatGraph.Gluing.RegularPoints
import Canon.Lemmas.Surface.FatGraph.Gluing.VertexCover

/-!
# Tethers

Under an identification of the glued surface with the thickening a regular point of a short side
is the end of the slide of a place of the collar of its vertex; back along the slide and straight
to the root, this is its tether.  A straight segment across a rectangle is the tether of its
start, the edge and the tether of its end backwards, and tethers of tied points differ by the
circle arc between their darts.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.FatMap.Folding.Identification`: an identification by a folded map.
* `Surface.FatGraph.FatMap.Folding.Identification.track`, `tether`: the paths.

## Main results

* `Surface.FatGraph.FatMap.Folding.Identification.exists_toInner`, `sameClass_across`,
  `sameClass_tie`.
-/

noncomputable section

open Set Filter OnePoint unitInterval
open scoped Topology Classical

namespace Surface

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G}

/-- An identification of the glued surface off its punctures with the thickening by the folded
map of a frame and tubes. -/
structure Identification (R : g.Folding) where
  /-- The frame. -/
  frame : R.Frame
  /-- The tubes round the stems. -/
  tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening
  isStemTubes : frame.IsStemTubes tube
  /-- The identification. -/
  map : ↥(R.puncturesᶜ) ≃ₜ G.blowUp.Thickening
  map_eq : ∀ x, (map x : OnePoint G.blowUp.Thickening) = frame.foldMap tube x

namespace Identification

variable {R : g.Folding} (J : R.Identification)

/-! ### Places over the points -/

theorem exists_chief {a : G.Dart × ℝ} (ha : R.IsRegular a) : ∃ U, R.cross.profilePos a.1 U = a.2 ∧
    Contour.Tips.IsChief R.cross a.1 U ∧ U ∈ Ioo (0 : ℝ) 2 := by
  obtain ⟨U, hU, hc⟩ := Contour.Tips.exists_isChief R.wid_pos R.cross a.1 a.2
  refine ⟨U, hU, hc, ?_⟩
  have h2 : R.cross.profilePos a.1 2 = R.wid a.1 := by
    rw [show (2 : ℝ) = 2 * ((1 : ℤ) : ℝ) + 0 by simp,
      R.cross.profilePos_eq ⟨by norm_num, zero_le_one⟩, Contour.cornerShift_zero, add_zero]
    simpa [Contour.arcStart_zero] using Contour.arcStart_add_one (π := G.σ) (ℓ := R.wid) a.1 0
  have h0 : R.cross.profilePos a.1 0 = 0 := by
    rw [show (0 : ℝ) = 2 * ((0 : ℤ) : ℝ) + 0 by simp,
      R.cross.profilePos_eq ⟨by norm_num, zero_le_one⟩, Contour.cornerShift_zero, add_zero]
    simp [Contour.arcStart_zero]
  constructor <;> by_contra hh <;> rw [not_lt] at hh
  · linarith [ha.1.1, R.cross.monotone_profilePos R.wid_pos a.1 hh]
  · linarith [ha.1.2, R.cross.monotone_profilePos R.wid_pos a.1 hh]

/-- The chief point of a regular point on the line round its vertex. -/
def chief {a : G.Dart × ℝ} (ha : R.IsRegular a) : ℝ :=
  (exists_chief ha).choose

theorem chief_spec {a : G.Dart × ℝ} (ha : R.IsRegular a) :
    R.cross.profilePos a.1 (chief ha) = a.2 ∧ Contour.Tips.IsChief R.cross a.1 (chief ha) ∧
      chief ha ∈ Ioo (0 : ℝ) 2 :=
  (exists_chief ha).choose_spec

theorem profile_chief_pos {a : G.Dart × ℝ} (ha : R.IsRegular a) :
    0 < J.frame.crossTips.profile a.1 (chief ha) := by
  refine lt_of_lt_of_le ?_ (J.frame.crossTips.height_le_profile a.1 _)
  rw [(chief_spec ha).1]
  exact lt_of_le_of_ne (R.cross.height_nonneg _ _) (Ne.symm ha.height_ne_zero)

theorem profile_chief_mem {a : G.Dart × ℝ} (ha : R.IsRegular a) :
    J.frame.crossTips.profile a.1 (chief ha) ∈ Ioc 0 J.frame.level :=
  ⟨J.profile_chief_pos ha, (J.frame.cross_profile_lt _ _).le⟩

/-- The place of the collar of the point `(u, s)` above the profile round a vertex. -/
def place (d : G.Dart) (u s : ℝ) (hs : s ∈ Ioc 0 J.frame.level) : G.coverSet d :=
  ⟨(Collar.angle (J.frame.crossTips.profile d) J.frame.level u s, s / J.frame.level),
    mem_coverSet_iff.2 ⟨⟨div_nonneg hs.1.le (J.frame.level_pos d).le,
      (div_le_one (J.frame.level_pos d)).2 hs.2⟩, fun _ => div_pos hs.1 (J.frame.level_pos d)⟩⟩

theorem coe_cover_place (d : G.Dart) (u s : ℝ) (hs : s ∈ Ioc 0 J.frame.level) :
    (↑(G.cover d (J.place d u s hs)) : OnePoint G.blowUp.Thickening) =
      J.frame.vertexVal d u s :=
  coe_cover d _

/-- The place which slides to a regular point. -/
def anchor {a : G.Dart × ℝ} (ha : R.IsRegular a) : G.coverSet a.1 :=
  J.place a.1 (chief ha) (J.frame.crossTips.profile a.1 (chief ha)) (J.profile_chief_mem ha)

/-- A regular point in the surface off the punctures. -/
def _root_.Surface.FatGraph.FatMap.Folding.sidePoint {R : g.Folding} {a : G.Dart × ℝ}
    (ha : R.IsRegular a) : ↥(R.puncturesᶜ) :=
  ⟨R.spot (shortPt a), R.spot_shortPt_notMem ha⟩

/-- Tied regular points are one point of the surface. -/
theorem sidePoint_eq {a b : G.Dart × ℝ} (ha : R.IsRegular a) (hb : R.IsRegular b)
    (h : R.cross.Rel a b) : sidePoint ha = sidePoint hb :=
  Subtype.ext ((R.spot_eq_iff ha.inRect hb.inRect).2
    (.rel _ _ (Glued.short a.1 b.1 a.2 b.2 ha.mem_Icc hb.mem_Icc h)))

theorem vertexLinePt_chief {a : G.Dart × ℝ} (ha : R.IsRegular a) :
    R.vertexLinePt a.1 (chief ha) 0 = R.spot (shortPt a) := by
  refine R.vertexLinePt_zero a.1 _ ?_
  rw [(chief_spec ha).1]
  have := exists_liesAt (π := G.σ) (ℓ := R.wid) a.1 0 (t := a.2) (by simpa using ha.mem_Icc)
  simpa [Contour.arcStart_zero] using this

theorem slide_anchor {a : G.Dart × ℝ} (ha : R.IsRegular a) :
    ArcCollapse.slide J.tube 1 (↑(G.cover a.1 (J.anchor ha)) : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube (sidePoint ha).1 := by
  show _ = J.frame.foldMap J.tube (R.spot (shortPt a))
  rw [anchor, coe_cover_place, ← vertexLinePt_chief ha,
    Frame.foldMap_vertexLinePt J.isStemTubes a.1 (chief ha) ⟨le_rfl, zero_le_one⟩, Frame.vertexLift,
    zero_mul, add_zero]

/-- The middle of a rectangle in the surface off the punctures. -/
def _root_.Surface.FatGraph.FatMap.Folding.centre (R : g.Folding) (e : G.Dart) :
    ↥(R.puncturesᶜ) :=
  ⟨R.spot (e, R.len e / 2, R.wid e / 2), R.spot_inner_notMem
    ⟨half_pos (R.len_pos e), half_lt_self (R.len_pos e)⟩
    ⟨half_pos (R.wid_pos e), half_lt_self (R.wid_pos e)⟩⟩

theorem slide_mid (e : G.Dart) :
    ArcCollapse.slide J.tube 1 (↑(G.cover e (midPt e)) : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube (R.centre e).1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp : R.spot (e, R.len e / 2, R.wid e / 2) = R.vertexLinePt e 1 1 := by
    have := R.vertexLinePt_eq (d := e) (k := 0) (v := 1) ⟨by norm_num, le_rfl⟩ h1
    simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
    rw [this]
    simp [vertexPlace, cornerPt, Contour.foldPt_side (R.cross.collapse_mem e) le_rfl]
  show _ = J.frame.foldMap J.tube (R.spot (e, R.len e / 2, R.wid e / 2))
  rw [hp, Frame.foldMap_vertexLinePt J.isStemTubes e 1 h1, coe_cover, Frame.vertexLift,
    one_mul, add_sub_cancel, J.frame.vertexVal_top]
  rfl

/-- The ray of the line round the vertex from a regular point to the middle, in the rectangle. -/
theorem exists_ray {a : G.Dart × ℝ} (ha : R.IsRegular a) : ∃ p : I → ℝ × ℝ, Continuous p ∧
    p 0 = (0, a.2) ∧ p 1 = (R.len a.1 / 2, R.wid a.1 / 2) ∧
    (∀ t : I, p t ∈ R.chamber a.1 {(0, a.2)}) ∧
    ∀ t : I, R.spot (a.1, (p t).1, (p t).2) =
      R.vertexLinePt a.1 ((1 - (t : ℝ)) * chief ha + t) t := by
  obtain ⟨hpos, -, h0, h2⟩ := chief_spec ha
  set U := chief ha
  set e := a.1
  -- the ray in coordinates, from one of the two corners
  rcases le_or_gt U 1 with hU | hU
  · have hu : ∀ t : I, (1 - (t : ℝ)) * U + t ∈ Ioc (0 : ℝ) 1 := fun t =>
      ⟨by rcases t.2.1.eq_or_lt with h | h
          · simp only [← h]; linarith
          · nlinarith [t.2.2], by nlinarith [t.2.2]⟩
    set f : I → ℝ × ℝ := fun t =>
      Contour.foldPt (R.cross.collapse e) ((1 - (t : ℝ)) * U + t) t
    have hf : ∀ t : I, f t ∈ Contour.triangle := fun t =>
      Contour.foldPt_mem (R.cross.collapse_mem e) (Ioc_subset_Icc_self (hu t)) t.2
    refine ⟨fun t => (R.len e / 2 * (f t).2, R.wid e / 2 * (f t).1), ?_, ?_, ?_, fun t => ?_,
      fun t => ?_⟩
    · simp only [f, Contour.foldPt, Contour.foldRow]
      fun_prop
    · have := R.cross.profilePos_eq (d := e) (k := 0) (v := U) ⟨by linarith, hU⟩
      simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply,
        Contour.arcStart_zero, hpos, Contour.cornerShift] at this
      rw [Contour.ramp_of_le (R.cross.collapse_lt_one e)
        (show -U ≤ R.cross.collapse e by linarith [(R.cross.collapse_mem e).1]), mul_zero,
        sub_zero] at this
      simp [f, Contour.foldPt_bottom, this]
    · simp [f, Contour.foldPt_side (R.cross.collapse_mem e)]
    · obtain ⟨hb, hba, ha1⟩ := hf t
      rcases t.2.1.eq_or_lt with h | h
      · refine .inr ⟨?_, .inl ⟨?_, ?_⟩⟩ <;>
          have ht : t = 0 := Subtype.ext h.symm <;> subst ht
        all_goals
          have := R.cross.profilePos_eq (d := e) (k := 0) (v := U) ⟨by linarith, hU⟩
          simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply,
            Contour.arcStart_zero, hpos, Contour.cornerShift] at this
          rw [Contour.ramp_of_le (R.cross.collapse_lt_one e)
            (show -U ≤ R.cross.collapse e by linarith [(R.cross.collapse_mem e).1]), mul_zero,
            sub_zero] at this
        · simp [f, Contour.foldPt_bottom, this]
        · simp [f, Contour.foldPt_bottom]
        · simpa [f, Contour.foldPt_bottom, ← this] using ha
      · have hb0 : 0 < (f t).2 := mul_pos h (hu t).1
        have := R.len_pos e
        have := R.wid_pos e
        exact .inl ⟨⟨mul_pos (by linarith) hb0, by nlinarith⟩,
          ⟨mul_pos (by linarith) (hb0.trans_le hba), by nlinarith⟩⟩
    · have hv : (1 - (t : ℝ)) * U + t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(hu t).1], (hu t).2⟩
      have := R.vertexLinePt_eq (d := e) (k := 0) hv t.2
      simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
      rw [this]
      simp [vertexPlace, cornerPt, (hu t).1.le, abs_of_pos (hu t).1, f]
  · have hu : ∀ t : I, 2 - ((1 - (t : ℝ)) * U + t) ∈ Ioc (0 : ℝ) 1 := fun t =>
      ⟨by rcases t.2.1.eq_or_lt with h | h
          · simp only [← h]; linarith
          · nlinarith [t.2.2], by nlinarith [t.2.2]⟩
    set c := R.cross.collapse (G.σ e)
    set f : I → ℝ × ℝ := fun t => Contour.foldPt c (2 - ((1 - (t : ℝ)) * U + t)) t
    have hf : ∀ t : I, f t ∈ Contour.triangle := fun t =>
      Contour.foldPt_mem (R.cross.collapse_mem (G.σ e)) (Ioc_subset_Icc_self (hu t)) t.2
    have hbot : R.wid e - R.wid e / 2 * Contour.ramp c (2 - U) = a.2 := by
      have := R.cross.profilePos_eq (d := e) (k := 1) (v := U - 2) ⟨by linarith, by linarith⟩
      rw [show 2 * ((1 : ℤ) : ℝ) + (U - 2) = U by simp, hpos, zpow_one, Contour.cornerShift,
        Contour.ramp_of_le (R.cross.collapse_lt_one _)
          (show U - 2 ≤ R.cross.collapse (G.σ e) by linarith [(R.cross.collapse_mem (G.σ e)).1]),
        show Contour.arcStart G.σ R.wid e 1 = R.wid e by
          simpa [Contour.arcStart_zero] using
            Contour.arcStart_add_one (π := G.σ) (ℓ := R.wid) e 0,
        show G.σ⁻¹ (G.σ e) = e from G.σ.symm_apply_apply e, neg_sub, mul_zero, zero_sub,
        ← sub_eq_add_neg] at this
      exact this.symm
    refine ⟨fun t => (R.len e / 2 * (f t).2, R.wid e - R.wid e / 2 * (f t).1), ?_, ?_, ?_,
      fun t => ?_, fun t => ?_⟩
    · simp only [f, Contour.foldPt, Contour.foldRow]
      fun_prop
    · simp [f, Contour.foldPt_bottom, hbot]
    · simp [f, Contour.foldPt_side (R.cross.collapse_mem (G.σ e)), c,
        show (2 : ℝ) - 1 = 1 by norm_num]
      ring
    · obtain ⟨hb, hba, ha1⟩ := hf t
      rcases t.2.1.eq_or_lt with h | h
      · obtain rfl : t = 0 := Subtype.ext h.symm
        exact .inr ⟨by simp [f, Contour.foldPt_bottom, hbot],
          .inl ⟨by simp [f, Contour.foldPt_bottom],
            by simpa [f, Contour.foldPt_bottom, hbot] using ha⟩⟩
      · have hb0 : 0 < (f t).2 := mul_pos h (hu t).1
        have := R.len_pos e
        have := R.wid_pos e
        exact .inl ⟨⟨mul_pos (by linarith) hb0, by nlinarith⟩,
          ⟨by nlinarith, by nlinarith⟩⟩
    · have hv : (1 - (t : ℝ)) * U + t - 2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [(hu t).2], by linarith [(hu t).1]⟩
      have := R.vertexLinePt_eq (d := e) (k := 1) hv t.2
      rw [show 2 * ((1 : ℤ) : ℝ) + ((1 - (t : ℝ)) * U + t - 2) = (1 - t) * U + t by simp,
        zpow_one] at this
      rw [this, ← R.spot_turn (R.vertexPlace_mem _ hv t.2)]
      simp [vertexPlace, cornerPt, turnPt, R.isLength_len.2, R.isLength_wid.2, G.τ_τ, backDart_σ,
        not_le.2 (show (1 - (t : ℝ)) * U + t - 2 < 0 by linarith [(hu t).1]), f, c,
        abs_of_neg (show (1 - (t : ℝ)) * U + t - 2 < 0 by linarith [(hu t).1]), neg_sub]

/-! ### The slide -/

/-- The points which the slide does not take to infinity. -/
def slideDomain : Set G.blowUp.Thickening :=
  {w | ArcCollapse.slide J.tube 1 (↑w : OnePoint G.blowUp.Thickening) ≠ ∞}

theorem slide_ne_infty (t : I) (w : J.slideDomain) :
    ArcCollapse.slide J.tube t (↑(w : G.blowUp.Thickening) : OnePoint G.blowUp.Thickening) ≠ ∞ := by
  rcases t.2.2.eq_or_lt with h | h
  · rw [h]
    exact w.2
  · intro e
    have h0 : ArcCollapse.slide J.tube (t : ℝ) (∞ : OnePoint G.blowUp.Thickening) = ∞ :=
      ArcCollapse.slide_of_notMem (fun i ⟨p, hp, h⟩ =>
        hp.2.1.ne' (J.isStemTubes.eq_infty i p (ArcCollapse.inner_subset_box hp) h)) _
    exact coe_ne_infty _ (J.isStemTubes.isTubes.slide_inj ⟨t.2.1, h⟩ (e.trans h0.symm))

/-- The slide in the thickening. -/
def slideFun (q : I × J.slideDomain) : G.blowUp.Thickening :=
  (ne_infty_iff_exists.1 (J.slide_ne_infty q.1 q.2)).choose

theorem coe_slideFun (q : I × J.slideDomain) :
    (↑(J.slideFun q) : OnePoint G.blowUp.Thickening) =
      ArcCollapse.slide J.tube q.1 ↑(q.2 : G.blowUp.Thickening) :=
  (ne_infty_iff_exists.1 (J.slide_ne_infty q.1 q.2)).choose_spec

theorem mem_slideDomain {a : G.blowUp.Thickening} {x : ↥(R.puncturesᶜ)}
    (h : ArcCollapse.slide J.tube 1 (↑a : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube x) : a ∈ J.slideDomain := by
  show _ ≠ ∞
  rw [h, ← J.map_eq]
  exact coe_ne_infty _

variable [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening]

theorem continuous_slideFun : Continuous J.slideFun := by
  refine (isOpenEmbedding_coe (X := G.blowUp.Thickening)).isInducing.continuous_iff.2 ?_
  exact ((J.isStemTubes.isTubes.continuous_slide).comp (continuous_fst.prodMk
    (continuous_coe.comp (continuous_subtype_val.comp continuous_snd)))).congr
      fun q => (J.coe_slideFun q).symm

/-- The end of the slide. -/
def slideEnd : C(J.slideDomain, G.blowUp.Thickening) :=
  ⟨fun w => J.slideFun (1, w), J.continuous_slideFun.comp (continuous_const.prodMk continuous_id)⟩

/-- The slide as a homotopy. -/
def slideHomotopy : ContinuousMap.Homotopy
    (⟨Subtype.val, continuous_subtype_val⟩ : C(J.slideDomain, G.blowUp.Thickening)) J.slideEnd where
  toFun := J.slideFun
  continuous_toFun := J.continuous_slideFun
  map_zero_left w := OnePoint.coe_injective (by
    rw [coe_slideFun]
    exact J.isStemTubes.isTubes.slide_zero _)
  map_one_left _ := rfl

theorem slideEnd_eq {w : J.slideDomain} {x : ↥(R.puncturesᶜ)}
    (h : ArcCollapse.slide J.tube 1 (↑(w : G.blowUp.Thickening) : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube x) : J.slideEnd w = J.map x :=
  OnePoint.coe_injective ((J.coe_slideFun (1, w)).trans (h.trans (J.map_eq x).symm))

/-- The track of the slide to the image of a point of the surface. -/
def track {a : G.blowUp.Thickening} {x : ↥(R.puncturesᶜ)}
    (h : ArcCollapse.slide J.tube 1 (↑a : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube x) : Path a (J.map x) :=
  (J.slideHomotopy.evalAt ⟨a, J.mem_slideDomain h⟩).cast rfl
    (J.slideEnd_eq (w := ⟨a, J.mem_slideDomain h⟩) h).symm

/-- A curve and the curve to which it slides differ by the tracks of their ends. -/
theorem sameClass_slide {a b : G.blowUp.Thickening} (γ : Path a b) {x y : ↥(R.puncturesᶜ)}
    (γ' : Path x y)
    (h : ∀ t, ArcCollapse.slide J.tube 1 (↑(γ t) : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube (γ' t))
    (ha : ArcCollapse.slide J.tube 1 (↑a : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube x)
    (hb : ArcCollapse.slide J.tube 1 (↑b : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube y) :
    ((J.track ha).trans (γ'.map J.map.continuous)).SameClass (γ.trans (J.track hb)) := by
  let p : Path (⟨a, J.mem_slideDomain ha⟩ : J.slideDomain) ⟨b, J.mem_slideDomain hb⟩ :=
    { toFun := fun t => ⟨γ t, J.mem_slideDomain (h t)⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  refine ((Path.sameClass_cast _ _ _).comp (Path.sameClass_of_forall fun t =>
      ((J.slideEnd_eq (w := p t) (h t)).symm : J.map (γ' t) = _))).trans
    ((Path.sameClass_of_homotopic (homotopic_trans_evalAt J.slideHomotopy p)).symm.trans
      ((Path.sameClass_of_forall fun t => rfl).comp (Path.sameClass_cast _ _ _).symm))

/-! ### Tethers -/

/-- The tether of a regular point: back along the slide and straight to the root. -/
def tether {a : G.Dart × ℝ} (ha : R.IsRegular a) :
    Path (J.map (sidePoint ha)) (G.cover a.1 (rootPt a.1 0)) :=
  (J.track (J.slide_anchor ha)).symm.trans (coverPath (J.anchor ha) (rootPt a.1 0))

/-- From the root along the half edge and the slide to the middle of the rectangle. -/
def toCentre (e : G.Dart) : Path (G.cover e (rootPt e 0)) (J.map (R.centre e)) :=
  (halfEdge e).trans (J.track (J.slide_mid e))

/-- A path in a chamber from a regular point to the middle is its tether and the half edge. -/
theorem sameClass_toCentre {a : G.Dart × ℝ} (ha : R.IsRegular a)
    {p q : R.chamber a.1 {(0, a.2)}} (hp : p.1 = (0, a.2))
    (hq : q.1 = (R.len a.1 / 2, R.wid a.1 / 2)) (γ : Path p q) :
    ((γ.map (R.chamberMap a.1 _).continuous).map J.map.continuous).SameClass
      ((J.tether ha).trans (J.toCentre a.1)) := by
  obtain ⟨r, hr, hr0, hr1, hmem, hspot⟩ := exists_ray ha
  set U := chief ha with hUdef
  set F := J.frame
  set δ := F.crossTips.profile a.1
  let ω : Path p q :=
    { toFun := fun t => ⟨r t, hmem t⟩
      continuous_toFun := hr.subtype_mk _
      source' := Subtype.ext (hr0.trans hp.symm)
      target' := Subtype.ext (hr1.trans hq.symm) }
  refine (((R.sameClass_chamber a.1 (Set.injOn_singleton _ _) γ ω (fun _ => rfl)
    (δ' := ω.map (R.chamberMap a.1 _).continuous) fun _ => rfl)).image
      (⟨J.map, J.map.continuous⟩ : C(↥(R.puncturesᶜ), G.blowUp.Thickening))).trans ?_
  -- the ray slides from the segment above the profile
  have hs : ∀ t : I, δ ((1 - (t : ℝ)) * U + t) + t * (F.level - δ ((1 - (t : ℝ)) * U + t)) ∈
      Ioc 0 F.level := fun t => by
    obtain ⟨h1, h2⟩ := Frame.lerp_mem (F.cross_profile_lt a.1 ((1 - (t : ℝ)) * U + t)).le t.2
    refine ⟨?_, h2⟩
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h, zero_mul, add_zero, sub_zero, one_mul, add_zero]
      exact J.profile_chief_pos ha
    · linarith [mul_pos h (sub_pos.2 (F.cross_profile_lt a.1 ((1 - (t : ℝ)) * U + t))),
        (F.isHeight_cross a.1).nonneg ((1 - (t : ℝ)) * U + t)]
  have hσc : Continuous fun t : I => δ ((1 - (t : ℝ)) * U + t) +
      t * (F.level - δ ((1 - (t : ℝ)) * U + t)) := by
    have := (F.isHeight_cross a.1).continuous
    fun_prop
  let lift : Path (J.anchor ha) (midPt a.1) :=
    { toFun := fun t => J.place a.1 ((1 - (t : ℝ)) * U + t) _ (hs t)
      continuous_toFun := ((((F.isHeight_cross a.1).continuousOn_angle
        (F.cross_profile_lt a.1)).comp_continuous
          ((by fun_prop : Continuous fun t : I => (1 - (t : ℝ)) * U + t).prodMk hσc)
            fun t => (hs t).1.ne').prodMk (hσc.div_const _)).subtype_mk _
      source' := Subtype.ext (by simp [anchor, place, δ, F, U])
      target' := Subtype.ext (by
        simp [place, midPt, (F.isHeight_cross a.1).angle_top (F.cross_profile_lt a.1),
          (F.level_pos a.1).ne', F, δ]) }
  let ray : Path (sidePoint ha) (R.centre a.1) := (ω.map (R.chamberMap a.1 _).continuous).cast
    (Subtype.ext (show R.spot (shortPt a) = R.spot (a.1, p.1.1, p.1.2) by rw [hp]; rfl))
    (Subtype.ext (show _ = R.spot (a.1, q.1.1, q.1.2) by rw [hq]; rfl))
  have hsq := J.sameClass_slide (lift.map (G.cover a.1).continuous) ray
    (fun t => by
      show ArcCollapse.slide J.tube 1 (↑(G.cover a.1 (lift t)) : OnePoint _) =
        F.foldMap J.tube (R.spot (a.1, (r t).1, (r t).2))
      rw [hspot t, Frame.foldMap_vertexLinePt J.isStemTubes a.1 _ t.2]
      exact congrArg _ (J.coe_cover_place a.1 _ _ (hs t))) (J.slide_anchor ha) (J.slide_mid a.1)
  have h1 : (lift.map (G.cover a.1).continuous).SameClass
      ((coverPath (J.anchor ha) (rootPt a.1 0)).trans (halfEdge a.1)) :=
    (sameClass_coverPath lift fun _ => rfl).trans (coverPath_trans _ _ _).symm
  set T := J.track (J.slide_anchor ha)
  set M := J.track (J.slide_mid a.1)
  rw [tether, toCentre]
  refine Path.SameClass.trans ?_ (((Path.SameClass.refl T.symm).comp
    (hsq.trans ((h1.comp (Path.SameClass.refl M)).trans (Path.sameClass_assoc _ _ _)))).trans
      (Path.sameClass_assoc _ _ _).symm)
  refine Path.SameClass.trans ?_ (Path.sameClass_assoc _ _ _)
  have hray : ((ω.map (R.chamberMap a.1 _).continuous).map J.map.continuous).SameClass
      (ray.map J.map.continuous) := Path.sameClass_of_forall fun _ => rfl
  exact (hray.trans (Path.sameClass_refl_trans _).symm).trans
    ((Path.sameClass_symm_trans T).symm.comp (Path.SameClass.refl _))

theorem track_congr {a a' : G.blowUp.Thickening} {x x' : ↥(R.puncturesᶜ)}
    {h : ArcCollapse.slide J.tube 1 (↑a : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube x}
    {h' : ArcCollapse.slide J.tube 1 (↑a' : OnePoint G.blowUp.Thickening) =
      J.frame.foldMap J.tube x'} (ha : a = a') (hx : x = x') :
    (J.track h).SameClass (J.track h') := by
  subst ha hx
  exact Path.SameClass.refl _

/-- From the root to an inner point, for all regular starts at once. -/
theorem exists_toInner {e : G.Dart} {q : ℝ × ℝ} (h1 : q.1 ∈ Ioo 0 (R.len e))
    (h2 : q.2 ∈ Ioo 0 (R.wid e)) :
    ∃ π : Path (G.cover e (rootPt e 0))
        (J.map ⟨R.spot (e, q.1, q.2), R.spot_inner_notMem h1 h2⟩),
      ∀ (y : ℝ) (ha : R.IsRegular (e, y)) (p r : R.chamber e {(0, y)}), p.1 = (0, y) → r.1 = q →
        ∀ γ : Path p r, ((γ.map (R.chamberMap e _).continuous).map J.map.continuous).SameClass
          ((J.tether ha).trans π) := by
  have hl := R.len_pos e
  have hw := R.wid_pos e
  have hin : ∀ {S : Set (ℝ × ℝ)}, (R.len e / 2, R.wid e / 2) ∈ R.chamber e S ∧ q ∈ R.chamber e S :=
    ⟨.inl ⟨⟨half_pos hl, half_lt_self hl⟩, ⟨half_pos hw, half_lt_self hw⟩⟩, .inl ⟨h1, h2⟩⟩
  let η := chamberSegment (R := R) (e := e) (S := ∅) (injOn_empty _) ⟨_, hin.1⟩ ⟨_, hin.2⟩
  refine ⟨(J.toCentre e).trans ((η.map (R.chamberMap e ∅).continuous).map J.map.continuous),
    fun y ha p r hp hr γ => ?_⟩
  have hS := Set.injOn_singleton Prod.fst ((0 : ℝ), y)
  let r' : R.chamber e {(0, y)} := ⟨_, hin.2⟩
  obtain rfl : r = r' := Subtype.ext hr
  let c : R.chamber e {(0, y)} := ⟨_, hin.1⟩
  let γ₁ := chamberSegment (R := R) hS p c
  let γ₂ := chamberSegment (R := R) hS c r'
  refine ((R.sameClass_chamber e hS γ (γ₁.trans γ₂) (fun _ => rfl)
    (δ' := (γ₁.trans γ₂).map (R.chamberMap e _).continuous) fun _ => rfl).image
      (⟨J.map, J.map.continuous⟩ : C(↥(R.puncturesᶜ), G.blowUp.Thickening))).trans ?_
  refine Path.SameClass.trans (Path.sameClass_of_forall
    (q := ((γ₁.map (R.chamberMap e _).continuous).map J.map.continuous).trans
      ((γ₂.map (R.chamberMap e _).continuous).map J.map.continuous))
    fun t => (trans_factor (fun z => J.map (R.chamberMap e _ z)) (p := γ₁) (q := γ₂)
      (fun _ => rfl) (fun _ => rfl) t).symm) ?_
  exact ((J.sameClass_toCentre ha hp rfl γ₁).comp
    (Path.sameClass_of_forall fun _ => rfl)).trans (Path.sameClass_assoc _ _ _)

/-- An edge from root to root. -/
def edgePath (e : G.Dart) : Path (G.cover e (rootPt e 0)) (G.cover (G.τ e) (rootPt (G.τ e) 0)) :=
  (halfEdge e).trans ((halfEdge (G.τ e)).symm.cast (cover_midPt_τ e).symm rfl)

/-- A path across a chamber is the tether, the edge and the other tether backwards. -/
theorem sameClass_across {e : G.Dart} {y y' : ℝ} (ha : R.IsRegular (e, y))
    (hb : R.IsRegular (G.τ e, y')) {p q : R.chamber e {(0, y), (R.len e, R.wid e - y')}}
    (hp : p.1 = (0, y)) (hq : q.1 = (R.len e, R.wid e - y')) (γ : Path p q) :
    ((γ.map (R.chamberMap e _).continuous).map J.map.continuous).SameClass
      (((J.tether ha).trans (edgePath e)).trans (J.tether hb).symm) := by
  have hl := R.len_pos e
  have hw := R.wid_pos e
  have hl' := R.len_pos (G.τ e)
  have hw' := R.wid_pos (G.τ e)
  have hS : InjOn Prod.fst ({(0, y), (R.len e, R.wid e - y')} : Set (ℝ × ℝ)) := by
    rintro u (rfl | rfl) v (rfl | rfl) h <;> first | rfl | (simp only at h; linarith)
  let c : R.chamber e {(0, y), (R.len e, R.wid e - y')} :=
    ⟨(R.len e / 2, R.wid e / 2), .inl ⟨⟨half_pos hl, half_lt_self hl⟩,
      ⟨half_pos hw, half_lt_self hw⟩⟩⟩
  let γ₁ := chamberSegment (R := R) hS p c
  let γ₂ := chamberSegment (R := R) hS c q
  refine ((R.sameClass_chamber e hS γ (γ₁.trans γ₂) (fun _ => rfl)
    (δ' := (γ₁.trans γ₂).map (R.chamberMap e _).continuous) fun _ => rfl).image
      (⟨J.map, J.map.continuous⟩ : C(↥(R.puncturesᶜ), G.blowUp.Thickening))).trans ?_
  refine Path.SameClass.trans (Path.sameClass_of_forall
    (q := ((γ₁.map (R.chamberMap e _).continuous).map J.map.continuous).trans
      ((γ₂.map (R.chamberMap e _).continuous).map J.map.continuous))
    fun t => (trans_factor (fun z => J.map (R.chamberMap e _ z)) (p := γ₁) (q := γ₂)
      (fun _ => rfl) (fun _ => rfl) t).symm) ?_
  -- the first half
  let pa : R.chamber e {(0, y)} := ⟨(0, y), .inr ⟨rfl, .inl ⟨rfl, ha⟩⟩⟩
  let ca : R.chamber e {(0, y)} := ⟨(R.len e / 2, R.wid e / 2),
      .inl ⟨⟨half_pos hl, half_lt_self hl⟩,
    ⟨half_pos hw, half_lt_self hw⟩⟩⟩
  let α := chamberSegment (R := R) (Set.injOn_singleton _ _) pa ca
  have e1 : ((γ₁.map (R.chamberMap e _).continuous).map J.map.continuous).SameClass
      ((J.tether ha).trans (J.toCentre e)) := by
    refine (Path.sameClass_of_forall fun t => congrArg J.map (Subtype.ext ?_)).trans
      (J.sameClass_toCentre ha (p := pa) (q := ca) rfl rfl α)
    show R.spot (e, (AffineMap.lineMap p.1 c.1 (t : ℝ) : ℝ × ℝ).1,
        (AffineMap.lineMap p.1 c.1 (t : ℝ)).2) =
      R.spot (e, (AffineMap.lineMap pa.1 ca.1 (t : ℝ) : ℝ × ℝ).1,
          (AffineMap.lineMap pa.1 ca.1 (t : ℝ)).2)
    rw [hp]
  -- the second half backwards, in the turned rectangle
  let pb : R.chamber (G.τ e) {(0, y')} := ⟨(0, y'), .inr ⟨rfl, .inl ⟨rfl, hb⟩⟩⟩
  let cb : R.chamber (G.τ e) {(0, y')} :=
      ⟨(R.len (G.τ e) / 2, R.wid (G.τ e) / 2), .inl ⟨⟨half_pos hl', half_lt_self hl'⟩,
    ⟨half_pos hw', half_lt_self hw'⟩⟩⟩
  let β := chamberSegment (R := R) (Set.injOn_singleton _ _) pb cb
  have e2 : ((γ₂.symm.map (R.chamberMap e _).continuous).map J.map.continuous).SameClass
      ((J.tether hb).trans (J.toCentre (G.τ e))) := by
    refine (Path.sameClass_of_forall fun t => congrArg J.map (Subtype.ext ?_)).trans
      (J.sameClass_toCentre hb (p := pb) (q := cb) rfl rfl β)
    show R.spot (e, (γ₂.symm t).1.1, (γ₂.symm t).1.2) = R.spot (G.τ e, (β t).1.1, (β t).1.2)
    rw [← R.spot_turn (chamber_inRect (γ₂.symm t).2)]
    refine congrArg R.spot (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
      simp [γ₂, c, pb, cb, β, chamberSegment, turnPt, hq, R.isLength_len.2, R.isLength_wid.2,
        AffineMap.lineMap_apply_module] <;> ring
  have e2' : ((γ₂.map (R.chamberMap e _).continuous).map J.map.continuous).SameClass
      ((J.toCentre (G.τ e)).symm.trans (J.tether hb).symm) := by
    refine Path.SameClass.trans (Path.sameClass_of_forall fun t => ?_)
      (e2.reverse.trans (Path.sameClass_of_forall fun t => by rw [Path.trans_symm]))
    simp
  have hc : R.centre (G.τ e) = R.centre e := by
    refine Subtype.ext ?_
    show R.spot _ = R.spot (e, R.len e / 2, R.wid e / 2)
    rw [← R.spot_turn (p := (e, R.len e / 2, R.wid e / 2))
      ⟨⟨(half_pos hl).le, (half_lt_self hl).le⟩, ⟨(half_pos hw).le, (half_lt_self hw).le⟩⟩]
    simp [turnPt, R.isLength_len.2, R.isLength_wid.2, sub_half]
  let k : Path (J.map (R.centre e)) (G.cover (G.τ e) (rootPt (G.τ e) 0)) :=
    (J.toCentre (G.τ e)).symm.cast (congrArg J.map hc).symm rfl
  have h2 : ((γ₂.map (R.chamberMap e _).continuous).map J.map.continuous).SameClass
      (k.trans (J.tether hb).symm) :=
    e2'.trans ((Path.sameClass_cast _ _ _).symm.comp (Path.SameClass.refl _))
  refine (e1.comp h2).trans ?_
  refine (Path.sameClass_assoc _ _ _).trans ?_
  refine Path.SameClass.trans ?_ (Path.sameClass_assoc _ _ _).symm
  refine (Path.SameClass.refl _).comp ((Path.sameClass_assoc _ _ _).symm.trans ?_)
  refine Path.SameClass.comp ?_ (Path.SameClass.refl _)
  -- the tracks to the middle cancel
  set T := J.track (J.slide_mid e)
  have hk : k.SameClass (T.symm.trans ((halfEdge (G.τ e)).symm.cast (cover_midPt_τ e).symm rfl)) :=
    (Path.sameClass_cast _ _ _).trans
      ((Path.sameClass_of_forall fun t => by rw [toCentre, Path.trans_symm]).trans
        ((J.track_congr (h' := J.slide_mid e) (cover_midPt_τ e) hc).reverse.comp
          (Path.sameClass_cast _ _ _).symm))
  refine ((Path.SameClass.refl _).comp hk).trans ?_
  refine (Path.sameClass_assoc _ _ _).trans ?_
  refine (Path.SameClass.refl _).comp ((Path.sameClass_assoc _ _ _).symm.trans ?_)
  exact ((Path.sameClass_trans_symm T).comp (Path.SameClass.refl _)).trans
    (Path.sameClass_refl_trans _)

/-! ### Ties -/

/-- Tethers of tied points differ by the arc between their darts. -/
theorem sameClass_tie {a b : G.Dart × ℝ} (ha : R.IsRegular a) (hb : R.IsRegular b) {n : ℤ}
    (hn : (G.σ ^ n) a.1 = b.1)
    (h : (R.cross.line R.wid_pos a.1).LineRel a.2 (Contour.arcStart G.σ R.wid a.1 n + b.2))
    (hab : sidePoint ha = sidePoint hb) :
    ((J.tether ha).symm.trans ((J.tether hb).cast (congrArg J.map hab) rfl)).SameClass
      (rootPath a.1 0 n) := by
  obtain ⟨hU, hUc, -⟩ := chief_spec ha
  obtain ⟨hV, hVc, -⟩ := chief_spec hb
  set U := chief ha
  set V := chief hb
  set F := J.frame
  have hV' : R.cross.profilePos a.1 (V + 2 * n) = Contour.arcStart G.σ R.wid a.1 n + b.2 := by
    rw [Contour.Tips.profilePos_zpow R.cross, hn, hV]
  have hVc' : Contour.Tips.IsChief R.cross a.1 (V + 2 * n) :=
    Contour.isChief_zpow (by rw [hn]; exact hVc)
  obtain ⟨heq, hge⟩ := F.crossTips.tie_of_lineRel R.wid_pos hUc hVc' (by rw [hU, hV']; exact h)
  set δ := F.crossTips.profile a.1
  have hδb : F.crossTips.profile b.1 = fun W => δ (W + 2 * n) := by
    rw [← hn]
    exact funext (F.crossTips.profile_zpow a.1 n)
  have hpos : 0 < δ U := J.profile_chief_pos ha
  have hsb : F.crossTips.profile b.1 V = δ U := by rw [hδb]; exact heq.symm
  have hang : Collar.angle (F.crossTips.profile b.1) F.level V (δ U) + 2 * n =
      Collar.angle δ F.level U (δ U) := by
    rw [hδb, (F.isHeight_cross a.1).angle_shift (F.cross_profile_lt a.1) _ _ hpos, sub_add_cancel]
    exact congrArg (fun x => Collar.rayAngle δ F.level x (δ U))
      ((F.isHeight_cross a.1).coneX_congr fun w hw => hge w hw).symm
  have hz : (J.anchor ha).1 = ((J.anchor hb).1.1 + 2 * n, (J.anchor hb).1.2) := by
    simp only [anchor, place]
    rw [show F.crossTips.profile b.1 V = δ U from hsb, hang]
  have hcov : G.cover b.1 (J.anchor hb) = G.cover a.1 (J.anchor ha) :=
    cover_zpow hn _ _ (by rw [hz]) (by rw [hz])
  have hT : (J.track (J.slide_anchor hb)).SameClass (J.track (J.slide_anchor ha)) :=
    J.track_congr hcov hab.symm
  have hP : (coverPath (J.anchor hb) (rootPt b.1 0)).SameClass
      (coverPath (J.anchor ha) (rootPt a.1 n)) :=
    coverPath_zpow hn hz (by simp [rootPt, ← hn, rootLevel_zpow, add_comm])
  set T := J.track (J.slide_anchor ha)
  set Pa := coverPath (J.anchor ha) (rootPt a.1 0)
  have s1 : (J.tether ha).symm.SameClass (Pa.symm.trans T) :=
    Path.sameClass_of_forall fun t => by rw [tether, Path.trans_symm, Path.symm_symm]
  have s2 : ((J.tether hb).cast (congrArg J.map hab) rfl).SameClass
      (T.symm.trans (coverPath (J.anchor ha) (rootPt a.1 n))) :=
    (Path.sameClass_cast _ _ _).trans (hT.reverse.comp hP)
  refine (s1.comp s2).trans ((Path.sameClass_assoc _ _ _).trans ?_)
  refine ((Path.SameClass.refl _).comp ((Path.sameClass_assoc _ _ _).symm.trans
    (((Path.sameClass_trans_symm T).comp (Path.SameClass.refl _)).trans
      (Path.sameClass_refl_trans _)))).trans ?_
  exact ((coverPath_symm _ _).comp (Path.SameClass.refl _)).trans (coverPath_trans _ _ _)

end Identification

end Folding

end FatMap

end FatGraph

end Surface

end
