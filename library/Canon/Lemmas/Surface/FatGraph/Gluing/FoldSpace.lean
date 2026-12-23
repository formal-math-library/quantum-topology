/-
The folded map on the surface glued from a folding.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.FoldMap

/-!
# The folded map on the glued surface

Glued points of the sides have chief points in one node of the tree of the profile, so they go to
one point of a band.  The map of the points of the rectangles therefore is a map of the glued
surface, and it is continuous, as the surface is covered by the images of the lines.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.Frame.foldMap`: the map of the glued surface.
* `Surface.FatGraph.FatMap.Folding.exists_linePt`: the lines cover the surface.
-/

noncomputable section

open Set Filter OnePoint
open scoped Topology Classical unitInterval

namespace Surface

namespace Contour

variable {D : Type} [Finite D] {π : Equiv.Perm D} {ℓ : D → ℝ} {c : Contour π ℓ}

omit [Finite D] in
theorem isChief_of {d : D} {k : ℤ} {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1)
    (h : c.collapse ((π ^ k) d) ≤ |v|) : Tips.IsChief c d (2 * k + v) := by
  rcases hv.2.eq_or_lt with rfl | hlt
  · rw [Tips.IsChief, show (2 : ℝ) * k + 1 = 2 * (k + 1 : ℤ) + -1 by push_cast; ring,
      blockIndex_eq ⟨le_rfl, by norm_num⟩, add_sub_cancel_left, abs_neg, abs_one]
    exact ((c.collapse_mem _).2.trans (by norm_num))
  · rwa [Tips.IsChief, blockIndex_eq ⟨hv.1, hlt⟩, add_sub_cancel_left]

omit [Finite D] in
theorem isChief_zpow {d : D} {n : ℤ} {U : ℝ} (h : Tips.IsChief c ((π ^ n) d) U) :
    Tips.IsChief c d (U + 2 * n) := by
  have hv := blockIndex_spec U
  rw [show U + 2 * n = 2 * (blockIndex U + n : ℤ) + (U - 2 * blockIndex U) by push_cast; ring]
  refine isChief_of ⟨hv.1, hv.2.le⟩ ?_
  rw [zpow_add, Equiv.Perm.mul_apply]
  exact h

end Contour

namespace FatGraph

namespace FatMap

namespace Folding

open Rectangles

variable {G : FatGraph} {g : FatMap G G} (R : g.Folding)

/-- The lines cover the glued surface. -/
theorem exists_linePt (x : R.panels.Space) : ∃ e, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ l ∈ Icc (0 : ℝ) 1,
    R.cycleLinePt e v l = x ∨ R.vertexLinePt e v l = x := by
  obtain ⟨p, rfl⟩ := R.panels.surjective_pt x
  obtain ⟨q, hq, rfl⟩ : ∃ q, ∃ hq : R.InRect q, R.point q hq = p :=
    ⟨unzee p.1, R.inRect_unzee.2 p.2,
      Subtype.ext (unzee_injective (R.unzee_point _ (R.inRect_unzee.2 p.2)))⟩
  rw [← R.spot_of_inRect hq]
  wlog hlow : q.2.2 ≤ R.wid q.1 / 2 generalizing q
  · rw [← R.spot_turn hq]
    refine this _ (R.inRect_turnPt hq) ?_
    simp only [turnPt, R.isLength_wid.2]
    linarith [not_le.1 hlow]
  obtain ⟨d, x, y⟩ := q
  obtain ⟨hx, hy⟩ := hq
  have hW := half_pos (R.wid_pos d)
  have hL := half_pos (R.len_pos d)
  obtain ⟨e, ε, a, b, hε, ha, hb, hpt⟩ : ∃ e ε a b, (ε = (1 : ℝ) ∨ ε = -1) ∧ a ∈ Icc (0 : ℝ) 1 ∧
      b ∈ Icc (0 : ℝ) 1 ∧ R.cornerPt e ε (a, b) = (d, x, y) := by
    have hb : y / (R.wid d / 2) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 hW.le, (div_le_one hW).2 hlow⟩
    rcases le_or_gt x (R.len d / 2) with h | h
    · exact ⟨d, 1, x / (R.len d / 2), _, .inl rfl, ⟨div_nonneg hx.1 hL.le, (div_le_one hL).2 h⟩,
        hb, by simp [cornerPt, mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hW.ne']⟩
    · refine ⟨G.nextPerm d, -1, (R.len d - x) / (R.len d / 2), _, .inr rfl,
        ⟨div_nonneg (by linarith [hx.2]) hL.le, (div_le_one hL).2 (by linarith)⟩, hb, ?_⟩
      have : G.backDart (G.nextPerm d) = d := backDart_next d
      simp [cornerPt, this, mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hW.ne']
  rw [← hpt]
  have sign : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ε * u ∈ Icc (-1 : ℝ) 1 ∧ |ε * u| = u :=
    fun {u} hu => by
      have : |ε * u| = u := by rcases hε with rfl | rfl <;> simp [abs_of_nonneg hu.1]
      exact ⟨abs_le.1 (this.trans_le hu.2), this⟩
  have move : ∀ {u : ℝ} {p : ℝ × ℝ}, u ∈ Icc (0 : ℝ) 1 → (u = 0 → p = (0, 0)) →
      R.spot (R.cornerPt e (ε * u) p) = R.spot (R.cornerPt e ε p) := fun {u p} hu h0 => by
    rcases hu.1.eq_or_lt with h | h
    · rw [h0 h.symm, spot_cornerPt_zero, spot_cornerPt_zero]
    · rcases hε with rfl | rfl <;> simp [cornerPt, h.le, not_le.2 h, show ¬ (1 : ℝ) ≤ 0 by norm_num]
  rcases le_or_gt b a with hab | hab
  · obtain ⟨⟨u, l⟩, ⟨hu, hl⟩, hf⟩ :=
      Contour.exists_foldPt_eq (R.along.collapse_mem e) (p := (a, b)) ⟨hb.1, hab, ha.2⟩
    refine ⟨e, ε * u, (sign hu).1, l, hl, .inl ?_⟩
    have := R.cycleLinePt_eq (d := e) (k := 0) (sign hu).1 hl.2
    simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
    rw [this, cyclePlace, (sign hu).2, hf]
    exact move hu fun h => by rw [← hf, h, Contour.foldPt_zero (R.along.collapse_mem e)]
  · obtain ⟨⟨u, l⟩, ⟨hu, hl⟩, hf⟩ :=
      Contour.exists_foldPt_eq (R.cross.collapse_mem e) (p := (b, a)) ⟨ha.1, hab.le, hb.2⟩
    refine ⟨e, ε * u, (sign hu).1, l, hl, .inr ?_⟩
    have := R.vertexLinePt_eq (d := e) (k := 0) (sign hu).1 hl
    simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
    rw [this, vertexPlace, (sign hu).2, hf]
    exact move hu fun h => by
      rw [← hf, h, Contour.foldPt_zero (R.cross.collapse_mem e), Prod.swap_prod_mk]

variable {R}

namespace Frame

variable (F : R.Frame) (tube : G.Dart → ℝ × ℝ → OnePoint G.blowUp.Thickening)

/-- The map of the glued surface. -/
def foldMap (x : R.panels.Space) : OnePoint G.blowUp.Thickening :=
  F.rectRead tube (unzee (Quotient.out x).1)

variable {F tube} (hT : F.IsStemTubes tube)

include hT

/-- A point of a long side has a chief point with the same value. -/
theorem exists_chief_long (e : G.Dart) {t : ℝ} (ht : t ∈ Icc 0 (R.len e)) :
    ∃ U, Contour.Tips.IsChief R.along e U ∧ R.along.profilePos e U = t ∧
      F.rectRead tube (longPt (e, t)) = ArcCollapse.slide tube 1 (F.cycleLift e U 0) := by
  have hW := half_pos (R.wid_pos e)
  have hL := half_pos (R.len_pos e)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have param : ∀ (f : G.Dart) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ u ∈ Icc (R.along.collapse f) 1, Contour.ramp (R.along.collapse f) u = r := fun f r hr => by
    obtain ⟨c0, c1⟩ := R.along.collapse_mem f
    have hc : 0 < 1 - R.along.collapse f := by linarith
    refine ⟨R.along.collapse f + (1 - R.along.collapse f) * r,
      ⟨le_add_of_nonneg_right (mul_nonneg hc.le hr.1),
        by linarith [mul_le_of_le_one_right hc.le hr.2]⟩, ?_⟩
    rw [Contour.ramp, add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne', max_eq_right hr.1]
  rcases le_or_gt t (R.len e / 2) with h | h
  · obtain ⟨u, hu, hru⟩ := param e (t / (R.len e / 2))
      ⟨div_nonneg ht.1 hL.le, (div_le_one hL).2 h⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨(R.along.collapse_mem e).1.trans hu.1, hu.2⟩
    refine ⟨2 * ((0 : ℤ) : ℝ) + u, Contour.isChief_of ⟨by linarith [hu1.1], hu.2⟩
      (by rw [abs_of_nonneg hu1.1]; simpa using hu.1), ?_, ?_⟩
    · rw [R.along.profilePos_eq ⟨by linarith [hu1.1], hu.2⟩]
      simp only [zpow_zero, Equiv.Perm.one_apply, Contour.arcStart_zero, zero_add,
        Contour.cornerShift]
      rw [hru, Contour.ramp_of_le (R.along.collapse_lt_one e)
        (by linarith [hu1.1, (R.along.collapse_mem e).1]), mul_zero, sub_zero,
        mul_div_cancel₀ _ hL.ne']
    · have := cornerRead_foldPt hT e (abs_one (α := ℝ)) hu1 h0
      rw [Contour.foldPt_bottom, hru, one_mul] at this
      simp only [rectRead, longPt, if_pos hW.le, halfRead, if_pos h, zero_div, Int.cast_zero,
        mul_zero, zero_add]
      exact this
  · obtain ⟨u, hu, hru⟩ := param (G.nextPerm e) ((R.len e - t) / (R.len e / 2))
      ⟨div_nonneg (by linarith [ht.2]) hL.le, (div_le_one hL).2 (by linarith)⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨(R.along.collapse_mem _).1.trans hu.1, hu.2⟩
    have hv : -u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu1.1]⟩
    refine ⟨2 * ((1 : ℤ) : ℝ) + -u, Contour.isChief_of hv
      (by rw [abs_neg, abs_of_nonneg hu1.1, zpow_one]; exact hu.1), ?_, ?_⟩
    · rw [R.along.profilePos_eq hv, zpow_one,
        show Contour.arcStart G.nextPerm R.len e 1 = R.len e by
          simpa [Contour.arcStart_zero] using Contour.arcStart_add_one (π := G.nextPerm)
            (ℓ := R.len) e 0]
      simp only [Contour.cornerShift, neg_neg, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [hru, Contour.ramp_of_le (R.along.collapse_lt_one _)
        (by linarith [hu1.1, (R.along.collapse_mem (G.nextPerm e)).1]), mul_zero, zero_sub,
        mul_div_cancel₀ _ hL.ne']
      ring
    · have := cornerRead_foldPt hT (G.nextPerm e) (ε := -1) (by simp) hu1 h0
      rw [Contour.foldPt_bottom, hru, neg_one_mul] at this
      simp only [rectRead, longPt, if_pos hW.le, halfRead, if_neg (not_le.2 h), zero_div]
      rw [this, ← zpow_one G.nextPerm, cycleLift_zpow e 1 _ h0]
      congr 2
      ring

/-- A point of a short side has a chief point with the same value. -/
theorem exists_chief_short (e : G.Dart) {t : ℝ} (ht : t ∈ Icc 0 (R.wid e)) :
    ∃ U, Contour.Tips.IsChief R.cross e U ∧ R.cross.profilePos e U = t ∧
      F.rectRead tube (shortPt (e, t)) = ArcCollapse.slide tube 1 (F.vertexLift e U 0) := by
  have hW := half_pos (R.wid_pos e)
  have hL := half_pos (R.len_pos e)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have param : ∀ (f : G.Dart) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ u ∈ Icc (R.cross.collapse f) 1, Contour.ramp (R.cross.collapse f) u = r := fun f r hr => by
    obtain ⟨c0, c1⟩ := R.cross.collapse_mem f
    have hc : 0 < 1 - R.cross.collapse f := by linarith
    refine ⟨R.cross.collapse f + (1 - R.cross.collapse f) * r,
      ⟨le_add_of_nonneg_right (mul_nonneg hc.le hr.1),
        by linarith [mul_le_of_le_one_right hc.le hr.2]⟩, ?_⟩
    rw [Contour.ramp, add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne', max_eq_right hr.1]
  rcases le_or_gt t (R.wid e / 2) with h | h
  · obtain ⟨u, hu, hru⟩ := param e (t / (R.wid e / 2))
      ⟨div_nonneg ht.1 hW.le, (div_le_one hW).2 h⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨(R.cross.collapse_mem e).1.trans hu.1, hu.2⟩
    refine ⟨2 * ((0 : ℤ) : ℝ) + u, Contour.isChief_of ⟨by linarith [hu1.1], hu.2⟩
      (by rw [abs_of_nonneg hu1.1]; simpa using hu.1), ?_, ?_⟩
    · rw [R.cross.profilePos_eq ⟨by linarith [hu1.1], hu.2⟩]
      simp only [zpow_zero, Equiv.Perm.one_apply, Contour.arcStart_zero, zero_add,
        Contour.cornerShift]
      rw [hru, Contour.ramp_of_le (R.cross.collapse_lt_one e)
        (by linarith [hu1.1, (R.cross.collapse_mem e).1]), mul_zero, sub_zero,
        mul_div_cancel₀ _ hW.ne']
    · have := cornerRead_swap_foldPt hT e (abs_one (α := ℝ)) hu1 h0
      rw [Contour.foldPt_bottom, hru, one_mul] at this
      simp only [rectRead, shortPt, if_pos h, halfRead, if_pos hL.le, zero_div, Int.cast_zero,
        mul_zero, zero_add]
      exact this
  · obtain ⟨u, hu, hru⟩ := param (G.σ e) ((R.wid e - t) / (R.wid e / 2))
      ⟨div_nonneg (by linarith [ht.2]) hW.le, (div_le_one hW).2 (by linarith)⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨(R.cross.collapse_mem _).1.trans hu.1, hu.2⟩
    have hv : -u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu1.1]⟩
    refine ⟨2 * ((1 : ℤ) : ℝ) + -u, Contour.isChief_of hv
      (by rw [abs_neg, abs_of_nonneg hu1.1, zpow_one]; exact hu.1), ?_, ?_⟩
    · rw [R.cross.profilePos_eq hv, zpow_one,
        show Contour.arcStart G.σ R.wid e 1 = R.wid e by
          simpa [Contour.arcStart_zero] using Contour.arcStart_add_one (π := G.σ)
            (ℓ := R.wid) e 0]
      simp only [Contour.cornerShift, neg_neg, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      rw [hru, Contour.ramp_of_le (R.cross.collapse_lt_one _)
        (by linarith [hu1.1, (R.cross.collapse_mem (G.σ e)).1]), mul_zero, zero_sub,
        mul_div_cancel₀ _ hW.ne']
      ring
    · have := cornerRead_swap_foldPt hT (G.σ e) (ε := -1) (by simp) hu1 h0
      rw [Contour.foldPt_bottom, hru, neg_one_mul] at this
      simp only [rectRead, shortPt, if_neg (not_le.2 h), turnPt, halfRead, R.isLength_len.2,
        R.isLength_wid.2, sub_zero, if_neg (show ¬ R.len e ≤ R.len e / 2 by linarith),
        show G.nextPerm (G.τ e) = G.σ e by rw [nextPerm_apply, G.τ_τ], sub_self, zero_div]
      rw [this, ← zpow_one G.σ, vertexLift_zpow e 1 _ h0]
      congr 2
      ring

theorem rectRead_long_eq {a b : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1))
    (hb : b.2 ∈ Icc 0 (R.len b.1)) (h : R.along.Rel a b) :
    F.rectRead tube (longPt a) = F.rectRead tube (longPt b) := by
  obtain ⟨U, hU, hUx, hUv⟩ := exists_chief_long hT a.1 ha
  obtain ⟨V, hV, hVx, hVv⟩ := exists_chief_long hT b.1 hb
  obtain ⟨y, ⟨n, j, hn, -, hy⟩, hxy⟩ :=
    Contour.exists_liesAt_of_rel R.len_pos (Contour.liesAt_self ha) hb h
  set m : ℤ := n + j * orderOf G.nextPerm with hm
  have hpow : (G.nextPerm ^ m) a.1 = b.1 := by
    rw [hm, zpow_add, mul_comm j, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one,
      one_zpow, mul_one]
    exact hn
  rw [← hpow] at hV hVx
  have hpos : R.along.profilePos a.1 (V + 2 * m) = y := by
    rw [Contour.Tips.profilePos_zpow, hVx, hm, Contour.arcStart_add, Contour.arcStart_orderOf,
      Contour.arcStart_natCast, zpow_natCast, Contour.linePeriod_pow, ← hy]
    ring
  obtain ⟨he, hbet⟩ := F.alongTips.tie_of_lineRel R.len_pos hU (Contour.isChief_zpow hV)
    (by rw [hUx, hpos]; exact hxy)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [hUv, hVv, ← hpow, cycleLift_zpow a.1 m V hz]
  refine congrArg _ ?_
  unfold cycleLift
  rw [zero_mul, zero_mul, add_zero, add_zero, ← he]
  exact F.cycleVal_congr ((F.isHeight_along a.1).coneX_congr hbet)

theorem rectRead_short_eq {a b : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.wid a.1))
    (hb : b.2 ∈ Icc 0 (R.wid b.1)) (h : R.cross.Rel a b) :
    F.rectRead tube (shortPt a) = F.rectRead tube (shortPt b) := by
  obtain ⟨U, hU, hUx, hUv⟩ := exists_chief_short hT a.1 ha
  obtain ⟨V, hV, hVx, hVv⟩ := exists_chief_short hT b.1 hb
  obtain ⟨y, ⟨n, j, hn, -, hy⟩, hxy⟩ :=
    Contour.exists_liesAt_of_rel R.wid_pos (Contour.liesAt_self ha) hb h
  set m : ℤ := n + j * orderOf G.σ with hm
  have hpow : (G.σ ^ m) a.1 = b.1 := by
    rw [hm, zpow_add, mul_comm j, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one,
      one_zpow, mul_one]
    exact hn
  rw [← hpow] at hV hVx
  have hpos : R.cross.profilePos a.1 (V + 2 * m) = y := by
    rw [Contour.Tips.profilePos_zpow, hVx, hm, Contour.arcStart_add, Contour.arcStart_orderOf,
      Contour.arcStart_natCast, zpow_natCast, Contour.linePeriod_pow, ← hy]
    ring
  obtain ⟨he, hbet⟩ := F.crossTips.tie_of_lineRel R.wid_pos hU (Contour.isChief_zpow hV)
    (by rw [hUx, hpos]; exact hxy)
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [hUv, hVv, ← hpow, vertexLift_zpow a.1 m V hz]
  refine congrArg _ ?_
  unfold vertexLift
  rw [zero_mul, zero_mul, add_zero, add_zero, ← he]
  exact F.vertexVal_congr ((F.isHeight_cross a.1).coneX_congr hbet)

theorem rectRead_related {p q : RectPoint G} (h : R.Related p q) :
    F.rectRead tube p = F.rectRead tube q := by
  induction h with
  | rel p q h =>
    cases h with
    | turn d x y hp => exact (rectRead_turn hT hp).symm
    | short d d' t t' ht ht' h => exact rectRead_short_eq hT ht ht' h
    | long d d' t t' ht ht' h => exact rectRead_long_eq hT ht ht' h
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

theorem foldMap_pt (p : R.shape.Point) :
    F.foldMap tube (R.panels.pt p) = F.rectRead tube (unzee p.1) :=
  rectRead_related hT (R.gluedSetoid_iff.1 (Quotient.mk_out p))

theorem foldMap_spot {p : RectPoint G} (hp : R.InRect p) :
    F.foldMap tube (R.spot p) = F.rectRead tube p := by
  rw [R.spot_of_inRect hp, foldMap_pt hT, R.unzee_point]

theorem foldMap_cycleLinePt (d : G.Dart) (U : ℝ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    F.foldMap tube (R.cycleLinePt d U l) = ArcCollapse.slide tube 1 (F.cycleLift d U l) := by
  have hv := Ico_subset_Icc_self (Contour.blockIndex_spec U)
  rw [cycleLinePt, foldMap_spot hT (R.cyclePlace_mem _ hv hl), rectRead_cyclePlace hT _ hv hl,
    cycleLift_zpow d _ _ hl, sub_add_cancel]

theorem foldMap_vertexLinePt (d : G.Dart) (U : ℝ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    F.foldMap tube (R.vertexLinePt d U l) = ArcCollapse.slide tube 1 (F.vertexLift d U l) := by
  have hv := Ico_subset_Icc_self (Contour.blockIndex_spec U)
  rw [vertexLinePt, foldMap_spot hT (R.vertexPlace_mem _ hv hl), rectRead_vertexPlace hT _ hv hl,
    vertexLift_zpow d _ _ hl, sub_add_cancel]

theorem continuous_foldMap [T2Space G.blowUp.Thickening] [LocallyCompactSpace G.blowUp.Thickening] :
    Continuous (F.foldMap tube) := by
  rw [continuous_iff_isClosed]
  intro C hC
  set S : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hslide : Continuous (ArcCollapse.slide tube 1) :=
    hT.isTubes.continuous_slide.comp
      ((continuous_const (y := (1 : I))).prodMk continuous_id)
  have hc : ∀ e, ContinuousOn (fun p : ℝ × ℝ => F.foldMap tube (R.cycleLinePt e p.1 p.2)) S :=
    fun e => by
      refine (hslide.comp_continuousOn ((F.continuousOn_cycleVal e).comp
        (f := fun p : ℝ × ℝ => (p.1, F.alongTips.profile e p.1 +
          p.2 * (F.level - F.alongTips.profile e p.1))) ?_ fun p hp => ⟨trivial, ?_⟩)).congr
        fun p hp => foldMap_cycleLinePt hT e p.1 hp.2
      · have := (F.isHeight_along e).continuous
        fun_prop
      · exact Icc_subset_Icc_left ((F.isHeight_along e).nonneg _)
          (lerp_mem (F.along_profile_lt e _).le hp.2)
  have hv : ∀ e, ContinuousOn (fun p : ℝ × ℝ => F.foldMap tube (R.vertexLinePt e p.1 p.2)) S :=
    fun e => by
      refine (hslide.comp_continuousOn ((F.continuousOn_vertexVal e).comp
        (f := fun p : ℝ × ℝ => (p.1, F.crossTips.profile e p.1 +
          p.2 * (F.level - F.crossTips.profile e p.1))) ?_ fun p hp => ⟨trivial, ?_⟩)).congr
        fun p hp => foldMap_vertexLinePt hT e p.1 hp.2
      · have := (F.isHeight_cross e).continuous
        fun_prop
      · exact Icc_subset_Icc_left ((F.isHeight_cross e).nonneg _)
          (lerp_mem (F.cross_profile_lt e _).le hp.2)
  have piece : ∀ {P : ℝ × ℝ → R.panels.Space}, ContinuousOn P S →
      ContinuousOn (fun p => F.foldMap tube (P p)) S →
      IsClosed (P '' (S ∩ (fun p => F.foldMap tube (P p)) ⁻¹' C)) := fun hP h =>
    (((hS.of_isClosed_subset (h.preimage_isClosed_of_isClosed hS.isClosed hC)
      inter_subset_left)).image_of_continuousOn (hP.mono inter_subset_left)).isClosed
  have hP : ∀ e, ContinuousOn (fun p : ℝ × ℝ => R.cycleLinePt e p.1 p.2) S := fun e =>
    (R.continuousOn_cycleLinePt e).mono (prod_mono (subset_univ _) Subset.rfl)
  have hQ : ∀ e, ContinuousOn (fun p : ℝ × ℝ => R.vertexLinePt e p.1 p.2) S := fun e =>
    (R.continuousOn_vertexLinePt e).mono (prod_mono (subset_univ _) Subset.rfl)
  convert isClosed_iUnion_of_finite fun e : G.Dart =>
    (piece (hP e) (hc e)).union (piece (hQ e) (hv e))
  ext x
  simp only [mem_preimage, mem_iUnion, mem_union]
  constructor
  · intro hx
    obtain ⟨e, v, hv, l, hl, h | h⟩ := R.exists_linePt x
    · exact ⟨e, .inl ⟨(v, l), ⟨⟨hv, hl⟩, by simpa [h] using hx⟩, h⟩⟩
    · exact ⟨e, .inr ⟨(v, l), ⟨⟨hv, hl⟩, by simpa [h] using hx⟩, h⟩⟩
  · rintro ⟨e, ⟨p, ⟨-, hp⟩, rfl⟩ | ⟨p, ⟨-, hp⟩, rfl⟩⟩ <;> exact hp

end Frame

end Folding

end FatMap

end FatGraph

end Surface

end
