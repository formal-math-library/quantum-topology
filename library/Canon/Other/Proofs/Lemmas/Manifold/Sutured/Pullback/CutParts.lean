import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarNeg

/-!
# The parts of a thin cut above and below the small height

The edge of a thin cut falls at the small height into a part above, where the sign of the cut
suture function is opposite to that of the imaginary part of the sheet map, and a part below,
which its feet project homeomorphically onto the points of the edge of large gauge. On the window
these are the points off a slab about the rim, and the two parts meet over its two boundaries.

## Main definitions

* `Canon.Sutured.Piece.cutAbove`, `Canon.Sutured.Piece.cutBelow`
* `Canon.Sutured.CutCollar.IsFootOf`, `Canon.Sutured.CutCollar.feet`,
  `Canon.Sutured.CutCollar.rimLevel`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.cutGauge_window_le_iff`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_window_of_height_eq`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The edge of the cut above the height `c`. -/
def Piece.cutAbove (P : Piece N) (φ : N → ℂ) (c ε : ℝ) : Set N :=
  {z | P.cutHeight φ ε z = 0 ∧ c ≤ P.height z}

/-- The edge of the cut below the height `c`. -/
def Piece.cutBelow (P : Piece N) (φ : N → ℂ) (c ε : ℝ) : Set N :=
  {z | P.cutHeight φ ε z = 0 ∧ P.height z ≤ c}

namespace CutCollar

variable (C : CutCollar P φ)

/-- The point of the edge is the foot of the point of the cut below the height. -/
def IsFootOf (c ε : ℝ) (x : P.edge) (z : N) : Prop :=
  ∃ t, Bounds.IsOnCut C c ε x t ∧ C.collar (x, t) = z

/-- The feet of the points of a set. -/
def feet (c ε : ℝ) (F : Set N) : Set P.edge := {x | ∃ z ∈ F, C.IsFootOf c ε x z}

/-- Within this window parameter of the rim the gauge is at most the width over the height. -/
def rimLevel (c ε : ℝ) : ℝ := Real.sqrt (ε / c - (ε / c) ^ 2 / 4) / C.width

variable {C} {B : C.Bounds} {c ε : ℝ}

namespace IsFootOf

variable {x x' : P.edge} {z : N}

theorem foot_unique (h : C.IsFootOf c ε x z) (h' : C.IsFootOf c ε x' z) : x = x' := by
  obtain ⟨t, -, e⟩ := h
  obtain ⟨t', -, e'⟩ := h'
  exact congrArg Prod.fst (C.isOpenEmbedding_collar.injective (e.trans e'.symm))

theorem mem_cutBelow (h : C.IsFootOf c ε x z) : z ∈ P.cutBelow φ c ε := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨?_, by rw [C.height_collar]; exact ht.le⟩
  rw [Piece.cutHeight, C.height_collar, ht.eq, sub_self]

end IsFootOf

/-- A point of a collar line above a window point has the sheet value of the window point. -/
theorem apply_collar_window (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) {t : Ioo (-1 : ℝ) 1}
    (ht : 0 ≤ t.1) : φ (C.collar (C.window (l, s), t)) = φ (C.window (l, s)).1 :=
  C.apply_collar l s t ht

/-- The window at parameter zero is the rim. -/
theorem window_zero_eq (l : P.rim φ) :
    C.window (l, ⟨0, by norm_num⟩) = (⟨l.1, l.2.1⟩ : P.edge) :=
  Subtype.ext (C.window_zero l)

namespace Bounds.IsThin

variable (hB : B.IsThin c ε)
include hB

/-- The cut suture function is the gauge times the excess of the suture function over the
level. -/
theorem cutSign_eq {z : N} (hz : P.cutHeight φ ε z = 0) :
    P.cutSign φ z = Piece.cutGauge φ z * (P.sign z - crossLevel φ ε z) := by
  have he : Piece.cutGauge φ z * P.height z = ε := sub_eq_zero.1 hz
  have hne : Piece.cutGauge φ z ≠ 0 := fun h => hB.width_pos.ne (by rw [← he, h, zero_mul])
  rw [Piece.cutSign, crossLevel, ← he]
  field_simp

/-- Above half the small height the cut suture function is positive exactly on the negative side
of the sheet and negative on the positive side. -/
theorem cutSign_pos_iff_im (hφ : P.IsSheet φ) {z : N} (hz : P.cutHeight φ ε z = 0)
    (hh : c / 2 ≤ P.height z) :
    (0 < P.cutSign φ z ↔ (φ z).im < 0) ∧ (P.cutSign φ z < 0 ↔ 0 < (φ z).im) := by
  have h1 := hB.cutSign_nonneg_iff_im hφ hz hh
  have hne := (hB.near_sheet hφ hz hh).2.2.2.2
  have h2 := hB.neg.cutSign_nonneg_iff_im hφ.neg (z := z)
    (show Piece.cutGauge (starRingEnd ℂ ∘ φ) z * P.height z - ε = 0 by
      rw [Piece.cutGauge_conj]; exact hz) hh
  have e : P.neg.cutSign (starRingEnd ℂ ∘ φ) z = -P.cutSign φ z := by
    simp only [Piece.cutSign, Piece.cutGauge_conj, comp_apply, Complex.conj_im,
      show P.neg.sign z = -P.sign z from rfl, show P.neg.height z = P.height z from rfl]
    ring
  rw [e, neg_nonneg, show ((starRingEnd ℂ ∘ φ) z).im = -(φ z).im from Complex.conj_im _,
    neg_lt_zero] at h2
  constructor <;> constructor <;> intro h
  · exact h1.1 h.le
  · exact (h1.2 h).lt_of_ne fun h0 => lt_asymm h (h2.1 h0.ge)
  · exact h2.1 h.le
  · exact (h2.2 h).lt_of_ne fun h0 => lt_asymm h (h1.1 h0.ge)

/-- Each point of the cut below the height has a foot, of large gauge; the gauge is the width over
the height exactly at the height. -/
theorem exists_foot {z : N} (hz : z ∈ P.cutBelow φ c ε) :
    ∃ x, C.IsFootOf c ε x z ∧ ε / c ≤ Piece.cutGauge φ x.1 ∧
      (P.height z = c ↔ Piece.cutGauge φ x.1 = ε / c) := by
  have hd := C.depth_pos
  have hpos := (P.cutHeight_nonneg_subset hB.width_pos
    (show 0 ≤ P.cutHeight φ ε z from hz.1.ge)).1
  obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z hpos.le
    (hz.2.trans_lt (by linarith [hB.height_lt_depth, hB.height_pos]))
  have hh := C.height_collar x t
  have hon : Bounds.IsOnCut C c ε x t := by
    refine ⟨?_, hh ▸ hz.2, ?_⟩
    · exact pos_of_mul_pos_right (show 0 < C.depth * t by rw [← hh]; exact hpos) hd.le
    · rw [← hh]
      exact sub_eq_zero.1 hz.1
  obtain ⟨hle, hlt⟩ := hB.gauge_of_isOnCut hon
  refine ⟨x, ⟨t, hon, rfl⟩, hle, ?_⟩
  rw [hh]
  constructor
  · intro he
    exact le_antisymm (not_lt.1 fun h => (hlt.2 h).ne he) hle
  · intro he
    exact le_antisymm hon.le (not_lt.1 fun h => (hlt.1 h).ne he.symm)

/-- Each point of the edge of large gauge is the foot of one point. -/
theorem exists_point_of_foot (hφ : P.IsSheet φ) {x : P.edge}
    (hx : ε / c ≤ Piece.cutGauge φ x.1) : ∃ z, C.IsFootOf c ε x z :=
  let ⟨t, ht⟩ := hB.exists_isOnCut hφ hx
  ⟨_, t, ht, rfl⟩

theorem point_unique {x : P.edge} {z z' : N} (h : C.IsFootOf c ε x z)
    (h' : C.IsFootOf c ε x z') : z = z' := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨t', ht', rfl⟩ := h'
  rw [hB.isOnCut_unique ht ht']

theorem le_cutGauge_of_foot {x : P.edge} {z : N} (h : C.IsFootOf c ε x z) :
    ε / c ≤ Piece.cutGauge φ x.1 :=
  let ⟨_, ht, _⟩ := h
  (hB.gauge_of_isOnCut ht).1

/-- The feet of a set below the height are homeomorphic to it, compatibly. -/
theorem exists_homeomorph_feet [T2Space N] (hφ : P.IsSheet φ) {F : Set N}
    (hF : F ⊆ P.cutBelow φ c ε) :
    ∃ e : F ≃ₜ C.feet c ε F, ∀ z, C.IsFootOf c ε (e z).1 z.1 := by
  obtain ⟨e, he⟩ := hB.exists_project hφ
  have hsub : ∀ z ∈ F, 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0 := fun z hz =>
    ⟨(P.cutHeight_nonneg_subset hB.width_pos
      (show 0 ≤ P.cutHeight φ ε z from (hF hz).1.ge)).1.le, (hF hz).2, (hF hz).1⟩
  let i : F → {z // 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0} := fun z =>
    ⟨z.1, hsub z.1 z.2⟩
  have hinv : ∀ x : C.feet c ε F, ∃ h, (e.symm ⟨x.1, h⟩).1 ∈ F := fun x => by
    obtain ⟨z, hzF, hz⟩ := x.2
    refine ⟨hB.le_cutGauge_of_foot hz, ?_⟩
    set w := e.symm ⟨x.1, hB.le_cutGauge_of_foot hz⟩
    have hw : (e w).1 = x.1 := by simp [w]
    obtain ⟨t, ht, htz⟩ := he w
    rw [hw] at ht htz
    rwa [← hB.point_unique hz ⟨t, ht, htz⟩]
  choose hg hinv using hinv
  exact ⟨{
    toFun := fun z => ⟨(e (i z)).1, z.1, z.2, he (i z)⟩
    invFun := fun x => ⟨(e.symm ⟨x.1, hg x⟩).1, hinv x⟩
    left_inv := fun z => Subtype.ext (by simp [i])
    right_inv := fun x => Subtype.ext (by simp [i])
    continuous_toFun := (continuous_subtype_val.comp
      (e.continuous.comp (continuous_subtype_val.subtype_mk fun z => (i z).2))).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk hg))).subtype_mk _ },
    fun z => he (i z)⟩

/-- The points over a preconnected set of feet form a preconnected set. -/
theorem isPreconnected_points [T2Space N] (hφ : P.IsSheet φ) {S : Set P.edge}
    (hS : IsPreconnected S) (hSG : ∀ x ∈ S, ε / c ≤ Piece.cutGauge φ x.1) :
    IsPreconnected {z | ∃ x ∈ S, C.IsFootOf c ε x z} := by
  set F := {z | ∃ x ∈ S, C.IsFootOf c ε x z}
  obtain ⟨e, he⟩ := hB.exists_homeomorph_feet hφ (F := F) fun z ⟨_, _, hz⟩ => hz.mem_cutBelow
  have hfeet : C.feet c ε F = S := Set.ext fun x =>
    ⟨fun ⟨z, ⟨x', hx', hz'⟩, hz⟩ => hz.foot_unique hz' ▸ hx', fun hx =>
      let ⟨z, hz⟩ := hB.exists_point_of_foot hφ (hSG x hx)
      ⟨z, ⟨x, hx, hz⟩, hz⟩⟩
  have hpre := Subtype.preconnectedSpace hS
  have : PreconnectedSpace F :=
    (e.trans (Homeomorph.setCongr hfeet)).symm.surjective.denseRange.preconnectedSpace
      (e.trans (Homeomorph.setCongr hfeet)).symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

/-- The bound on the gauge in the window, as a parameter. -/
theorem rimLevel_pos_lt : 0 < C.rimLevel c ε ∧ C.rimLevel c ε ≤ 1 / 16 := by
  have hw := C.width_pos
  have hc := hB.height_pos
  have ha : 0 < ε / c := div_pos hB.width_pos hc
  have hle : ε / c ≤ C.width ^ 2 / 256 := by
    rw [div_le_iff₀ hc]
    linarith [hB.width_height]
  have hw1 : C.width ^ 2 < 1 := pow_lt_one₀ hw.le C.width_lt_one two_ne_zero
  refine ⟨div_pos (Real.sqrt_pos.2 (by nlinarith)) hw, ?_⟩
  rw [rimLevel, div_le_iff₀ hw, Real.sqrt_le_left (by positivity)]
  nlinarith

/-- In the window the gauge is at most the width over the height exactly within the rim level. -/
theorem cutGauge_window_le_iff (hφ : P.IsSheet φ) (l : P.rim φ) (s : Ioo (-1 : ℝ) 1) :
    (Piece.cutGauge φ (C.window (l, s)).1 ≤ ε / c ↔ |s.1| ≤ C.rimLevel c ε) ∧
      (Piece.cutGauge φ (C.window (l, s)).1 = ε / c ↔ |s.1| = C.rimLevel c ε) := by
  have hw := C.width_pos
  set a := ε / c
  have hw1 : C.width ^ 2 < 1 := pow_lt_one₀ hw.le C.width_lt_one two_ne_zero
  have ha : 0 < a := div_pos hB.width_pos hB.height_pos
  have ha1 : a ≤ C.width ^ 2 / 256 := by
    rw [div_le_iff₀ hB.height_pos]
    linarith [hB.width_height]
  set r := C.rimLevel c ε
  have hr : (C.width * r) ^ 2 = a - a ^ 2 / 4 := by
    rw [show C.width * r = Real.sqrt (a - a ^ 2 / 4) from mul_div_cancel₀ _ hw.ne',
      Real.sq_sqrt (by nlinarith)]
  have hn := CutCollar.norm_eq_one hφ (C.window (l, s))
  have hre := C.re_window_pos l s
  have hcirc : (φ (C.window (l, s)).1).re ^ 2 + (C.width * s.1) ^ 2 = 1 := by
    have h := Complex.normSq_apply (φ (C.window (l, s)).1)
    rw [Complex.normSq_eq_norm_sq, hn, C.im_window] at h
    linarith
  set p := (φ (C.window (l, s)).1).re
  rw [Piece.cutGauge, normSq_sub_one_eq hn]
  have hr0 : 0 ≤ r := (hB.rimLevel_pos_lt).1.le
  have hsq : C.width * |s.1| ≤ C.width * r ↔ (C.width * s.1) ^ 2 ≤ (C.width * r) ^ 2 := by
    rw [sq_le_sq, abs_mul, abs_mul, abs_of_pos hw, abs_of_nonneg hr0]
  constructor
  · rw [← mul_le_mul_iff_of_pos_left hw (b := |s.1|), hsq, hr]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · rw [show |s.1| = r ↔ (C.width * |s.1|) ^ 2 = (C.width * r) ^ 2 by
        rw [pow_left_inj₀ (mul_nonneg hw.le (abs_nonneg _)) (mul_nonneg hw.le hr0) two_ne_zero,
          mul_right_inj' hw.ne'], mul_pow, sq_abs, ← mul_pow, hr]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- At the height a point of the cut lies over a window point at the rim level. -/
theorem exists_window_of_height_eq (hφ : P.IsSheet φ) {z : N} (hz : P.cutHeight φ ε z = 0)
    (hh : P.height z = c) :
    ∃ l s t, C.depth * t.1 = c ∧ 0 ≤ t.1 ∧ C.collar (C.window (l, s), t) = z ∧
      C.IsFootOf c ε (C.window (l, s)) z ∧ |s.1| = C.rimLevel c ε ∧
      (φ z).im = C.width * s.1 := by
  obtain ⟨x, hx, -, hgx⟩ := hB.exists_foot ⟨hz, hh.le⟩
  have hxw : x ∈ range C.window := by
    by_contra hout
    exact (hB.div_lt_cutGauge hout).ne' (hgx.1 hh)
  obtain ⟨⟨l, s⟩, rfl⟩ := hxw
  obtain ⟨t, ht, hzt⟩ := id hx
  refine ⟨l, s, t, by rw [← C.height_collar (C.window (l, s)) t, hzt, hh], ht.pos.le, hzt, hx,
    (hB.cutGauge_window_le_iff hφ l s).2.1 (hgx.1 hh), ?_⟩
  rw [← hzt, C.apply_collar_window l s ht.pos.le, C.im_window]

/-- Window points outside the rim level have large gauge. -/
theorem le_cutGauge_window (hφ : P.IsSheet φ) {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}
    (hs : C.rimLevel c ε ≤ |s.1|) : ε / c ≤ Piece.cutGauge φ (C.window (l, s)).1 := by
  obtain ⟨h1, h2⟩ := hB.cutGauge_window_le_iff hφ l s
  exact (le_or_gt (Piece.cutGauge φ (C.window (l, s)).1) (ε / c)).elim
    (fun h => (h2.2 (le_antisymm (h1.1 h) hs)).ge) le_of_lt

end Bounds.IsThin

end CutCollar

end Canon.Sutured

end
