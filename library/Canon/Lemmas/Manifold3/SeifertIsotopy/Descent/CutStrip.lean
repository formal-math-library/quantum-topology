/-
The strip of a part of multiplicity two cut by a piece of winding zero.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandArcs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandCells
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Junction
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistValue
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels

/-!
# The strip cut by a piece of winding zero

Beside the levels `d - 1`, `d` of a part of multiplicity two a piece of winding zero is a passage
from a left gap of a strip to a slit on the right and one from the slit of that crossing on the
left to a right gap: the level `d` at the first, `d - 1` at the second. Their translates cut the
band over the strip into cells, and every other passage has its ends in one cell.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_cutPair`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.exists_inCell`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.lt_of_level`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup

/-- An edge is on a line of spots. -/
theorem edgeX_eq (k : ℤ) (right : Bool) :
    edgeX k right = ((k + if right then 1 else 0 : ℤ) : ℝ) / 2 := by
  cases right <;> simp [edgeX_false, edgeX_true]

theorem edgeX_ne (k : ℤ) {r r' : Bool} (h : edgeX k r = edgeX k r') : r = r' := by
  cases r <;> cases r' <;> simp [edgeX_false, edgeX_true] at h ⊢

/-- A point of a side is on an edge. -/
theorem exists_edgeX_of_mem {k : ℤ} {z : ℂ} (h : z ∈ stripSides k) :
    ∃ r, z.re = edgeX k r :=
  h.elim (fun g => ⟨false, g⟩) fun g => ⟨true, g⟩

/-- The coordinates of the band over the strip `k` as those of the unit strip. -/
def bandCoord (k : ℤ) (q : ℝ × ℝ) : ℂ :=
  ⟨2 * q.1 - k, q.2⟩

theorem continuous_bandCoord (k : ℤ) : Continuous (bandCoord k) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun q : ℝ × ℝ => (2 * q.1 - k, q.2)) (by fun_prop)

theorem bandCoord_injective (k : ℤ) : Injective (bandCoord k) := fun q q' h => by
  simp only [bandCoord, Complex.mk.injEq] at h
  exact Prod.ext (by linarith [h.1]) h.2

theorem bandCoord_edge (k : ℤ) (r : Bool) (ψ : ℝ) :
    (bandCoord k (edgeX k r, ψ)).re = if r then 1 else 0 := by
  cases r <;> simp [bandCoord, edgeX_false, edgeX_true] <;> ring

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {u w u' w' : ℝ} {c c' : ℝ → ℂ}
  {e e' : ℝ → ℝ × ℝ}

omit [T2Space M] in
/-- A passage that is no loop is simple. -/
theorem IsPassage.injOn (hγ : IsCrossingCircle (D := D) γ) (h : F.IsPassage γ k u w c)
    (hnull : c u ≠ c w) : InjOn c (Icc u w) := by
  intro s hs t ht he
  have hend : ∀ x ∈ Icc u w, c x ∈ stripSides k → x = u ∨ x = w := fun x hx hx' => by
    rcases hx.1.eq_or_lt with g | g
    · exact .inl g.symm
    rcases hx.2.eq_or_lt with g' | g'
    · exact .inr g'
    exact absurd hx' (h.notMem_sides ⟨g, g'⟩)
  by_cases hside : c s ∈ stripSides k
  · rcases hend s hs hside with rfl | rfl <;> rcases hend t ht (he ▸ hside) with rfl | rfl <;>
      first
      | rfl
      | exact absurd he hnull
      | exact absurd he.symm hnull
  · obtain ⟨j, hj, -, hjt, -⟩ := h.eq_of_meet hγ h (x := s) (y := t)
      ⟨lt_of_le_of_ne hs.1 fun g => hside (g ▸ h.left_mem),
        lt_of_le_of_ne hs.2 fun g => hside (g ▸ h.right_mem)⟩
      ⟨lt_of_le_of_ne ht.1 fun g => hside (he ▸ g ▸ h.left_mem),
        lt_of_le_of_ne ht.2 fun g => hside (he ▸ g ▸ h.right_mem)⟩ he
    have : (j : ℝ) = 0 := by linarith
    rw [hjt, this, add_zero]

omit [T2Space M] in
/-- An end of an arc over a gap of an edge. -/
theorem IsBandArc.end_of_gap (h : F.IsBandArc γ k u w c e) {t : ℝ} (ht : t ∈ Icc u w) {r : Bool}
    {ψ : ℝ} {n : ℤ} (he : e t = (edgeX k r, ψ)) (hψ : ψ - n ∈ Ioo (3 / 4 : ℝ) (5 / 4)) :
    c t ∉ spots ∧ (c t).re = edgeX k r ∧ ⌊(c t).im⌋ = n ∧ (liftPoint (c t)).2 = ψ := by
  have hre : (c t).re = edgeX k r := by rw [← h.fst_eq t ht, he]
  have hns : c t ∉ spots := fun ⟨m, l, hm, hl⟩ => by
    have hb := sub_mem_of_collapse_eq hm ((h.collapse_eq t ht).trans hl)
    rw [he] at hb
    obtain ⟨h1, h2⟩ := hb
    rcases lt_trichotomy l n with g | rfl | g
    · have : (l : ℝ) + 1 ≤ n := by exact_mod_cast g
      linarith [hψ.1]
    · linarith [hψ.1]
    · have : (n : ℝ) + 1 ≤ l := by exact_mod_cast g
      linarith [hψ.2]
  have hlift : (liftPoint (c t)).2 = ψ := by rw [← h.eq_liftPoint ht hns, he]
  refine ⟨hns, hre, ?_, hlift⟩
  have hb := liftPoint_sub_mem (hre.trans (edgeX_eq k r))
    (isGap_of_notMem_spots (hre.trans (edgeX_eq k r)) hns)
  rw [hlift] at hb
  have h1 : ((⌊(c t).im⌋ - n : ℤ) : ℝ) < 1 := by push_cast; linarith [hb.1, hψ.2]
  have h2 : (-1 : ℝ) < ((⌊(c t).im⌋ - n : ℤ) : ℝ) := by push_cast; linarith [hb.2, hψ.1]
  have h1' : ⌊(c t).im⌋ - n < 1 := by exact_mod_cast h1
  have h2' : -1 < ⌊(c t).im⌋ - n := by exact_mod_cast h2
  omega

omit [T2Space M] in
/-- Inside a passage the circle is off the bottom circle. -/
theorem IsPassage.notMem_disc (h : F.IsPassage γ k u w c) {t : ℝ} (ht : t ∈ Ioo u w) :
    (γ t : M) ∉ D := by
  rw [← h.lift t ht]
  exact (F.chart_mem (h.notMem_spots ht)).2

omit [T2Space M] in
/-- Inside a passage the circle is off the dividing circle. -/
theorem IsPassage.notMem_dividing (h : F.IsPassage γ k u w c) {t : ℝ} (ht : t ∈ Ioo u w) :
    (γ t : M) ∉ D' := by
  rw [← h.lift t ht, F.chart_mem_dividing _ (h.notMem_spots ht)]
  rintro ⟨m, hm⟩
  obtain ⟨h1, h2⟩ := h.re_mem t ht
  rw [hm] at h1 h2
  have e1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
  have e2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith)
  omega

/-- An arc across with the height `ψ` on the left and `ψ'` on the right. -/
def HasArcAcross (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (u w ψ ψ' : ℝ) : Prop :=
  ∃ c e, F.IsBandArc γ k u w c e ∧
    (e u = (edgeX k false, ψ) ∧ e w = (edgeX k true, ψ') ∨
      e u = (edgeX k true, ψ') ∧ e w = (edgeX k false, ψ))

/-- The two passages of a piece of winding zero, moved into the strip `k`: the level `d` from the
gap with the height `h₀` to a slit, and `d - 1` from the slit with the height `hs` to the gap with
the height `h₁`. -/
structure IsCutPair (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k d : ℤ) (h₀ h₁ hs a t b : ℝ) :
    Prop where
  left_mem : h₀ ∈ Ioo (3 / 4 : ℝ) (5 / 4)
  right_mem : h₁ ∈ Ioo (3 / 4 : ℝ) (5 / 4)
  slit_mem : hs ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  lt_left : a < t
  lt_right : t < b
  mem_disc : (γ t : M) ∈ D
  arcs : F.HasArcAcross γ k a t h₀ (hs + d) ∧ F.HasArcAcross γ k t b hs (h₁ + (d - 1)) ∨
    F.HasArcAcross γ k t b h₀ (hs + d) ∧ F.HasArcAcross γ k a t hs (h₁ + (d - 1))

omit [T2Space M] in
/-- An arc of the unit strip over an arc across. -/
theorem HasArcAcross.exists_stripArc (hγ : IsCrossingCircle (D := D) γ) {ψ ψ' : ℝ}
    (h : F.HasArcAcross γ k u w ψ ψ') :
    ∃ (c : ℝ → ℂ) (e : ℝ → ℝ × ℝ) (A₀ : ℝ → ℂ), F.IsBandArc γ k u w c e ∧ IsStripArc A₀ ∧
      (A₀ 0).im = ψ ∧ (A₀ 1).im = ψ' ∧ A₀ '' Icc 0 1 ⊆ bandCoord k '' (e '' Icc u w) := by
  obtain ⟨c, e, he, hends⟩ := h
  have hnull : c u ≠ c w := fun g => by
    have hf : (e u).1 = (e w).1 := by
      rw [he.fst_eq u (left_mem_Icc.2 he.lt.le), he.fst_eq w (right_mem_Icc.2 he.lt.le), g]
    rcases hends with ⟨g0, g1⟩ | ⟨g0, g1⟩ <;> rw [g0, g1] at hf
    exacts [Bool.false_ne_true (edgeX_ne k hf), Bool.false_ne_true (edgeX_ne k hf.symm)]
  obtain ⟨φ, hφc, hφ, hφi, hφI, h0, h1⟩ : ∃ φ : ℝ → ℝ, Continuous φ ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, φ x ∈ Ioo u w) ∧ Injective φ ∧ MapsTo φ (Icc 0 1) (Icc u w) ∧
      e (φ 0) = (edgeX k false, ψ) ∧ e (φ 1) = (edgeX k true, ψ') := by
    have hlt := he.lt
    rcases hends with ⟨g0, g1⟩ | ⟨g0, g1⟩
    · refine ⟨fun x => u + (w - u) * x, by fun_prop, fun x hx => ?_, fun x y g => ?_,
        fun x hx => ?_, by simpa using g0, by simpa using g1⟩
      · constructor <;> nlinarith [hx.1, hx.2]
      · exact mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (add_left_cancel g)
      · constructor <;> nlinarith [hx.1, hx.2]
    · refine ⟨fun x => w - (w - u) * x, by fun_prop, fun x hx => ?_, fun x y g => ?_,
        fun x hx => ?_, by simpa using g1, by simpa using g0⟩
      · constructor <;> nlinarith [hx.1, hx.2]
      · exact mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (sub_right_inj.1 g)
      · constructor <;> nlinarith [hx.1, hx.2]
  refine ⟨c, e, fun x => bandCoord k (e (φ x)), he, ⟨(continuous_bandCoord k).comp_continuousOn
    (he.continuousOn_arc.comp hφc.continuousOn hφI), fun x hx y hy g => ?_, ?_, ?_, fun x hx => ?_⟩,
    by simp [bandCoord, h0], by simp [bandCoord, h1], ?_⟩
  · have g' := bandCoord_injective k g
    refine hφi (he.toIsPassage.injOn hγ hnull (hφI hx) (hφI hy) (Complex.ext ?_ ?_))
    · rw [← he.fst_eq _ (hφI hx), g', he.fst_eq _ (hφI hy)]
    · rw [← he.collapse_eq _ (hφI hx), ← he.collapse_eq _ (hφI hy), ← he.fst_eq _ (hφI hx), g',
        he.fst_eq _ (hφI hy)]
  · simp only [h0, bandCoord_edge, Bool.false_eq_true, if_false]
  · simp only [h1, bandCoord_edge, if_true]
  · obtain ⟨g, g'⟩ := he.re_mem _ (hφ x hx)
    have hre := he.fst_eq _ (Ioo_subset_Icc_self (hφ x hx))
    simp only [bandCoord, hre]
    constructor <;> linarith
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, hφI hx, rfl⟩, rfl⟩

namespace IsCutPair

variable {d : ℤ} {h₀ h₁ hs a t b : ℝ} (hP : F.IsCutPair γ k d h₀ h₁ hs a t b)
include hP

/-- **Another passage is in one cell**: the points of the edges at its ends are in one. -/
theorem exists_inCell (hT : F.IsTautCircle γ) (h : F.IsBandArc γ k u w c e)
    (hne : ∀ j : ℤ, u ≠ a + j ∧ u ≠ t + j) :
    (∃ high m, ∀ τ, τ = u ∨ τ = w → ∀ r, (e τ).1 = edgeX k r →
      (edgePoint r (if r then h₁ else h₀) hs (e τ).2).InCell d high m) ∧
      ∀ τ, τ = u ∨ τ = w → ∀ n : ℤ,
        e τ ≠ (edgeX k false, h₀ + n) ∧ e τ ≠ (edgeX k true, h₁ + (d - 1) + n) := by
  obtain ⟨uA, wA, uB, wB, hA, hB, hA', hB'⟩ : ∃ uA wA uB wB : ℝ,
      F.HasArcAcross γ k uA wA h₀ (hs + d) ∧ F.HasArcAcross γ k uB wB hs (h₁ + (d - 1)) ∧
        (uA = a ∨ uA = t) ∧ (uB = a ∨ uB = t) := by
    rcases hP.arcs with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [⟨a, t, t, b, g, g', .inl rfl, .inr rfl⟩, ⟨t, b, a, t, g, g', .inr rfl, .inl rfl⟩]
  have hγ := hT.isCrossingCircle
  obtain ⟨cA, eA, PA, hAe, hAs, hA0, hA1, hAi⟩ := hA.exists_stripArc hγ
  obtain ⟨cB, eB, PB, hBe, hBs, hB0, hB1, hBi⟩ := hB.exists_stripArc hγ
  set P := bandCoord k '' (e '' Icc u w)
  -- neither translate meets the passage
  have hd : ∀ {u₀ w₀ : ℝ} {c₀ : ℝ → ℂ} {e₀ : ℝ → ℝ × ℝ} {S : ℝ → ℂ}, F.IsBandArc γ k u₀ w₀ c₀ e₀ →
      (u₀ = a ∨ u₀ = t) → S '' Icc 0 1 ⊆ bandCoord k '' (e₀ '' Icc u₀ w₀) → ∀ n : ℤ,
      Disjoint (stripShift n S '' Icc 0 1) P := by
    intro u₀ w₀ c₀ e₀ S h₀' hu₀ hS n
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, hye⟩
    obtain ⟨_, ⟨s, hs', rfl⟩, hse⟩ := hS (mem_image_of_mem S hx)
    have he : ((e₀ s).1, (e₀ s).2 + n) = e y := bandCoord_injective k <| by
      rw [hye, stripShift, ← hse]
      exact Complex.ext (by simp [bandCoord]) (by simp [bandCoord])
    obtain ⟨j, hj, -, -⟩ := (h₀'.add_height n).eq_of_meet hγ hT.cross_dividing h hs' hy he
    rcases hu₀ with rfl | rfl
    exacts [(hne j).1 hj, (hne j).2 hj]
  have hdA := hd hAe hA' hAi
  have hdB := hd hBe hB' hBi
  have hends : ∀ τ, τ = u ∨ τ = w → τ ∈ Icc u w := by
    rintro τ (rfl | rfl)
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  refine ⟨?_, fun τ hτ n => ⟨fun g => ?_, fun g => ?_⟩⟩
  · obtain ⟨r₀, hr₀⟩ := exists_edgeX_of_mem h.left_mem
    obtain ⟨r₁, hr₁⟩ := exists_edgeX_of_mem h.right_mem
    rw [← h.fst_eq u (left_mem_Icc.2 h.lt.le)] at hr₀
    rw [← h.fst_eq w (right_mem_Icc.2 h.lt.le)] at hr₁
    have hcr : ∀ {τ r}, (e τ).1 = edgeX k r → (bandCoord k (e τ)).re = if r then 1 else 0 :=
      fun {τ r} g => by rw [← bandCoord_edge k r (e τ).2, ← g]
    obtain ⟨high, m, hm, hm'⟩ := exists_inCell_of_disjoint hAs hBs hP.left_mem hP.right_mem
      hP.slit_mem hA0 hA1 hB0 hB1 (P := P)
      ((isCompact_Icc.image_of_continuousOn h.continuousOn_arc).image (continuous_bandCoord k))
      ((isPreconnected_Icc.image _ h.continuousOn_arc).image _
        (continuous_bandCoord k).continuousOn)
      (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨g, g'⟩ := mem_band.1 (h.mem_band hx)
        simp only [bandCoord]
        constructor <;> linarith)
      hdA hdB (mem_image_of_mem _ (mem_image_of_mem e (hends u (.inl rfl))))
      (mem_image_of_mem _ (mem_image_of_mem e (hends w (.inr rfl)))) (hcr hr₀) (hcr hr₁)
    refine ⟨high, m, fun τ hτ r hr => ?_⟩
    rcases hτ with rfl | rfl
    · obtain rfl := edgeX_ne k (hr.symm.trans hr₀)
      exact hm
    · obtain rfl := edgeX_ne k (hr.symm.trans hr₁)
      exact hm'
  · refine disjoint_left.1 (hdA n) ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      (mem_image_of_mem _ (mem_image_of_mem e (hends τ hτ)))
    rw [g]
    exact Complex.ext (by simp [hAs.left, bandCoord, edgeX_false]; ring)
      (by simp [hA0, bandCoord])
  · refine disjoint_left.1 (hdB n) ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
      (mem_image_of_mem _ (mem_image_of_mem e (hends τ hτ)))
    rw [g]
    exact Complex.ext (by simp [hBs.right, bandCoord, edgeX_true]; ring)
      (by simp [hB1, bandCoord])

/-- A time of an end of the pair is not the start of a passage between gaps. -/
theorem ne_of_gaps (hT : F.IsTautCircle γ) (h : F.IsPassage γ k u w c) (hu : c u ∉ spots)
    (hw : c w ∉ spots) (j : ℤ) : u ≠ a + j ∧ u ≠ t + j := by
  have hγ := hT.isCrossingCircle
  have hD : (γ (t + j) : M) ∈ D := by rw [hγ.apply_add_int]; exact hP.mem_disc
  refine ⟨fun g => ?_, fun g => (F.chart_mem hu).2 ?_⟩
  · obtain ⟨ψ, ψ', c₀, e₀, hb, -⟩ : ∃ ψ ψ', F.HasArcAcross γ k a t ψ ψ' :=
      hP.arcs.elim (fun f => ⟨_, _, f.1⟩) fun f => ⟨_, _, f.2⟩
    have hwD : (γ w : M) ∈ D' ∧ (γ w : M) ∉ D := by
      obtain ⟨r, hr⟩ := exists_edgeX_of_mem h.right_mem
      rw [h.eq_chart_end (.inr rfl) hw, F.chart_mem_dividing _ hw]
      exact ⟨⟨_, hr.trans (edgeX_eq k r)⟩, (F.chart_mem hw).2⟩
    rcases lt_trichotomy w (t + j) with f | rfl | f
    · refine hb.toIsPassage.notMem_dividing (t := w - j) ⟨by linarith [h.lt], by linarith⟩ ?_
      rw [← hγ.apply_add_int (w - j) j, sub_add_cancel]
      exact hwD.1
    · exact hwD.2 hD
    · exact h.notMem_disc ⟨by linarith [hP.lt_left], f⟩ hD
  · rw [← g] at hD
    rwa [h.eq_chart_end (.inl rfl) hu] at hD

/-- **The levels beside the thresholds**: a passage of the level `d` is above the left threshold
and below the right one, one of the level `d - 1` the other way round. -/
theorem lt_of_level (hT : F.IsTautCircle γ) {y z : ℝ} (hyz : (y, z) ∈ F.crossingEnds γ k)
    (hy : IsGap y) (hz : IsGap z) {high : Bool}
    (hl : ⌊z⌋ = ⌊y⌋ + if high then d else d - 1) :
    let φ := fun (r : Bool) (x : ℝ) => (liftPoint ⟨edgeX k r, x⟩).2 - ⌊x⌋
    if high then h₀ < φ false y ∧ φ true z < h₁ else φ false y < h₀ ∧ h₁ < φ true z := by
  intro φ
  obtain ⟨u, w, c, hc, hends⟩ := hyz
  obtain ⟨e, he⟩ := hc.exists_bandArc
  have hnu : c u ∉ spots ∧ c w ∉ spots := by
    rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g']
    exacts [⟨notMem_spots_of_isGap hy, notMem_spots_of_isGap hz⟩,
      ⟨notMem_spots_of_isGap hz, notMem_spots_of_isGap hy⟩]
  obtain ⟨⟨hh, m, hcell⟩, hne⟩ := hP.exists_inCell hT he (hP.ne_of_gaps hT hc hnu.1 hnu.2)
  have hend : ∀ r : Bool, ∀ x : ℝ, IsGap x →
      (c u = ⟨edgeX k r, x⟩ ∨ c w = ⟨edgeX k r, x⟩) →
      (⟨r, false, ⌊x⌋, decide ((if r then h₁ else h₀) < φ r x)⟩ : EdgePoint).InCell d hh m ∧
      (r = false → φ r x ≠ h₀) ∧ (r = true → φ r x ≠ h₁) := by
    intro r x hx hcx
    obtain ⟨τ, hτ, hτI, hcτ⟩ : ∃ τ, (τ = u ∨ τ = w) ∧ τ ∈ Icc u w ∧ c τ = ⟨edgeX k r, x⟩ :=
      hcx.elim (fun g => ⟨u, .inl rfl, left_mem_Icc.2 hc.lt.le, g⟩)
        fun g => ⟨w, .inr rfl, right_mem_Icc.2 hc.lt.le, g⟩
    have heτ : e τ = (edgeX k r, φ r x + ⌊x⌋) := by
      rw [he.eq_liftPoint hτI (hcτ ▸ notMem_spots_of_isGap hx), hcτ]
      simp [φ, liftPoint]
    have hmem : φ r x ∈ Ioo (3 / 4 : ℝ) (5 / 4) :=
      liftPoint_sub_mem (z := ⟨edgeX k r, x⟩) (edgeX_eq k r) hx
    have h := hcell τ hτ r (by rw [heτ])
    rw [heτ, edgePoint_of_gap (n := ⌊x⌋) (by rwa [add_sub_cancel_right])
      (b := decide ((if r then h₁ else h₀) < φ r x)) (by simp)] at h
    refine ⟨h, fun g g' => ?_, fun g g' => ?_⟩ <;> subst g
    · exact (hne τ hτ ⌊x⌋).1 (by rw [heτ, g'])
    · exact (hne τ hτ (⌊x⌋ - (d - 1))).2 (by rw [heτ, g']; push_cast; ring_nf)
  obtain ⟨c0, n0, -⟩ := hend false y hy (hends.elim (fun g => .inl g.1) fun g => .inr g.2)
  obtain ⟨c1, -, n1⟩ := hend true z hz (hends.elim (fun g => .inr g.2) fun g => .inl g.1)
  have n0 := n0 rfl
  have n1 := n1 rfl
  simp only [if_true, Bool.false_eq_true, if_false] at c0 c1
  cases hh <;> simp [EdgePoint.InCell] at c0 c1 <;> obtain ⟨rfl, c0⟩ := c0 <;>
    obtain ⟨c1', c1⟩ := c1 <;> rw [c1'] at hl <;> cases high <;> simp at hl ⊢ <;>
    first
    | omega
    | exact ⟨lt_of_le_of_ne c0 n0, c1⟩
    | exact ⟨c0, lt_of_le_of_ne c1 n1⟩

end IsCutPair

namespace IsTautCircle

variable (hT : F.IsTautCircle γ)
include hT

omit [T2Space M] hT in
/-- A passage in a strip of the part moved into the strip `k` with the height of a spot there. -/
private theorem exists_moved {k₁ : ℤ} (hk : stripPart k₁ = stripPart k)
    (h : F.IsPassage γ k₁ u w c) {τ : ℝ} (hs : c τ ∈ spots) (N : ℤ) :
    ∃ c', F.IsPassage γ k u w c' ∧ (c' τ).im = N ∧ ∀ x y : ℝ,
      2 * ((c' y).re - (c' x).re) = 2 * ((c y).re - (c x).re) ∧
        (c' x ∈ spots ↔ c x ∈ spots) := by
  obtain ⟨m, rfl⟩ := exists_eq_add_two_mul hk
  obtain ⟨-, l, -, hl⟩ := hs
  have h' := h.add_lattice (-m) (N - l)
  rw [show k + 2 * m + 2 * -m = k by ring] at h'
  refine ⟨_, h', by simp [hl], fun x y => ⟨by simp, ?_⟩⟩
  have key : ∀ {z : ℂ} (i j : ℤ), z ∈ spots → z + (i + j * Complex.I) ∈ spots :=
    fun i j ⟨p, q, hp, hq⟩ => ⟨p + 2 * i, q + j, by simp [hp]; ring, by simp [hq]⟩
  refine ⟨fun g => ?_, key _ _⟩
  have := key m (l - N) g
  rwa [add_assoc, show ((-m : ℤ) : ℂ) + ((N - l : ℤ) : ℂ) * Complex.I +
    ((m : ℂ) + ((l - N : ℤ) : ℂ) * Complex.I) = 0 by push_cast; ring, add_zero] at this

/-- **The two passages of a piece of winding zero.** -/
theorem exists_cutPair {i : Fin 3} (hi : stripPart k = i) {W : M → Circle}
    {G : M → Circle × Circle} {R : M → ℝ} (hM : F.IsPartMap i W G R) (hβ : β i = 2)
    (hcop : IsCoprime (α i) (β i)) {d : ℤ} (hd : HasLevel (F.crossingEnds γ k) d)
    (hd' : HasLevel (F.crossingEnds γ k) (d - 1)) {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hlen : b ≤ a + 1)
    (hW : HasWinding W (fun t => (γ t : M)) a b 0) :
    ∃ h₀ h₁ hs t, F.IsCutPair γ k d h₀ h₁ hs a t b := by
  have hi0 : i ≠ 0 := by rw [← hi]; unfold stripPart; split_ifs <;> decide
  obtain ⟨σ, hσ, t, k₁, c, k₂, c', hc, hc', hk₁, hk₂, h0, h1, h2, h3, e1, e2⟩ :=
    hT.exists_crossings_of_winding_zero hi0 hM hi hd' (by rwa [sub_add_cancel]) hβ hcop hpiece
      hlen hW
  have hD := hc.mem_disc_of_spot (.inr rfl) h1
  have hD' : (γ t : M) ∉ D' := hT.triple t hD
  -- the passage from a left gap to a right spot, and the one from a left spot to a right gap
  obtain ⟨uA, wA, cA, uB, wB, cB, hA, hB, hAσ, hBσ, hord⟩ :
      ∃ uA wA cA uB wB cB, F.IsPassage γ k uA wA cA ∧ F.IsPassage γ k uB wB cB ∧
        (∃ y, IsGap y ∧ (cA uA = ⟨edgeX k false, y⟩ ∧ cA wA = ⟨edgeX k true, d⟩ ∧ wA = t ∨
          cA uA = ⟨edgeX k true, d⟩ ∧ cA wA = ⟨edgeX k false, y⟩ ∧ uA = t)) ∧
        (∃ z, IsGap z ∧ (cB uB = ⟨edgeX k false, ((0 : ℤ) : ℝ)⟩ ∧ cB wB = ⟨edgeX k true, z⟩ ∧
            uB = t ∨
          cB uB = ⟨edgeX k true, z⟩ ∧ cB wB = ⟨edgeX k false, ((0 : ℤ) : ℝ)⟩ ∧ wB = t)) ∧
        (uA = a ∧ wA = t ∧ uB = t ∧ wB = b ∨ uA = t ∧ wA = b ∧ uB = a ∧ wB = t) := by
    have hside : ∀ {p q : ℝ} {e : ℝ → ℂ}, F.IsPassage γ k p q e → 2 * ((e q).re - (e p).re) = σ →
        (e p).re = edgeX k (decide (σ = -1)) ∧ (e q).re = edgeX k (decide (σ = 1)) := by
      intro p q e he hs
      rcases he.left_mem with g | g <;> rcases he.right_mem with g' | g' <;>
        rcases hσ with rfl | rfl <;> rw [g, g'] at hs ⊢ <;> simp at hs <;>
        first
        | exact ⟨rfl, rfl⟩
        | (exfalso; linarith)
    have hgap : ∀ {z : ℂ} {r : Bool}, z.re = edgeX k r → z ∉ spots → IsGap z.im :=
      fun {z r} hr hz => isGap_of_notMem_spots (hr.trans (edgeX_eq k r)) hz
    rcases hσ with rfl | rfl
    · obtain ⟨e, he, hen, hes⟩ := exists_moved (hk₁.trans hi.symm) hc h1 d
      obtain ⟨e', he', hen', hes'⟩ := exists_moved (hk₂.trans hi.symm) hc' h2 0
      obtain ⟨g0, g1⟩ := hside he (by rw [(hes a t).1, e1])
      obtain ⟨g2, g3⟩ := hside he' (by rw [(hes' t b).1, e2])
      simp only [Int.reduceNeg, reduceCtorEq, decide_false, decide_true] at g0 g1 g2 g3
      exact ⟨a, t, e, t, b, e', he, he', ⟨_, hgap g0 (mt (hes a a).2.1 h0),
        .inl ⟨Complex.ext g0 rfl, Complex.ext g1 hen, rfl⟩⟩, ⟨_, hgap g3 (mt (hes' b b).2.1 h3),
        .inl ⟨Complex.ext g2 hen', Complex.ext g3 rfl, rfl⟩⟩, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨e, he, hen, hes⟩ := exists_moved (hk₁.trans hi.symm) hc h1 0
      obtain ⟨e', he', hen', hes'⟩ := exists_moved (hk₂.trans hi.symm) hc' h2 d
      obtain ⟨g0, g1⟩ := hside he (by rw [(hes a t).1, e1])
      obtain ⟨g2, g3⟩ := hside he' (by rw [(hes' t b).1, e2])
      simp only [Int.reduceNeg, reduceCtorEq, decide_false, decide_true] at g0 g1 g2 g3
      exact ⟨t, b, e', a, t, e, he', he, ⟨_, hgap g3 (mt (hes' b b).2.1 h3),
        .inr ⟨Complex.ext g2 hen', Complex.ext g3 rfl, rfl⟩⟩, ⟨_, hgap g0 (mt (hes a a).2.1 h0),
        .inr ⟨Complex.ext g0 rfl, Complex.ext g1 hen, rfl⟩⟩, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨eA, heA⟩ := hA.exists_bandArc
  obtain ⟨eB, heB⟩ := hB.exists_bandArc
  obtain ⟨y, hy, hAe⟩ := hAσ
  obtain ⟨z, hz, hBe⟩ := hBσ
  have hS := hT.isStripRel k
  -- the gaps of the levels
  have hyf : ⌊y⌋ = 0 := by
    have hp : (y, ((d : ℤ) : ℝ)) ∈ F.crossingEnds γ k := ⟨uA, wA, cA, hA,
      hAe.imp (fun g => ⟨g.1, g.2.1⟩) fun g => ⟨g.1, g.2.1⟩⟩
    have hswap : ∀ l, HasLevel (F.crossingEnds γ k) l →
        HasLevel (Prod.swap ⁻¹' F.crossingEnds γ k) (-l) := fun l ⟨q, hq, g1, g2, hl⟩ =>
      ⟨q.swap, by simpa using hq, g2, g1, by simp [hl]⟩
    have m1 := hS.swap.mem_Ioo_of_level (hswap _ hd) (p := (((d : ℤ) : ℝ), y)) hp (n := d) rfl
    have m2 := hS.swap.mem_Ioo_of_level (hswap _ hd') (p := (((d : ℤ) : ℝ), y)) hp (n := d) rfl
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_one] at m1 m2
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> push_cast <;> linarith [m1.2, m2.1]
  have hzf : ⌊z⌋ = d - 1 := by
    have hp : ((((0 : ℤ) : ℝ)), z) ∈ F.crossingEnds γ k := ⟨uB, wB, cB, hB,
      hBe.imp (fun g => ⟨g.1, g.2.1⟩) fun g => ⟨g.1, g.2.1⟩⟩
    have m1 := hS.mem_Ioo_of_level hd hp (n := 0) rfl
    have m2 := hS.mem_Ioo_of_level hd' hp (n := 0) rfl
    simp only [Int.cast_zero, Int.cast_sub, Int.cast_one] at m1 m2
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩ <;> push_cast <;> linarith [m1.1, m2.2]
  -- the places on the slit
  have htA : t ∈ Icc uA wA := by
    rcases hAe with ⟨-, -, g⟩ | ⟨-, -, g⟩ <;> rw [← g]
    exacts [right_mem_Icc.2 hA.lt.le, left_mem_Icc.2 hA.lt.le]
  have htB : t ∈ Icc uB wB := by
    rcases hBe with ⟨-, -, g⟩ | ⟨-, -, g⟩ <;> rw [← g]
    exacts [left_mem_Icc.2 hB.lt.le, right_mem_Icc.2 hB.lt.le]
  have hcA : cA t = ⟨edgeX k true, d⟩ := by
    rcases hAe with ⟨-, g, f⟩ | ⟨g, -, f⟩ <;> rw [← f, g]
  have hcB : cB t = ⟨edgeX k false, ((0 : ℤ) : ℝ)⟩ := by
    rcases hBe with ⟨g, -, f⟩ | ⟨-, g, f⟩ <;> rw [← f, g]
  have hsp : ∀ (r : Bool) (n : ℤ), (⟨edgeX k r, n⟩ : ℂ) ∈ spots := fun r n =>
    ⟨_, n, edgeX_eq k r, rfl⟩
  have hsA := heA.sub_mem htA (hcA ▸ hsp _ _) hD'
  have hsB := heB.sub_mem htB (hcB ▸ hsp _ _) hD'
  rw [hcA] at hsA
  rw [hcB] at hsB
  simp only [Int.cast_zero, sub_zero] at hsA hsB
  have hsAB : (eA t).2 - d = (eB t).2 := by
    have hf := eq_of_bandMap_eq (F := F) (j := k) (j' := k) (m := 0) (by ring) (q := eA t)
      (q' := eB t) ?_ ?_ (by rw [heA.lift_band t htA, heB.lift_band t htB])
    · rw [Int.fract, Int.fract, Int.floor_eq_iff.2 (⟨by linarith [hsA.1], by linarith [hsA.2]⟩ :
        (d : ℝ) ≤ (eA t).2 ∧ (eA t).2 < d + 1), Int.floor_eq_iff.2 (⟨by simp; linarith [hsB.1],
          by simp; linarith [hsB.2]⟩ : ((0 : ℤ) : ℝ) ≤ (eB t).2 ∧ (eB t).2 < (0 : ℤ) + 1)] at hf
      simpa using hf
    · rw [show eA t = ((cA t).re, (eA t).2) from Prod.ext (heA.fst_eq t htA) rfl,
        ← collapse_mem_spots_iff, heA.collapse_eq t htA, hcA]
      exact hsp true d
    · rw [show eB t = ((cB t).re, (eB t).2) from Prod.ext (heB.fst_eq t htB) rfl,
        ← collapse_mem_spots_iff, heB.collapse_eq t htB, hcB]
      exact hsp false 0
  have hgapA : ∀ τ ∈ Icc uA wA, cA τ = ⟨edgeX k false, y⟩ →
      eA τ = (edgeX k false, (liftPoint ⟨edgeX k false, y⟩).2) := fun τ hτ g => by
    rw [heA.eq_liftPoint hτ (g ▸ notMem_spots_of_isGap hy), g]; rfl
  have hgapB : ∀ τ ∈ Icc uB wB, cB τ = ⟨edgeX k true, z⟩ →
      eB τ = (edgeX k true, (liftPoint ⟨edgeX k true, z⟩).2) := fun τ hτ g => by
    rw [heB.eq_liftPoint hτ (g ▸ notMem_spots_of_isGap hz), g]; rfl
  have hym := liftPoint_sub_mem (z := ⟨edgeX k false, y⟩) (edgeX_eq k false) hy
  have hzm := liftPoint_sub_mem (z := ⟨edgeX k true, z⟩) (edgeX_eq k true) hz
  rw [hyf] at hym
  rw [hzf] at hzm
  simp only [Int.cast_zero, sub_zero] at hym
  push_cast at hzm
  have hlt : a < t ∧ t < b := ⟨hc.lt, hc'.lt⟩
  refine ⟨(liftPoint ⟨edgeX k false, y⟩).2, (liftPoint ⟨edgeX k true, z⟩).2 - ((d : ℝ) - 1),
    (eB t).2, t, hym, hzm, hsB, hlt.1, hlt.2, hD, ?_⟩
  have aA : F.HasArcAcross γ k uA wA (liftPoint ⟨edgeX k false, y⟩).2 ((eB t).2 + d) := by
    refine ⟨cA, eA, heA, ?_⟩
    have hs : eA t = (edgeX k true, (eB t).2 + d) :=
      Prod.ext (by rw [heA.fst_eq t htA, hcA]) (by linarith)
    rcases hAe with ⟨g, -, rfl⟩ | ⟨-, g, rfl⟩
    exacts [.inl ⟨hgapA _ (left_mem_Icc.2 hA.lt.le) g, hs⟩,
      .inr ⟨hs, hgapA _ (right_mem_Icc.2 hA.lt.le) g⟩]
  have aB : F.HasArcAcross γ k uB wB (eB t).2
      ((liftPoint ⟨edgeX k true, z⟩).2 - ((d : ℝ) - 1) + (d - 1)) := by
    refine ⟨cB, eB, heB, ?_⟩
    rw [sub_add_cancel]
    have hs : eB t = (edgeX k false, (eB t).2) := Prod.ext (by rw [heB.fst_eq t htB, hcB]) rfl
    rcases hBe with ⟨-, g, rfl⟩ | ⟨g, -, rfl⟩
    exacts [.inl ⟨hs, hgapB _ (right_mem_Icc.2 hB.lt.le) g⟩,
      .inr ⟨hgapB _ (left_mem_Icc.2 hB.lt.le) g, hs⟩]
  rcases hord with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  exacts [.inl ⟨aA, aB⟩, .inr ⟨aA, aB⟩]

end IsTautCircle

end LevelFrame

end Manifold3.SeifertIsotopy

end
