/-
The passages of a circle as arcs of a blown-up strip.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Passages
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripBand
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripEnds
import Mathlib.Topology.ExtendFrom

/-!
# The arcs of passages

With the spots blown up a passage through a strip becomes an arc of the band: an end at a spot
is the place on the slit of the direction in which the circle crosses, and lies inside the slit
as the circle misses the meeting points of the two discs. Two arcs that meet in the band are one
passage.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsBandArc`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.exists_bandArc`
* `Manifold3.SeifertIsotopy.LevelFrame.IsBandArc.eq_of_meet`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup

/-- A height over a spot lies on its slit. -/
theorem sub_mem_of_collapse_eq {x ψ : ℝ} {m n : ℤ} (hx : x = m / 2) (h : collapse x ψ = n) :
    ψ - n ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hs : (x, ψ) ∈ slits := (collapse_mem_spots_iff x ψ).1 ⟨m, n, hx, h⟩
  have hv := (cos_nonpos_iff ψ).1 hs.2
  have hw : width x = 0 := (width_eq_zero_iff x).2 ⟨m, hx⟩
  rw [collapse, hw, stretch_zero_left, clamp_of_mem hv] at h
  have hf : (⌊ψ⌋ : ℝ) = n := by linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  rw [Int.fract, hf] at h1 h2
  constructor <;> linarith

/-- The height over a point of a gap lies between the slits. -/
theorem liftPoint_sub_mem {z : ℂ} {m : ℤ} (hm : z.re = m / 2) (hz : IsGap z.im) :
    (liftPoint z).2 - ⌊z.im⌋ ∈ Ioo (3 / 4 : ℝ) (5 / 4) := by
  have hw : width z.re = 0 := (width_eq_zero_iff _).2 ⟨m, hm⟩
  have hend : ∀ (n : ℤ) {v : ℝ}, |v| ≤ 1 / 4 → collapse z.re (n + 1 / 2 + v) = n := by
    intro n v hv
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    rw [Blowup.collapse_of_mem _ _ (by linarith) (by linarith), hw, stretch_zero_left,
      clamp_of_mem hv]
    ring
  have hc := collapse_liftPoint z
  refine ⟨?_, ?_⟩
  · by_contra hle
    have h1 := (collapse_mono z.re (show (liftPoint z).2 ≤ ⌊z.im⌋ + 1 / 2 + 1 / 4 by linarith)).trans
      (hend _ (by norm_num)).le
    rw [hc] at h1
    exact absurd h1 (not_le.2 hz)
  · by_contra hle
    have h1 := (hend (⌊z.im⌋ + 1) (v := -(1 / 4)) (by norm_num)).ge.trans
      (collapse_mono z.re (show ((⌊z.im⌋ + 1 : ℤ) : ℝ) + 1 / 2 + -(1 / 4) ≤ (liftPoint z).2 by
        push_cast; linarith))
    rw [hc] at h1
    push_cast at h1
    linarith [Int.lt_floor_add_one z.im]

/-- On one vertical line a higher point has the higher lift. -/
theorem liftPoint_lt {z z' : ℂ} (hre : z.re = z'.re) (h : z.im < z'.im) :
    (liftPoint z).2 < (liftPoint z').2 := by
  by_contra hle
  have := collapse_mono z.re (not_lt.1 hle)
  rw [collapse_liftPoint, hre, collapse_liftPoint] at this
  linarith

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {u w u' w' : ℝ} {c c' : ℝ → ℂ}
  {e e' : ℝ → ℝ × ℝ}

omit [T2Space M] in
/-- A point of a slit over a spot on a side of a strip is known by its image. -/
theorem eq_of_bandMap_eq {j j' m : ℤ} (hj : j' = j + 2 * m) {q q' : ℝ × ℝ} (hq : q ∈ slits)
    (hq' : q' ∈ slits) (h : F.bandMap j q = F.bandMap j' q') :
    Int.fract q.2 = Int.fract q'.2 := by
  rw [bandMap, if_pos hq, bandMap, if_pos hq',
    show sideSpot j' false = sideSpot j false + ((m : ℂ) + (0 : ℤ) * Complex.I) from
      Complex.ext (by simp [sideSpot, hj]; ring) (by simp [sideSpot]),
    F.bank_add _ (sideSpot_mem _ _)] at h
  have he := F.injective_bank _ (sideSpot_mem j false) h
  obtain ⟨θ, hθ, hv⟩ := exists_bankHeight_eq ((cos_nonpos_iff q.2).1 hq.2)
  obtain ⟨θ', hθ', hv'⟩ := exists_bankHeight_eq ((cos_nonpos_iff q'.2).1 hq'.2)
  rw [← hv, ← hv', exp_slitAngle hθ, exp_slitAngle hθ'] at he
  rw [he, hv'] at hv
  linarith

omit [T2Space M] in
/-- A point of a slit off the dividing disc is inside it. -/
theorem fract_mem_of_bandMap {q : ℝ × ℝ} (hq : q ∈ slits) (hD : F.bandMap k q ∉ D') :
    Int.fract q.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ((cos_nonpos_iff q.2).1 hq.2)
  rw [bandMap, if_pos hq, F.bank_mem_dividing _ (sideSpot_mem _ _)] at hD
  have key : ∀ θ ∈ Icc (-(π / 2)) (π / 2), Real.cos θ = 0 →
      Int.fract q.2 - 1 / 2 ≠ bankHeight (Circle.exp θ) := fun θ hθ h0 e => hD (by
    rw [e, exp_slitAngle hθ, re_exp, h0])
  have hpi := Real.pi_pos
  have hhi := key (π / 2) ⟨by linarith, le_rfl⟩ Real.cos_pi_div_two
  have hlo := key (-(π / 2)) ⟨le_rfl, by linarith⟩ (by rw [Real.cos_neg, Real.cos_pi_div_two])
  rw [bankHeight_exp_half_pi] at hhi
  rw [bankHeight_exp_neg_half_pi] at hlo
  constructor
  · exact lt_of_le_of_ne (by linarith) fun g => hlo (by linarith)
  · exact lt_of_le_of_ne (by linarith) fun g => hhi (by linarith)

variable (F) in
/-- An arc of the band over a passage. -/
structure IsBandArc (γ : C(ℝ, L)) (k : ℤ) (u w : ℝ) (c : ℝ → ℂ) (e : ℝ → ℝ × ℝ) : Prop
    extends F.IsPassage γ k u w c where
  continuousOn_arc : ContinuousOn e (Icc u w)
  fst_eq : ∀ t ∈ Icc u w, (e t).1 = (c t).re
  collapse_eq : ∀ t ∈ Icc u w, collapse (c t).re (e t).2 = (c t).im
  lift_band : ∀ t ∈ Icc u w, F.bandMap k (e t) = γ t

omit [T2Space M] in
/-- A passage keeps to the closed strip. -/
theorem IsPassage.mem_spotStrip (h : F.IsPassage γ k u w c) {t : ℝ} (ht : t ∈ Icc u w) :
    c t ∈ spotStrip k := by
  rcases ht.1.eq_or_lt with rfl | h1
  · exact stripSides_subset_spotStrip k h.left_mem
  rcases ht.2.eq_or_lt with rfl | h2
  · exact stripSides_subset_spotStrip k h.right_mem
  exact Ioo_subset_Icc_self (h.re_mem t ⟨h1, h2⟩)

/-- The limit of the lifted passage at an end. -/
private theorem exists_end_limit (h : F.IsPassage γ k u w c) {τ : ℝ}
    (hτ : τ ∈ Icc u w) :
    ∃ y : ℝ × ℝ, Tendsto (fun t => liftPoint (c t)) (𝓝[Ioo u w] τ) (𝓝 y) ∧
      y.1 = (c τ).re ∧ collapse (c τ).re y.2 = (c τ).im ∧ F.bandMap k y = γ τ := by
  set l := 𝓝[Ioo u w] τ with hl
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo h.lt.ne]; exact hτ)
  have hc : Tendsto c l (𝓝 (c τ)) := ((h.continuousOn τ hτ).mono Ioo_subset_Icc_self).tendsto
  have hγ : Tendsto (fun t => (γ t : M)) l (𝓝 (γ τ : M)) :=
    ((continuous_subtype_val.comp γ.continuous).tendsto τ).mono_left nhdsWithin_le_nhds
  -- near the end the lift is in a compact part of the band
  set N := ⌊(c τ).im⌋
  set K := Icc ((k : ℝ) / 2) ((k + 1) / 2) ×ˢ Icc ((N : ℝ) - 3) (N + 4) with hK
  have hev : ∀ᶠ t in l, liftPoint (c t) ∈ K := by
    filter_upwards [self_mem_nhdsWithin, ((Complex.continuous_im.tendsto _).comp hc).eventually
      (Ioo_mem_nhds (show (N : ℝ) - 1 < (c τ).im by linarith [Int.floor_le (c τ).im])
        (show (c τ).im < N + 2 by linarith [Int.lt_floor_add_one (c τ).im]))] with t ht hb
    refine ⟨h.mem_spotStrip (Ioo_subset_Icc_self ht), ?_⟩
    have hb' : |collapse (c t).re (liftPoint (c t)).2 - (liftPoint (c t)).2| ≤ 2 := by
      obtain ⟨h1, h2⟩ := fract_sub_half_mem (liftPoint (c t)).2
      obtain ⟨h3, h4⟩ := stretch_mem (width_mem (c t).re) ⟨h1, h2.le⟩
      rw [collapse, abs_le]
      constructor <;> linarith [Int.floor_add_fract (liftPoint (c t)).2]
    rw [collapse_liftPoint, abs_le] at hb'
    obtain ⟨g1, g2⟩ := hb
    simp only [comp_apply] at g1 g2
    constructor <;> linarith [hb'.1, hb'.2]
  have hcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKb : K ⊆ band k := fun q hq => ⟨hq.1, trivial⟩
  -- every cluster point is over the end and has its image
  have hclus : ∀ y ∈ K, MapClusterPt y l (fun t => liftPoint (c t)) →
      y.1 = (c τ).re ∧ collapse (c τ).re y.2 = (c τ).im ∧ F.bandMap k y = γ τ := by
    intro y hy hy'
    set G := 𝓝[K] y ⊓ map (fun t => liftPoint (c t)) l with hG
    have hle : map (fun t => liftPoint (c t)) l ≤ 𝓟 K := le_principal_iff.2 hev
    have : G.NeBot := by
      rw [hG, nhdsWithin, inf_assoc, inf_eq_right.2 hle]
      exact hy'
    have hre : Tendsto (fun q : ℝ × ℝ => q.1) (map (fun t => liftPoint (c t)) l) (𝓝 (c τ).re) :=
      tendsto_map'_iff.2 (((Complex.continuous_re.tendsto _).comp hc).congr fun t => rfl)
    have h1 : y.1 = (c τ).re := tendsto_nhds_unique
      ((continuous_fst.continuousWithinAt.tendsto (x := y) (s := K)).mono_left inf_le_left)
      (hre.mono_left inf_le_right)
    refine ⟨h1, ?_, ?_⟩
    · rw [← h1]
      have him : Tendsto (fun q : ℝ × ℝ => collapse q.1 q.2)
          (map (fun t => liftPoint (c t)) l) (𝓝 (c τ).im) :=
        tendsto_map'_iff.2 (((Complex.continuous_im.tendsto _).comp hc).congr fun t =>
          (collapse_liftPoint (c t)).symm)
      exact tendsto_nhds_unique (l := G)
        ((continuous_collapse.continuousWithinAt.tendsto (x := y) (s := K)).mono_left inf_le_left)
        (him.mono_left inf_le_right)
    · refine tendsto_nhds_unique (l := G)
        (((F.continuousOn_bandMap k).mono hKb y hy).tendsto.mono_left inf_le_left)
        ((?_ : Tendsto (F.bandMap k) (map (fun t => liftPoint (c t)) l) (𝓝 (γ τ : M))).mono_left
          inf_le_right)
      refine tendsto_map'_iff.2 (hγ.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [comp_apply, F.bandMap_liftPoint (h.notMem_spots ht), h.lift t ht]
  obtain ⟨y, hy, hyc⟩ := hcomp.exists_mapClusterPt (f := l) (u := fun t => liftPoint (c t))
    (le_principal_iff.2 (mem_map.2 hev))
  obtain ⟨h1, h2, h3⟩ := hclus y hy hyc
  refine ⟨y, hcomp.tendsto_nhds_of_unique_mapClusterPt hev fun y' hy' hyc' => ?_, h1, h2, h3⟩
  obtain ⟨h1', h2', h3'⟩ := hclus y' hy' hyc'
  refine Prod.ext (h1'.trans h1.symm) ?_
  by_cases hs : y ∈ slits
  · by_cases hs' : y' ∈ slits
    · have hspot : c τ ∈ spots := by
        rw [show c τ = ⟨y.1, collapse y.1 y.2⟩ from Complex.ext h1.symm (by rw [h1, h2])]
        exact (collapse_mem_spots_iff _ _).2 hs
      obtain ⟨m, n, hm, hn⟩ := hspot
      have a := sub_mem_of_collapse_eq hm (h2.trans hn)
      have a' := sub_mem_of_collapse_eq hm (h2'.trans hn)
      have hf := eq_of_bandMap_eq (m := 0) (by ring) hs' hs (h3'.trans h3.symm)
      have e1 : ⌊y.2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [a.1], by linarith [a.2]⟩
      have e2 : ⌊y'.2⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [a'.1], by linarith [a'.2]⟩
      rw [Int.fract, Int.fract, e1, e2] at hf
      linarith
    · exact eq_of_collapse_eq (h2'.trans h2.symm) (by rwa [← h1'])
  · exact (eq_of_collapse_eq (h2.trans h2'.symm) (by rwa [← h1])).symm

/-- **The arc of a passage.** -/
theorem IsPassage.exists_bandArc (h : F.IsPassage γ k u w c) :
    ∃ e, F.IsBandArc γ k u w c e := by
  obtain ⟨yu, hu, hu1, hu2, hu3⟩ := exists_end_limit h (left_mem_Icc.2 h.lt.le)
  obtain ⟨yw, hw, hw1, hw2, hw3⟩ := exists_end_limit h (right_mem_Icc.2 h.lt.le)
  rw [nhdsWithin_Ioo_eq_nhdsGT h.lt] at hu
  rw [nhdsWithin_Ioo_eq_nhdsLT h.lt] at hw
  set f := fun t => liftPoint (c t)
  have hf : ContinuousOn f (Ioo u w) := fun t ht =>
    ((continuousAt_liftPoint (h.notMem_spots ht)).comp_continuousWithinAt
      ((h.continuousOn t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self))
  have h0 : extendFrom (Ioo u w) f u = yu := eq_lim_at_left_extendFrom_Ioo h.lt hu
  have h1 : extendFrom (Ioo u w) f w = yw := eq_lim_at_right_extendFrom_Ioo h.lt hw
  have hin : ∀ t ∈ Ioo u w, extendFrom (Ioo u w) f t = f t := fun t ht =>
    extendFrom_extends hf t ht
  have key : ∀ t ∈ Icc u w, (extendFrom (Ioo u w) f t).1 = (c t).re ∧
      collapse (c t).re (extendFrom (Ioo u w) f t).2 = (c t).im ∧
      F.bandMap k (extendFrom (Ioo u w) f t) = γ t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | g1
    · rw [h0]; exact ⟨hu1, hu2, hu3⟩
    rcases ht.2.eq_or_lt with rfl | g2
    · rw [h1]; exact ⟨hw1, hw2, hw3⟩
    rw [hin t ⟨g1, g2⟩]
    refine ⟨rfl, collapse_liftPoint (c t), ?_⟩
    rw [F.bandMap_liftPoint (h.notMem_spots ⟨g1, g2⟩), h.lift t ⟨g1, g2⟩]
  exact ⟨extendFrom (Ioo u w) f, h, continuousOn_Icc_extendFrom_Ioo hf hu hw,
    fun t ht => (key t ht).1, fun t ht => (key t ht).2.1, fun t ht => (key t ht).2.2⟩

namespace IsBandArc

variable (h : F.IsBandArc γ k u w c e)
include h

omit [T2Space M] in
theorem mem_band {t : ℝ} (ht : t ∈ Icc u w) : e t ∈ band k :=
  ⟨h.fst_eq t ht ▸ h.mem_spotStrip ht, trivial⟩

omit [T2Space M] in
/-- Off the spots the arc is the lift. -/
theorem eq_liftPoint {t : ℝ} (ht : t ∈ Icc u w) (hs : c t ∉ spots) : e t = liftPoint (c t) :=
  Prod.ext (h.fst_eq t ht) (eq_of_collapse_eq
    ((collapse_liftPoint _).trans (h.collapse_eq t ht).symm) (liftPoint_notMem hs)).symm

omit [T2Space M] in
/-- An end at a spot is inside the slit. -/
theorem sub_mem {t : ℝ} (ht : t ∈ Icc u w) (hs : c t ∈ spots) (hD : (γ t : M) ∉ D') :
    (e t).2 - (c t).im ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨m, n, hm, hn⟩ := hs
  have hb := sub_mem_of_collapse_eq hm ((h.collapse_eq t ht).trans hn)
  have hmem : e t ∈ slits := by
    rw [show e t = ((c t).re, (e t).2) from Prod.ext (h.fst_eq t ht) rfl,
      ← collapse_mem_spots_iff, h.collapse_eq t ht]
    exact ⟨m, n, hm, hn⟩
  have hfr := F.fract_mem_of_bandMap (k := k) hmem (by rw [h.lift_band t ht]; exact hD)
  rw [Int.fract, Int.floor_eq_iff.2 (⟨by linarith [hb.1], by linarith [hb.2]⟩ :
    (n : ℝ) ≤ (e t).2 ∧ (e t).2 < n + 1)] at hfr
  rw [hn]
  exact hfr

omit [T2Space M] in
/-- The translates of an arc. -/
theorem add_height (n : ℤ) : F.IsBandArc γ k u w (fun t => c t + n * Complex.I)
    fun t => ((e t).1, (e t).2 + n) :=
  ⟨h.toIsPassage.add_height n,
    (continuous_fst.comp_continuousOn h.continuousOn_arc).prodMk
      ((continuous_snd.comp_continuousOn h.continuousOn_arc).add continuousOn_const),
    fun t ht => by simp [h.fst_eq t ht],
    fun t ht => by simp [collapse_add_int, h.collapse_eq t ht],
    fun t ht => by rw [F.bandMap_add_int, h.lift_band t ht]⟩

/-- **Arcs that meet are one passage**, run at times that differ by a period. -/
theorem eq_of_meet (hγ : IsCrossingCircle (D := D) γ)
    (hcross : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
      d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target)
    (h' : F.IsBandArc γ k u' w' c' e') {t t' : ℝ} (ht : t ∈ Icc u w) (ht' : t' ∈ Icc u' w')
    (he : e t = e' t') :
    ∃ j : ℤ, u' = u + j ∧ w' = w + j ∧ ∀ x ∈ Icc u w, c' (x + j) = c x := by
  have hc : c t = c' t' := Complex.ext
    ((h.fst_eq t ht).symm.trans ((congrArg Prod.fst he).trans (h'.fst_eq t' ht'))) (by
      rw [← h.collapse_eq t ht, ← h'.collapse_eq t' ht', ← h'.fst_eq t' ht',
        ← h.fst_eq t ht, he])
  have hγt : γ t = γ t' := Subtype.ext (by rw [← h.lift_band t ht, ← h'.lift_band t' ht', he])
  have hp := h.toIsPassage
  have hp' := h'.toIsPassage
  by_cases hside : c t ∈ stripSides k
  swap
  · obtain ⟨j, hu, hw, -, hall⟩ := hp.eq_of_meet hγ hp' (x := t) (y := t')
      ⟨lt_of_le_of_ne ht.1 fun g => hside (g ▸ h.left_mem),
        lt_of_le_of_ne ht.2 fun g => hside (g ▸ h.right_mem)⟩
      ⟨lt_of_le_of_ne ht'.1 fun g => hside (hc ▸ g ▸ h'.left_mem),
        lt_of_le_of_ne ht'.2 fun g => hside (hc ▸ g ▸ h'.right_mem)⟩ hc
    exact ⟨j, hu, hw, hall⟩
  have hτ : t = u ∨ t = w := ht.1.eq_or_lt.imp Eq.symm fun g =>
    le_antisymm ht.2 (not_lt.1 fun g' => hp.notMem_sides ⟨g, g'⟩ hside)
  have hτ' : t' = u' ∨ t' = w' := ht'.1.eq_or_lt.imp Eq.symm fun g =>
    le_antisymm ht'.2 (not_lt.1 fun g' => hp'.notMem_sides ⟨g, g'⟩ (hc ▸ hside))
  by_cases hs : c t ∈ spots
  swap
  · exact hp.eq_of_shared_end hγ hcross hp' hτ hτ' hc.symm hs
  -- at a crossing with the bottom circle the two sides go to two spots
  obtain ⟨j, rfl⟩ := hγ.exists_int_of_eq hγt
  have hlim : ∀ {a b : ℝ} {d : ℝ → ℂ}, F.IsPassage γ k a b d → ∀ i : ℤ, d (t + i) = c t →
      (t + i = a → Tendsto (fun x => F.torusPoint (γ x)) (𝓝[>] t) (𝓝 (latticeClass (c t)))) ∧
      (t + i = b → Tendsto (fun x => F.torusPoint (γ x)) (𝓝[<] t) (𝓝 (latticeClass (c t)))) := by
    intro a b d hd i hdt
    have hl : ∀ x ∈ Ioo a b, d x ∉ spots ∧ F.chart (d x) = γ x := fun x hx =>
      ⟨hd.notMem_spots hx, hd.lift x hx⟩
    have hto := ((continuous_add_const (i : ℝ)).tendsto t)
    constructor <;> intro g <;> subst g <;> rw [← hdt]
    · exact ((F.tendsto_torusPoint_of_lift
        ((hd.continuousOn _ (left_mem_Icc.2 hd.lt.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hd.lt))) (eventually_of_mem (Ioo_mem_nhdsGT hd.lt)
          hl)).comp (tendsto_nhdsWithin_iff.2 ⟨hto.mono_left nhdsWithin_le_nhds,
          eventually_of_mem self_mem_nhdsWithin fun x (hx : t < x) =>
            show t + (i : ℝ) < x + i by linarith⟩)).congr fun x => by simp [hγ.apply_add_int]
    · exact ((F.tendsto_torusPoint_of_lift
        ((hd.continuousOn _ (right_mem_Icc.2 hd.lt.le)).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hd.lt))) (eventually_of_mem (Ioo_mem_nhdsLT hd.lt)
          hl)).comp (tendsto_nhdsWithin_iff.2 ⟨hto.mono_left nhdsWithin_le_nhds,
          eventually_of_mem self_mem_nhdsWithin fun x (hx : x < t) =>
            show x + (i : ℝ) < t + i by linarith⟩)).congr fun x => by simp [hγ.apply_add_int]
  have hboth : ¬(Tendsto (fun x => F.torusPoint (γ x)) (𝓝[>] t) (𝓝 (latticeClass (c t))) ∧
      Tendsto (fun x => F.torusPoint (γ x)) (𝓝[<] t) (𝓝 (latticeClass (c t)))) := by
    rintro ⟨hr, hl⟩
    obtain ⟨-, -, -, -, ⟨-, -, g⟩ | ⟨-, -, g⟩⟩ :=
      hγ.exists_sides_cases F hs (hp.mem_disc_of_spot hτ hs)
    exacts [latticeClass_half_ne _ (tendsto_nhds_unique g hl),
      latticeClass_half_ne _ (tendsto_nhds_unique g hr)]
  have h0 := hlim hp 0 (by simp)
  have hj := hlim hp' j hc.symm
  simp only [Int.cast_zero, add_zero] at h0
  obtain ⟨p, q, hpq, htI, hsub⟩ : ∃ p q, p < q ∧ t ∈ Icc p q ∧
      ∀ x ∈ Ioo p q, x ∈ Ioo u w ∧ x + j ∈ Ioo u' w' := by
    have := hp.lt
    have := hp'.lt
    rcases hτ with rfl | rfl <;> rcases hτ' with g | g
    · refine ⟨t, t + min (w - t) (w' - u'), by simp [hp.lt, hp'.lt],
        ⟨le_rfl, by simp [hp.lt.le, hp'.lt.le]⟩, fun x hx => ?_⟩
      have := min_le_left (w - t) (w' - u')
      have := min_le_right (w - t) (w' - u')
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, by linarith [hx.1], by linarith [hx.2]⟩
    · exact absurd ⟨h0.1 rfl, hj.2 g⟩ hboth
    · exact absurd ⟨hj.1 g, h0.2 rfl⟩ hboth
    · refine ⟨t - min (t - u) (w' - u'), t, by simp [hp.lt, hp'.lt],
        ⟨by simp [hp.lt.le, hp'.lt.le], le_rfl⟩, fun x hx => ?_⟩
      have := min_le_left (t - u) (w' - u')
      have := min_le_right (t - u) (w' - u')
      exact ⟨⟨by linarith [hx.1], hx.2⟩, by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hpq
  obtain ⟨i, hu, hw, -, hall⟩ := hp.eq_of_meet hγ hp' (hsub x hx).1 (hsub x hx).2
    (hp.eq_of_overlap hγ hp' hpq hsub htI hc.symm (Ioo_subset_Icc_self hx)).symm
  exact ⟨i, hu, hw, hall⟩

end IsBandArc

end LevelFrame

end Manifold3.SeifertIsotopy

end
