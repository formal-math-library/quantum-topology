/-
A chart of the level across the bottom circle, read in a frame.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Frame
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion

/-!
# The chart across a bank

Blow the spot `p` of a frame up to the unit circle: the points just inside the circle go to the
chart near `p` by the inverted radius, those just outside to the chart near the spot `p + 1/2` by
the mirror of the direction, and the circle to the bank of `p`. On the band `4/5 < ‖w‖ < 6/5`
this is a chart of the level that shows the bottom circle as the unit circle.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.bankMap`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_bankChart`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Spots are at least one half apart. -/
theorem eq_of_mem_spots {p q : ℂ} (hp : p ∈ spots) (hq : q ∈ spots) (h : ‖q - p‖ < 1 / 2) :
    q = p := by
  obtain ⟨m, n, hm, hn⟩ := hp
  obtain ⟨m', n', hm', hn'⟩ := hq
  have h1 := (Complex.abs_re_le_norm (q - p)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (q - p)).trans_lt h
  rw [Complex.sub_re, hm, hm', ← sub_div, abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos]
    at h1
  rw [Complex.sub_im, hn, hn'] at h2
  have e1 : m' = m := by
    rw [← sub_eq_zero, ← Int.abs_lt_one_iff]
    exact_mod_cast h1
  have e2 : n' = n := by
    rw [← sub_eq_zero, ← Int.abs_lt_one_iff]
    exact_mod_cast h2.trans (by norm_num : (1 : ℝ) / 2 < 1)
  exact Complex.ext (by rw [hm, hm', e1]) (by rw [hn, hn', e2])

/-- A point close to a spot is no spot unless it is that spot. -/
theorem add_notMem_spots {p d : ℂ} (hp : p ∈ spots) (hd : ‖d‖ < 1 / 2) (h0 : d ≠ 0) :
    p + d ∉ spots := fun h => h0 (by simpa using eq_of_mem_spots hp h (by simpa using hd))

/-- Half a turn of the lattice carries spots to spots. -/
theorem add_half_mem_spots {p : ℂ} (hp : p ∈ spots) : p + (1 / 2 : ℝ) ∈ spots := by
  obtain ⟨m, n, hm, hn⟩ := hp
  exact ⟨m + 1, n, by simp [hm]; ring, by simp [hn]⟩

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- Chart points that agree and are close are equal. -/
theorem eq_of_chart_eq {z w : ℂ} (hz : z ∉ spots) (hw : w ∉ spots) (h : F.chart z = F.chart w)
    (hd : ‖w - z‖ < 1) : z = w := by
  obtain ⟨m, n, rfl⟩ := (F.chart_eq_iff z hz w hw).1 h
  rw [add_sub_cancel_left] at hd
  have h1 := (Complex.abs_re_le_norm _).trans_lt hd
  have h2 := (Complex.abs_im_le_norm _).trans_lt hd
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
    mul_zero, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add] at h1 h2
  have e1 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  have e2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  simp [e1, e2]

open Classical in
/-- The blown-up chart across the bank of the spot `p`. -/
def bankMap (p w : ℂ) : M :=
  if h : ‖w‖ = 1 then F.bank p ⟨w, mem_sphere_zero_iff_norm.2 h⟩
  else if ‖w‖ < 1 then F.chart (p + (‖w‖⁻¹ - 1 : ℝ) * (w / (‖w‖ : ℂ)))
  else F.chart (p + (1 / 2 : ℝ) + (‖w‖ - 1 : ℝ) * -conj (w / (‖w‖ : ℂ)))

/-- The band on which `bankMap` is a chart. -/
def bankBand : Set ℂ :=
  {w | ‖w‖ ∈ Ioo (4 / 5 : ℝ) (6 / 5)}

/-- The band is open. -/
theorem isOpen_bankBand : IsOpen bankBand :=
  isOpen_Ioo.preimage continuous_norm

theorem bankMap_circle (p : ℂ) (u : Circle) : F.bankMap p u = F.bank p u := by
  rw [bankMap, dif_pos (Circle.norm_coe u)]
  rfl

theorem bankMap_inside {p w : ℂ} (h : ‖w‖ < 1) :
    F.bankMap p w = F.chart (p + (‖w‖⁻¹ - 1 : ℝ) * (w / (‖w‖ : ℂ))) := by
  rw [bankMap, dif_neg h.ne, if_pos h]

theorem bankMap_outside {p w : ℂ} (h : 1 < ‖w‖) :
    F.bankMap p w = F.chart (p + (1 / 2 : ℝ) + (‖w‖ - 1 : ℝ) * -conj (w / (‖w‖ : ℂ))) := by
  rw [bankMap, dif_neg h.ne', if_neg h.le.not_gt]

private theorem norm_dir {w : ℂ} (h : w ≠ 0) : ‖w / (‖w‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

private theorem ne_zero_of_mem {w : ℂ} (h : w ∈ bankBand) : w ≠ 0 := by
  rintro rfl
  have := h.1
  norm_num at this

private theorem inv_mem {w : ℂ} (h : w ∈ bankBand) (h1 : ‖w‖ < 1) :
    ‖w‖⁻¹ - 1 ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h0 : 0 < ‖w‖ := by linarith [h.1]
  constructor
  · linarith [one_lt_inv_iff₀.2 ⟨h0, h1⟩]
  · have : ‖w‖⁻¹ < (4 / 5 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h.1
    norm_num at this ⊢
    linarith

private theorem inside_offset {w : ℂ} (h : w ∈ bankBand) (h1 : ‖w‖ < 1) :
    ‖((‖w‖⁻¹ - 1 : ℝ) : ℂ) * (w / (‖w‖ : ℂ))‖ = ‖w‖⁻¹ - 1 := by
  rw [norm_mul, norm_dir (ne_zero_of_mem h), mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_mem h h1).1]

private theorem outside_offset {w : ℂ} (h : 1 < ‖w‖) :
    ‖((‖w‖ - 1 : ℝ) : ℂ) * -conj (w / (‖w‖ : ℂ))‖ = ‖w‖ - 1 := by
  rw [norm_mul, norm_neg, Complex.norm_conj, norm_dir (by rintro rfl; simp at h; linarith),
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 h)]

theorem notMem_inside {p w : ℂ} (hp : p ∈ spots) (h : w ∈ bankBand) (h1 : ‖w‖ < 1) :
    p + ((‖w‖⁻¹ - 1 : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) ∉ spots :=
  add_notMem_spots hp (by rw [inside_offset h h1]; linarith [(inv_mem h h1).2]) fun h0 => by
    have := inside_offset h h1
    rw [h0, norm_zero] at this
    linarith [(inv_mem h h1).1]

theorem notMem_outside {p w : ℂ} (hp : p ∈ spots) (h : w ∈ bankBand) (h1 : 1 < ‖w‖) :
    p + (1 / 2 : ℝ) + ((‖w‖ - 1 : ℝ) : ℂ) * -conj (w / (‖w‖ : ℂ)) ∉ spots :=
  add_notMem_spots (add_half_mem_spots hp) (by rw [outside_offset h1]; linarith [h.2]) fun h0 => by
    have := outside_offset h1
    rw [h0, norm_zero] at this
    linarith

/-- The band goes to the level, and the circle alone to the bottom circle. -/
theorem bankMap_mem {p w : ℂ} (hp : p ∈ spots) (h : w ∈ bankBand) :
    F.bankMap p w ∈ L ∧ (F.bankMap p w ∈ D ↔ ‖w‖ = 1) := by
  rcases lt_trichotomy ‖w‖ 1 with h1 | h1 | h1
  · rw [F.bankMap_inside h1]
    have := F.chart_mem (notMem_inside hp h h1)
    exact ⟨this.1, iff_of_false this.2 h1.ne⟩
  · have := (F.range_bank p hp).le (mem_range_self ⟨w, mem_sphere_zero_iff_norm.2 h1⟩)
    rw [bankMap, dif_pos h1]
    exact ⟨this.2, iff_of_true this.1 h1⟩
  · rw [F.bankMap_outside h1]
    have := F.chart_mem (notMem_outside hp h h1)
    exact ⟨this.1, iff_of_false this.2 h1.ne'⟩

/-- `bankMap` is injective on the band. -/
theorem injOn_bankMap {p : ℂ} (hp : p ∈ spots) : InjOn (F.bankMap p) bankBand := by
  intro a ha b hb hab
  have hDa := (F.bankMap_mem hp ha).2
  have hDb := (F.bankMap_mem hp hb).2
  have hna := ne_zero_of_mem ha
  have hnb := ne_zero_of_mem hb
  have hrec : ∀ {w : ℂ}, w ≠ 0 → w = (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) := fun hw =>
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))).symm
  have hmixed : ∀ {a b : ℂ}, a ∈ bankBand → b ∈ bankBand → ‖a‖ < 1 → 1 < ‖b‖ →
      F.bankMap p a ≠ F.bankMap p b := by
    intro a b ha hb ha1 hb1 h
    rw [F.bankMap_inside ha1, F.bankMap_outside hb1] at h
    obtain ⟨m, n, he⟩ := (F.chart_eq_iff _ (notMem_inside hp ha ha1) _
      (notMem_outside hp hb hb1)).1 h
    set d := ((‖a‖⁻¹ - 1 : ℝ) : ℂ) * (a / (‖a‖ : ℂ))
    set d' := ((‖b‖ - 1 : ℝ) : ℂ) * -conj (b / (‖b‖ : ℂ))
    have hd : |d.re| < 1 / 4 := ((Complex.abs_re_le_norm _).trans_eq (inside_offset ha ha1)).trans_lt
      (inv_mem ha ha1).2
    have hd' : |d'.re| < 1 / 4 := ((Complex.abs_re_le_norm _).trans_eq (outside_offset hb1)).trans_lt
      (by linarith [hb.2])
    have hre : p.re + 1 / 2 + d'.re = p.re + d.re + m := by simpa using congrArg Complex.re he
    rw [abs_lt] at hd hd'
    have h0 : (0 : ℝ) < m := by linarith [hd.2, hd'.1]
    have h1 : (m : ℝ) < 1 := by linarith [hd.1, hd'.2]
    have h0' : (0 : ℤ) < m := by exact_mod_cast h0
    have h1' : m < 1 := by exact_mod_cast h1
    omega
  rcases lt_trichotomy ‖a‖ 1 with a1 | a1 | a1 <;> rcases lt_trichotomy ‖b‖ 1 with b1 | b1 | b1
  · rw [F.bankMap_inside a1, F.bankMap_inside b1] at hab
    have he := add_left_cancel (F.eq_of_chart_eq (notMem_inside hp ha a1) (notMem_inside hp hb b1)
      hab (by
        rw [add_sub_add_left_eq_sub]
        refine (norm_sub_le _ _).trans_lt ?_
        rw [inside_offset ha a1, inside_offset hb b1]
        linarith [(inv_mem ha a1).2, (inv_mem hb b1).2]))
    have hn := congrArg norm he
    rw [inside_offset ha a1, inside_offset hb b1, sub_left_inj, inv_inj] at hn
    rw [hn] at he
    rw [hrec hna, hrec hnb, hn, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_mem hb b1).1.ne') he]
  · exact absurd ((hDb.2 b1)) fun hh => a1.ne (hDa.1 (hab ▸ hh))
  · exact absurd hab (hmixed ha hb a1 b1)
  · exact absurd (hDa.2 a1) fun hh => b1.ne (hDb.1 (hab ▸ hh))
  · rw [bankMap, bankMap, dif_pos a1, dif_pos b1] at hab
    exact congrArg Subtype.val (F.injective_bank p hp hab)
  · exact absurd (hDa.2 a1) fun hh => b1.ne' (hDb.1 (hab ▸ hh))
  · exact absurd hab.symm (hmixed hb ha b1 a1)
  · exact absurd (hDb.2 b1) fun hh => a1.ne' (hDa.1 (hab ▸ hh))
  · rw [F.bankMap_outside a1, F.bankMap_outside b1] at hab
    have he := add_left_cancel (F.eq_of_chart_eq (notMem_outside hp ha a1)
      (notMem_outside hp hb b1) hab (by
        rw [add_sub_add_left_eq_sub]
        refine (norm_sub_le _ _).trans_lt ?_
        rw [outside_offset a1, outside_offset b1]
        linarith [ha.2, hb.2]))
    have hn := congrArg norm he
    rw [outside_offset a1, outside_offset b1, sub_left_inj] at hn
    rw [hn] at he
    have hd := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (sub_pos.2 b1).ne') he
    rw [neg_inj, (starRingEnd ℂ).injective.eq_iff] at hd
    rw [hrec hna, hrec hnb, hn, hd]

/-- `bankMap` is continuous on the band. -/
theorem continuousOn_bankMap {p : ℂ} (hp : p ∈ spots) : ContinuousOn (F.bankMap p) bankBand := by
  intro w hw
  have hw0 := ne_zero_of_mem hw
  have hdir : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) w :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0))
  rcases lt_trichotomy ‖w‖ 1 with h1 | h1 | h1
  · refine (ContinuousAt.congr ((F.continuousAt_chart (notMem_inside hp hw h1)).comp
      (f := fun w : ℂ => p + (‖w‖⁻¹ - 1 : ℝ) * (w / (‖w‖ : ℂ))) (continuousAt_const.add
        (((Complex.continuous_ofReal.continuousAt).comp ((continuous_norm.continuousAt.inv₀
          (norm_ne_zero_iff.2 hw0)).sub continuousAt_const)).mul hdir))) ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with v hv
    exact (F.bankMap_inside hv).symm
  · set u : Circle := ⟨w, mem_sphere_zero_iff_norm.2 h1⟩
    have hval : F.bankMap p w = F.bank p u := F.bankMap_circle p u
    -- directions as points of the circle
    let dirC : ℂ → Circle := fun v => if h : v ≠ 0 then ⟨v / (‖v‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (norm_dir h)⟩ else 1
    let mirC : Circle → Circle := fun v => ⟨-conj (v : ℂ), mem_sphere_zero_iff_norm.2
      (by rw [norm_neg, Complex.norm_conj, Circle.norm_coe])⟩
    have hmir : Continuous mirC :=
      (Complex.continuous_conj.comp continuous_subtype_val).neg.subtype_mk _
    have hdirC : Tendsto dirC (𝓝 w) (𝓝 u) := by
      refine tendsto_subtype_rng.2 (Tendsto.congr' ?_ (hdir.tendsto.trans_eq ?_))
      · filter_upwards [isOpen_ne.mem_nhds hw0] with v hv
        simp [dirC, hv]
      · simp [u, h1]
    rw [← inter_univ bankBand, show (univ : Set ℂ) = {v | ‖v‖ < 1} ∪ {v | ‖v‖ = 1} ∪ {v | 1 < ‖v‖}
      from (eq_univ_of_forall fun v => by rcases lt_trichotomy ‖v‖ 1 with h | h | h <;> simp [h]).symm,
      inter_union_distrib_left, inter_union_distrib_left]
    refine (ContinuousWithinAt.union (ContinuousWithinAt.union ?_ ?_) ?_)
    · show Tendsto (F.bankMap p) _ (𝓝 (F.bankMap p w))
      rw [hval]
      refine ((F.tendsto_bank p hp u).comp (f := fun v : ℂ => (‖v‖⁻¹ - 1, dirC v)) ?_).congr'
        (eventually_nhdsWithin_of_forall fun v hv => ?_)
      · refine (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv =>
          (inv_mem hv.1 hv.2).1⟩).prodMk (hdirC.mono_left nhdsWithin_le_nhds)
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa [h1, Pi.sub_def, Pi.inv_def] using ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw0)).sub
          (continuousAt_const (y := (1 : ℝ)))).tendsto
      · show F.chart (p + ((‖v‖⁻¹ - 1 : ℝ) : ℂ) * (dirC v : ℂ)) = _
        rw [F.bankMap_inside hv.2]
        simp [dirC, ne_zero_of_mem hv.1]
    · show Tendsto (F.bankMap p) _ (𝓝 (F.bankMap p w))
      rw [hval]
      refine (((F.bank p).continuous.tendsto u).comp
        (hdirC.mono_left nhdsWithin_le_nhds)).congr' (eventually_nhdsWithin_of_forall fun v hv => ?_)
      have hv1 : ‖v‖ = 1 := hv.2
      rw [comp_apply, ← F.bankMap_circle p (dirC v)]
      simp [dirC, ne_zero_of_mem hv.1, hv1]
    · show Tendsto (F.bankMap p) _ (𝓝 (F.bankMap p w))
      rw [hval, ← F.bank_half p hp u (mirC u) (by simp [mirC]) (by simp [mirC])]
      refine ((F.tendsto_bank _ (add_half_mem_spots hp) (mirC u)).comp
        (f := fun v : ℂ => (‖v‖ - 1, mirC (dirC v))) ?_).congr'
        (eventually_nhdsWithin_of_forall fun v hv => ?_)
      · refine (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv =>
          sub_pos.2 (show 1 < ‖v‖ from hv.2)⟩).prodMk (((hmir.tendsto u).comp hdirC).mono_left nhdsWithin_le_nhds)
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa [h1, Pi.sub_def] using (continuous_norm.sub (continuous_const (y := (1 : ℝ)))).tendsto w
      · show F.chart (p + (1 / 2 : ℝ) + ((‖v‖ - 1 : ℝ) : ℂ) * (mirC (dirC v) : ℂ)) = _
        rw [F.bankMap_outside hv.2]
        simp [mirC, dirC, ne_zero_of_mem hv.1]
  · refine (ContinuousAt.congr ((F.continuousAt_chart (notMem_outside hp hw h1)).comp
      (f := fun w : ℂ => p + (1 / 2 : ℝ) + (‖w‖ - 1 : ℝ) * -conj (w / (‖w‖ : ℂ)))
      (continuousAt_const.add (((Complex.continuous_ofReal.continuousAt).comp
        (continuous_norm.continuousAt.sub continuousAt_const)).mul
          (Complex.continuous_conj.continuousAt.comp hdir).neg))) ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with v hv
    exact (F.bankMap_outside hv).symm

/-- **The chart across a bank**: it shows the bottom circle as the unit circle. -/
theorem exists_bankChart (hS : Port.HasPlaneCharts L) {p : ℂ} (hp : p ∈ spots) :
    ∃ e : OpenPartialHomeomorph L ℂ, e.target = bankBand ∧
      (∀ w ∈ bankBand, (e.symm w : M) = F.bankMap p w) ∧
      ∀ x ∈ e.source, ((x : M) ∈ D ↔ ‖e x‖ = 1) := by
  classical
  have hne : Nonempty L := ⟨⟨_, (F.bankMap_mem hp (show (1 : ℂ) ∈ bankBand by
    simp [bankBand]; norm_num)).1⟩⟩
  let f : ℂ → L := fun w => if h : F.bankMap p w ∈ L then ⟨_, h⟩ else Classical.arbitrary L
  have hf : ∀ w ∈ bankBand, (f w : M) = F.bankMap p w := fun w hw => by
    simp [f, (F.bankMap_mem hp hw).1]
  have hfc : ContinuousOn f bankBand :=
    IsInducing.subtypeVal.continuousOn_iff.2 ((F.continuousOn_bankMap hp).congr hf)
  have hfi : InjOn f bankBand := fun a ha b hb h => F.injOn_bankMap hp ha hb <| by
    rw [← hf a ha, ← hf b hb, h]
  have hopen : IsOpenMap (bankBand.domRestrict f) := fun U hU => by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_comm]
    exact Port.isOpen_image_of_planeCharts Port.hasPlaneCharts_plane hS (hV.inter isOpen_bankBand)
      (hfc.mono inter_subset_right) (hfi.mono inter_subset_right)
  set g := OpenPartialHomeomorph.ofContinuousOpenRestrict (hfi.toPartialEquiv f bankBand) hfc
    hopen isOpen_bankBand
  refine ⟨g.symm, rfl, hf, fun x hx => ?_⟩
  have hgx : g.symm x ∈ bankBand := g.map_target hx
  have := (F.bankMap_mem hp hgx).2
  rw [← hf _ hgx, show f (g.symm x) = x from g.right_inv hx] at this
  exact this

end LevelFrame

end Manifold3.SeifertIsotopy
