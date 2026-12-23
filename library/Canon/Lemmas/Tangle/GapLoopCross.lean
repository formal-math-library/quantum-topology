/-
Loops through the gaps around a crossing of the picture of a tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.NodeThrough
import Canon.Lemmas.Tangle.GapLoop
import Canon.Lemmas.Tangle.ProductWords

/-!
# Loops through the gaps around a crossing

On the levels near a crossing two strands run side by side, one of them in front of a plane of
constant depth and the other behind it.  The strand in front keeps its meridian, the loop on its
left followed by the inverse of the loop on its right.

## Main results

* `TangleB.IsLayerAt.exists_two_strands`: the strands near a crossing.
* `TangleB.IsWordIn.gapLoop_cross`: the gap loops below and above a crossing.
-/

open Set Filter
open Autonomous.WordCat (Slab Gen)
open FiniteTypeFoundations.DrawnTangle (place slope eventually_place_cross eventually_jet)
open scoped Topology

noncomputable section

namespace TangleB

variable {a c : ℕ} {T : TangleB a c} {x ζ m : ℝ} {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ}

/-- Near a point where the height is not critical, a component meets every nearby level. -/
theorem eventually_exists_height {P : ℝ → Prop} (hz : (T.comp κ t).2.2 = ζ)
    (hw : (deriv (T.comp κ) t).2.2 ≠ 0) (hP : ∀ᶠ r in 𝓝 t, P r) :
    ∀ᶠ y in 𝓝 ζ, ∃ r, (T.comp κ r).2.2 = y ∧ P r := by
  have hs : HasStrictDerivAt (fun r => (T.comp κ r).2.2) (deriv (T.comp κ) t).2.2 t := by
    have h := (T.contDiff_comp_height κ).contDiffAt.hasStrictDerivAt (x := t) (by simp)
    rwa [T.deriv_comp_height] at h
  rw [← hz, ← hs.map_nhds_eq hw]
  exact Filter.mem_map.2 (hP.mono fun r hr => ⟨r, rfl, hr⟩)

/-- A depth which no point over `q` has is not the depth of a point over a nearby point. -/
theorem eventually_depth_ne {q : ℝ × ℝ} (h : ∀ p ∈ T.carrier, proj p = q → p.2.1 ≠ m) :
    ∀ᶠ r in 𝓝 q, ∀ p ∈ T.carrier, proj p = r → p.2.1 ≠ m := by
  have hC : IsCompact (proj '' {p ∈ T.carrier | p.2.1 = m}) :=
    (T.isCompact_carrier.inter_right (isClosed_eq (by fun_prop) continuous_const)).image
      (by unfold proj; fun_prop)
  have hq : q ∈ (proj '' {p ∈ T.carrier | p.2.1 = m})ᶜ := by
    rintro ⟨p, ⟨hp, hm⟩, e⟩
    exact h p hp e hm
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with r hr p hp e hm
  exact hr ⟨p, ⟨hp, hm⟩, e⟩


/-- The two strands of a crossing, the front one first. -/
theorem IsCross.exists_front {p s s' : Bool} (h : T.IsCross (x, ζ) p s s')
    (hζ : 0 < ζ ∧ ζ < T.height) : ∃ (κ κ' : Fin a ⊕ Fin c) (t t' : ℝ),
      t ∈ interior (familyDomain (a := a) (c := c) κ) ∧
      t' ∈ interior (familyDomain (a := a) (c := c) κ') ∧
      proj (T.comp κ t) = (x, ζ) ∧ proj (T.comp κ' t') = (x, ζ) ∧
      (deriv (T.comp κ) t).2.2 ≠ 0 ∧ (deriv (T.comp κ') t').2.2 ≠ 0 ∧
      (T.comp κ t).2.1 < (T.comp κ' t').2.1 ∧ slope T κ t ≠ slope T κ' t' ∧
      (p = true ↔ slope T κ' t' < slope T κ t) ∧
      ∀ q ∈ T.carrier, proj q = (x, ζ) → q = T.comp κ t ∨ q = T.comp κ' t' := by
  obtain ⟨j, hj, j', hj', hq, hq', hne, hall, hw, hw', hs, hp, -, -⟩ := h
  have hdom : ∀ {κ : Fin a ⊕ Fin c} {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → proj (T.comp κ r) = (x, ζ) →
      r ∈ interior (familyDomain (a := a) (c := c) κ) := fun {κ r} hr he =>
    T.mem_interior_familyDomain (by rcases κ with i | k; exacts [hr, mem_univ _])
      (by rwa [show (T.comp κ r).2.2 = ζ from congrArg Prod.snd he])
  have hall' : ∀ q ∈ T.carrier, proj q = (x, ζ) → q = j.1 ∨ q = j'.1 := by
    intro q hqc he
    rw [carrier_eq_image_jets] at hqc
    obtain ⟨i, hi, rfl⟩ := hqc
    exact hall i hi he
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
  obtain ⟨κ', t', ht', rfl⟩ := T.mem_jets_iff_comp.1 hj'
  cases p with
  | true =>
    exact ⟨κ, κ', t, t', hdom ht hq, hdom ht' hq', hq, hq', hw, hw', hp.1 rfl, hs.ne',
      iff_of_true rfl hs, hall'⟩
  | false =>
    exact ⟨κ', κ, t', t, hdom ht' hq', hdom ht hq, hq', hq, hw', hw,
      lt_of_le_of_ne (not_lt.1 fun hlt => Bool.false_ne_true (hp.2 hlt)) hne.symm, hs.ne,
      iff_of_false Bool.false_ne_true (lt_asymm hs), fun q hqc he => (hall' q hqc he).symm⟩


variable {s : Slab RibbonCat.sig} {b : Bool × Bool × Bool}

/-- **The two strands near a crossing.**  There are a window around the crossing and a depth `m`
such that on the nearby levels no point is over the sides of the window or, inside it, at the depth
`m`, and every level but that of the crossing has two points in the window, `A` in front and `B`
behind.  The sign of `D` tells on which side of `B` the point `A` is. -/
theorem IsLayerAt.exists_two_strands (h : T.IsLayerAt 0 T.width ζ s) (hs : s.gen = .box b)
    (hζ : 0 < ζ ∧ ζ < T.height) : ∃ u v m D : ℝ, 0 < u ∧ u < v ∧ v < T.width ∧
      m ∈ Icc (-1 : ℝ) 1 ∧ D ≠ 0 ∧ (b.1 = true ↔ 0 < D) ∧ ∀ᶠ y in 𝓝 ζ,
        (∀ j ∈ T.jets, j.1.2.2 = y → j.1.1 ≠ u ∧ j.1.1 ≠ v ∧
          (u ≤ j.1.1 → j.1.1 ≤ v → j.1.2.1 ≠ m)) ∧
        (y ≠ ζ → T.IsLevelWord 0 u y s.left ∧ ∃ A B, T.levelJets u v y = {A, B} ∧
          A.1.2.1 < m ∧ m < B.1.2.1 ∧ 0 < D * (y - ζ) * (A.1.1 - B.1.1)) := by
  obtain ⟨x, u₀, v₀, hu₀, hux, hxv, hv₀, hn, hL, hR, -, -, -, -, hleft, hright⟩ := h.exists_windows
  rw [hs] at hn
  obtain ⟨κ, κ', t, t', ht, ht', hq, hq', hw, hw', hy, hm, hD, hall⟩ := hn.exists_front hζ
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hy
  have hdepth := eventually_depth_ne (T := T) (m := m) (q := (x, ζ)) fun p hp e => by
    rcases hall p hp e with rfl | rfl
    · exact hm₁.ne
    · exact hm₂.ne'
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hdepth
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hε (lt_min (sub_pos.2 hux) (sub_pos.2 hxv)))
  obtain ⟨hδε, hδu, hδv⟩ : δ < ε ∧ δ < x - u₀ ∧ δ < v₀ - x := by simpa only [lt_min_iff] using hδ'
  have hu : u₀ < x - δ := by linarith
  have hv : x + δ < v₀ := by linarith
  have hu0 : 0 < x - δ := hu₀.trans hu
  have hcl : ∀ j ∈ T.jets, j.1.2.2 = ζ → j.1.1 ≠ x - δ ∧ j.1.1 ≠ x + δ := fun j hj hjz =>
    ⟨fun e => (hleft j hj hjz (by rw [e]; exact hu0) (by rw [e]; linarith)).not_gt (by rwa [e]),
      fun e => (hright j hj hjz (by rw [e]; linarith) (by rw [e]; linarith)).not_gt (by rwa [e])⟩
  have hLu : T.IsLevelWord 0 (x - δ) ζ s.left := by
    refine ⟨fun j hj hjz => ⟨(T.fst_mem_Ioo_of_mem_jets hj).1.ne', (hcl j hj hjz).1⟩,
      hL.congr_levelJets (Set.ext fun j => ?_)⟩
    exact ⟨fun hj => ⟨hj.1, hj.2.1, hj.2.2.1, (hleft j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2).trans hu⟩,
      fun hj => ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans (by linarith)⟩⟩
  have hmid : T.IsLayerAt (x - δ) (x + δ) ζ ⟨[], .box b, []⟩ := by
    refine ⟨hcl, x, by linarith, by linarith, hn, isStrandWord_nil_of_forall_notMem fun j hj => ?_,
      isStrandWord_nil_of_forall_notMem fun j hj => ?_⟩
    · exact (hleft j hj.1 hj.2.1 (hu0.trans hj.2.2.1) hj.2.2.2).not_gt (hu.trans hj.2.2.1)
    · exact (hright j hj.1 hj.2.1 hj.2.2.1 (hj.2.2.2.trans (hv.trans hv₀))).not_gt
        (hj.2.2.2.trans hv)
  have hz : (T.comp κ t).2.2 = ζ := congrArg Prod.snd hq
  have hz' : (T.comp κ' t').2.2 = ζ := congrArg Prod.snd hq'
  have hx : (T.comp κ t).1 = x := congrArg Prod.fst hq
  have hx' : (T.comp κ' t').1 = x := congrArg Prod.fst hq'
  have hc : ∀ k r, ContinuousAt (fun τ => (T.comp k τ).2.1) r := fun k r =>
    (continuous_fst.comp (continuous_snd.comp (T.comp_contDiff k).continuous)).continuousAt
  have hbox : ∀ {k r}, r ∈ interior (familyDomain (a := a) (c := c) k) →
      -1 < (T.comp k r).2.1 ∧ (T.comp k r).2.1 < 1 := fun {k r} hr => by
    rcases k with i | j
    · have he : interior (familyDomain (a := a) (c := c) (Sum.inl i)) = Ioo 0 1 := interior_Icc
      exact ⟨(T.arc_mem_openBox i r (he ▸ hr)).2.2.1, (T.arc_mem_openBox i r (he ▸ hr)).2.2.2.1⟩
    · exact ⟨(T.circle_mem_openBox j r).2.2.1, (T.circle_mem_openBox j r).2.2.2.1⟩
  refine ⟨x - δ, x + δ, m, slope T κ t - slope T κ' t', hu0, by linarith, hv.trans hv₀,
    ⟨((hbox ht).1.trans hm₁).le, (hm₂.trans (hbox ht').2).le⟩, sub_ne_zero.2 hm,
    hD.trans sub_pos.symm, ?_⟩
  have hF := eventually_exists_height hz hw
    ((eventually_place_cross hLu hmid hu0.le (by linarith) (by linarith) ht ht' hq hq' hw hw'
      hm).and ((eventually_jet ht (u := x - δ) (v := x + δ) (by linarith) (by linarith)).and
        ((hc κ t).eventually_lt continuousAt_const hm₁)))
  have hK := eventually_exists_height hz' hw'
    ((eventually_place_cross hLu hmid hu0.le (by linarith) (by linarith) ht' ht hq' hq hw' hw
      hm.symm).and ((eventually_jet ht' (u := x - δ) (v := x + δ) (by linarith) (by linarith)).and
        (continuousAt_const.eventually_lt (hc κ' t') hm₂)))
  filter_upwards [hF, hK, hLu.eventually_nhds, hmid.eventually_nhds hζ, Icc_mem_nhds hζ.1 hζ.2,
    Metric.ball_mem_nhds ζ hε] with y ⟨r, hr, hpl, ⟨hjr, _⟩, hmr⟩ ⟨r', hr', hpl', ⟨hjr', _⟩, hmr'⟩
      h₁ h₂ hyb hyε
  have hlev : y ≠ ζ → ∃ w, T.IsLevelWord (x - δ) (x + δ) y w ∧ w.length = 2 := fun hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨_, h₂.1 hlt, by simp [Slab.src, Gen.dom]⟩
    · exact ⟨_, h₂.2 hgt, by simp [Slab.tgt, Gen.cod]⟩
  refine ⟨fun j hj hjy => ?_, fun hne => ⟨h₁ hyb, ?_⟩⟩
  · have hc' : j.1.1 ≠ x - δ ∧ j.1.1 ≠ x + δ := by
      by_cases hne : y = ζ
      · exact hcl j hj (hjy.trans hne)
      · exact (hlev hne).choose_spec.1.1 j hj hjy
    refine ⟨hc'.1, hc'.2, fun h1 h2 => ?_⟩
    refine hball (y := (j.1.1, y)) ?_ j.1 (by
      rw [carrier_eq_image_jets]; exact mem_image_of_mem Prod.fst hj) (Prod.ext rfl hjy)
    rw [Prod.dist_eq, Real.dist_eq]
    exact max_lt (by rw [abs_lt]; constructor <;> linarith) hyε
  · obtain ⟨w, hw₂, hwl⟩ := hlev hne
    rw [hr] at hpl hjr
    rw [hr'] at hpl' hjr'
    have hfin := ((h₁ hyb).append hw₂ hu0 (by linarith)).2.finite_levelJets
    have hmono : ∀ {p q : ℝ}, p ≤ q → q ≤ x + δ →
        (T.levelJets 0 p y).ncard ≤ (T.levelJets 0 q y).ncard := fun {p q} hpq hq =>
      ncard_le_ncard (fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans_le hpq⟩)
        (hfin.subset fun j hj => ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans_le hq⟩)
    have hp := hpl hne
    have hp' := hpl' hne
    rw [place, hr] at hp
    rw [place, hr'] at hp'
    have key : 0 < (slope T κ t - slope T κ' t') * (y - ζ) *
        ((T.comp κ r).1 - (T.comp κ' r').1) := by
      rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hm) (sub_ne_zero.2 hne)) with hlt | hgt
      · rw [if_neg hlt.not_gt] at hp
        rw [if_pos (by linarith)] at hp'
        refine mul_pos_of_neg_of_neg hlt (sub_neg.2 (not_le.1 fun hle => ?_))
        have := hmono hle hjr.2.2.2.le
        omega
      · rw [if_pos hgt] at hp
        rw [if_neg (by linarith)] at hp'
        refine mul_pos hgt (sub_pos.2 (not_le.1 fun hle => ?_))
        have := hmono hle hjr'.2.2.2.le
        omega
    refine ⟨(T.comp κ r, deriv (T.comp κ) r), (T.comp κ' r', deriv (T.comp κ') r'), ?_, hmr, hmr',
      key⟩
    have hne' : (T.comp κ r, deriv (T.comp κ) r) ≠ (T.comp κ' r', deriv (T.comp κ') r') :=
      fun e => by
        rw [show T.comp κ r = T.comp κ' r' from (Prod.ext_iff.1 e).1, sub_self, mul_zero] at key
        exact lt_irrefl _ key
    exact (eq_of_subset_of_ncard_le (insert_subset hjr (singleton_subset_iff.2 hjr'))
      (by rw [hw₂.2.ncard_levelJets, hwl, ncard_pair hne']) hw₂.2.finite_levelJets).symm


/-- The relation at a crossing, in terms of the points of the tangle on the levels `y₀` below it and
`y₁` above it and between them. -/
theorem regionLoop_cross_of_jets {w e n r y₀ y₁ : ℝ} (hm : m ∈ Icc (-1 : ℝ) 1)
    (hw : w ∈ Icc 0 T.width) (he : e ∈ Icc 0 T.width) (hn : n ∈ uIcc w e) (hr : r ∈ uIcc w e)
    (hy₀ : y₀ ∈ Icc 0 T.height) (hy₁ : y₁ ∈ Icc 0 T.height)
    (h : ∀ j ∈ T.jets, j.1.2.2 ∈ uIcc y₀ y₁ → j.1.1 ≠ w ∧ j.1.1 ≠ e ∧
      (j.1.1 ∈ uIcc w e → j.1.2.1 ≠ m))
    (h₁ : ∀ j ∈ T.jets, j.1.2.2 = y₁ →
      (j.1.1 ∈ uIcc w n → m < j.1.2.1) ∧ (j.1.1 ∈ uIcc n e → j.1.2.1 < m))
    (h₀ : ∀ j ∈ T.jets, j.1.2.2 = y₀ →
      (j.1.1 ∈ uIcc r e → m < j.1.2.1) ∧ (j.1.1 ∈ uIcc w r → j.1.2.1 < m)) :
    regionLoop T n y₁ * (regionLoop T e y₀)⁻¹ = regionLoop T w y₁ * (regionLoop T r y₀)⁻¹ := by
  have hn' := uIcc_subset_Icc hw he hn
  have hr' := uIcc_subset_Icc hw he hr
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hu : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine regionLoop_cross hm hn hr
    (uIcc_subset_complement ⟨hw, hm, hy₀⟩ ⟨he, hm, hy₁⟩ fun j hj hq => ?_)
    (uIcc_subset_complement ⟨hw, hl, hy₀⟩ ⟨hw, hu, hy₁⟩ fun j hj hq => ?_)
    (uIcc_subset_complement ⟨he, hl, hy₀⟩ ⟨he, hu, hy₁⟩ fun j hj hq => ?_)
    (uIcc_subset_complement ⟨hw, hl, hy₁⟩ ⟨hn', hm, hy₁⟩ fun j hj hq => ?_)
    (uIcc_subset_complement ⟨hn', hm, hy₁⟩ ⟨he, hu, hy₁⟩ fun j hj hq => ?_)
    (uIcc_subset_complement ⟨he, hl, hy₀⟩ ⟨hr', hm, hy₀⟩ fun j hj hq => ?_)
    (uIcc_subset_complement ⟨hr', hm, hy₀⟩ ⟨hw, hu, hy₀⟩ fun j hj hq => ?_) <;>
    rw [mem_uIcc_iff] at hq <;> obtain ⟨hq1, hq2, hq3⟩ := hq <;>
    simp only [uIcc_self, mem_singleton_iff, uIcc_of_le hm.1, uIcc_of_le hm.2] at hq1 hq2 hq3
  · exact (h j hj hq3).2.2 hq1 hq2
  · exact (h j hj hq3).1 hq1
  · exact (h j hj hq3).2.1 hq1
  · exact ((h₁ j hj hq3).1 hq1).not_ge hq2.2
  · exact ((h₁ j hj hq3).2 hq1).not_ge hq2.1
  · exact ((h₀ j hj hq3).1 (uIcc_comm e r ▸ hq1)).not_ge hq2.2
  · exact ((h₀ j hj hq3).2 (uIcc_comm r w ▸ hq1)).not_ge hq2.1


/-- The loop through a gap counted from the end of a window. -/
theorem gapLoop_eq_add {u v y : ℝ} {l L : List Bool} (h : T.IsLevelWord 0 T.width y l)
    (hL : T.IsLevelWord 0 u y L) (hy : y ∈ Icc 0 T.height) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ T.width) (hc : ∀ j ∈ T.jets, j.1.2.2 = y → j.1.1 ≠ v) :
    gapLoop T y (L.length + (T.levelJets u v y).ncard) = regionLoop T v y := by
  obtain ⟨l', hl'⟩ := h.exists_restrict le_rfl hv fun j hj hjy => ⟨(h.1 j hj hjy).1, hc j hj hjy⟩
  rw [← gapLoop_eq ⟨hu.trans huv, hv⟩ hy hl', ← hl'.2.ncard_levelJets,
    ncard_levelJets_split hu huv (fun j hj hjy => (hL.1 j hj hjy).2) hl'.2.finite_levelJets,
    hL.2.ncard_levelJets]

/-- **The gap loops at a crossing.** -/
theorem IsWordIn.gapLoop_cross {z₁ z₂ : ℝ} (h : T.IsWordIn 0 T.width z₁ z₂ [] [s])
    (hs : s.gen = .box b) (h₁ : 0 ≤ z₁) (h₂ : z₂ ≤ T.height) {n : ℕ} (hn : s.left.length = n) :
    if b.1 then gapLoop T z₁ n * (gapLoop T z₁ (n + 1))⁻¹ =
        gapLoop T z₂ (n + 1) * (gapLoop T z₂ (n + 2))⁻¹
      else gapLoop T z₁ (n + 1) * (gapLoop T z₁ (n + 2))⁻¹ =
        gapLoop T z₂ n * (gapLoop T z₂ (n + 1))⁻¹ := by
  obtain ⟨ζ, hζ, hlay, hev⟩ := h.exists_node h₁ h₂
  obtain ⟨u, v, m, D, hu, huv, hv, hm, hD, hbD, hstr⟩ := hlay.exists_two_strands hs hζ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hstr.and
    ((hlay.eventually_nhds hζ).and (show ∀ᶠ y in 𝓝 ζ, y ∈ Icc 0 T.height from
      Icc_mem_nhds hζ.1 hζ.2)))
  obtain ⟨y₀, hy₀, hlt, hε₀⟩ := (((hev n).1.and ((hev (n + 1)).1.and (hev (n + 2)).1)).and
    ((eventually_mem_nhdsWithin (s := Iio ζ)).and (show ∀ᶠ y in _, dist y ζ < ε from
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ζ hε)))).exists
  obtain ⟨y₁, hy₁, hgt, hε₁⟩ := (((hev n).2.and ((hev (n + 1)).2.and (hev (n + 2)).2)).and
    ((eventually_mem_nhdsWithin (s := Ioi ζ)).and (show ∀ᶠ y in _, dist y ζ < ε from
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ζ hε)))).exists
  rw [← hy₀.1, ← hy₀.2.1, ← hy₀.2.2, ← hy₁.1, ← hy₁.2.1, ← hy₁.2.2]
  -- two points on a level
  have two : ∀ {y : ℝ} {P Q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}, dist y ζ < ε → y ≠ ζ →
      T.levelJets u v y = {P, Q} → P.1.1 < Q.1.1 →
      ∃ x ∈ Icc u v, gapLoop T y n = regionLoop T u y ∧ gapLoop T y (n + 1) = regionLoop T x y ∧
        gapLoop T y (n + 2) = regionLoop T v y ∧ ∀ j ∈ T.jets, j.1.2.2 = y →
          (j.1.1 ∈ Icc u x → j = P) ∧ (j.1.1 ∈ Icc x v → j = Q) := by
    intro y P Q hy hne hPQ hlt
    obtain ⟨⟨hc, h2⟩, hreg, hyb⟩ := hball hy
    obtain ⟨l, hl⟩ : ∃ l, T.IsLevelWord 0 T.width y l := by
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨_, hreg.1 h⟩, ⟨_, hreg.2 h⟩]
    have hL := (h2 hne).1
    have hP : P ∈ T.levelJets u v y := by rw [hPQ]; exact mem_insert _ _
    have hQ : Q ∈ T.levelJets u v y := by rw [hPQ]; exact mem_insert_of_mem _ rfl
    obtain ⟨x, hPx, hxQ⟩ := exists_between hlt
    have hux : u < x := hP.2.2.1.trans hPx
    have hxv : x < v := hxQ.trans hQ.2.2.2
    have hor : ∀ j ∈ T.levelJets u v y, j = P ∨ j = Q := fun j hj => by rw [hPQ] at hj; exact hj
    have hx : ∀ j ∈ T.jets, j.1.2.2 = y → j.1.1 ≠ x := fun j hj hjy e => by
      rcases hor j ⟨hj, hjy, e ▸ hux, e ▸ hxv⟩ with rfl | rfl
      exacts [hPx.ne e, hxQ.ne' e]
    have hone : T.levelJets u x y = {P} := by
      refine eq_singleton_iff_unique_mem.2 ⟨⟨hP.1, hP.2.1, hP.2.2.1, hPx⟩, fun j hj => ?_⟩
      rcases hor j ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.trans hxv⟩ with rfl | rfl
      exacts [rfl, absurd hj.2.2.2 hxQ.not_gt]
    refine ⟨x, ⟨hux.le, hxv.le⟩, ?_, ?_, ?_, fun j hj hjy => ⟨fun hjx => ?_, fun hjx => ?_⟩⟩
    · rw [← hn, gapLoop_eq ⟨hu.le, (huv.trans hv).le⟩ hyb hL]
    · rw [← gapLoop_eq_add hl hL hyb hu.le hux.le (hxv.trans hv).le hx, hone, ncard_singleton, hn]
    · rw [← gapLoop_eq_add hl hL hyb hu.le huv.le hv.le fun j hj hjy => (hc j hj hjy).2.1, hPQ,
        ncard_pair (fun e => hlt.ne (by rw [e])), hn]
    · rcases hor j ⟨hj, hjy, lt_of_le_of_ne hjx.1 (hc j hj hjy).1.symm, hjx.2.trans_lt hxv⟩
        with rfl | rfl
      exacts [rfl, absurd hjx.2 hxQ.not_ge]
    · rcases hor j ⟨hj, hjy, hux.trans_le hjx.1, lt_of_le_of_ne hjx.2 (hc j hj hjy).2.1⟩
        with rfl | rfl
      exacts [absurd hjx.1 hPx.not_ge, rfl]
  obtain ⟨-, A₀, B₀, hAB₀, hA₀, hB₀, hD₀⟩ := (hball hε₀).1.2 (ne_of_lt hlt)
  obtain ⟨-, A₁, B₁, hAB₁, hA₁, hB₁, hD₁⟩ := (hball hε₁).1.2 (ne_of_gt hgt)
  have hyb₀ := (hball hε₀).2.2
  have hyb₁ := (hball hε₁).2.2
  have hu' : u ∈ Icc 0 T.width := ⟨hu.le, (huv.trans hv).le⟩
  have hv' : v ∈ Icc 0 T.width := ⟨(hu.trans huv).le, hv.le⟩
  have hmid : ∀ j ∈ T.jets, j.1.2.2 ∈ uIcc y₀ y₁ → j.1.1 ≠ u ∧ j.1.1 ≠ v ∧
      (u ≤ j.1.1 → j.1.1 ≤ v → j.1.2.1 ≠ m) := fun j hj hjy => by
    refine (hball ?_).1.1 j hj rfl
    rw [Real.dist_eq, abs_lt] at hε₀ hε₁ ⊢
    rw [uIcc_of_le (hlt.trans hgt).le] at hjy
    constructor <;> linarith [hjy.1, hjy.2]
  have hside : ∀ {x}, x ∈ Icc 0 T.width → (∀ j ∈ T.jets, j.1.2.2 ∈ uIcc y₀ y₁ → j.1.1 ≠ x) →
      regionLoop T x y₀ = regionLoop T x y₁ := fun {x} hx h =>
    regionLoop_eq_of_forall hx hx hyb₀ hyb₁ fun j hj hjx hjy => h j hj hjy (by simpa using hjx)
  have hsu := hside hu' fun j hj hjy => (hmid j hj hjy).1
  have hsv := hside hv' fun j hj hjy => (hmid j hj hjy).2.1
  have right : ∀ {p q r : ℝ}, 0 < p → 0 < p * (q - r) → r < q := fun hp h =>
    sub_pos.1 ((mul_pos_iff_of_pos_left hp).1 h)
  have left : ∀ {p q r : ℝ}, p < 0 → 0 < p * (q - r) → q < r := fun hp h => not_le.1 fun hle =>
    h.not_ge (mul_nonpos_of_nonpos_of_nonneg hp.le (sub_nonneg.2 hle))
  split_ifs with hb
  · have hpos := hbD.1 hb
    obtain ⟨x₁, hx₁, -, g₁, g₂, hj₁⟩ := two hε₁ (ne_of_gt hgt) (hAB₁.trans (pair_comm _ _))
      (right (mul_pos hpos (sub_pos.2 hgt)) hD₁)
    obtain ⟨x₀, hx₀, g₃, g₄, -, hj₀⟩ := two hε₀ (ne_of_lt hlt) hAB₀
      (left (mul_neg_of_pos_of_neg hpos (sub_neg.2 hlt)) hD₀)
    rw [g₁, g₂, g₃, g₄, hsu, ← hsv]
    refine (regionLoop_cross_of_jets hm hu' hv' (Icc_subset_uIcc hx₁) (Icc_subset_uIcc hx₀) hyb₀
      hyb₁ (fun j hj hjy => ?_) (fun j hj hjy => ?_) fun j hj hjy => ?_).symm
    · rw [uIcc_of_le huv.le]
      exact ⟨(hmid j hj hjy).1, (hmid j hj hjy).2.1, fun hx => (hmid j hj hjy).2.2 hx.1 hx.2⟩
    · rw [uIcc_of_le hx₁.1, uIcc_of_le hx₁.2]
      exact ⟨fun hx => (hj₁ j hj hjy).1 hx ▸ hB₁, fun hx => (hj₁ j hj hjy).2 hx ▸ hA₁⟩
    · rw [uIcc_of_le hx₀.1, uIcc_of_le hx₀.2]
      exact ⟨fun hx => (hj₀ j hj hjy).2 hx ▸ hB₀, fun hx => (hj₀ j hj hjy).1 hx ▸ hA₀⟩
  · have hneg : D < 0 := lt_of_le_of_ne (not_lt.1 fun h => hb (hbD.2 h)) hD
    obtain ⟨x₁, hx₁, g₁, g₂, -, hj₁⟩ := two hε₁ (ne_of_gt hgt) hAB₁
      (left (mul_neg_of_neg_of_pos hneg (sub_pos.2 hgt)) hD₁)
    obtain ⟨x₀, hx₀, -, g₃, g₄, hj₀⟩ := two hε₀ (ne_of_lt hlt) (hAB₀.trans (pair_comm _ _))
      (right (mul_pos_of_neg_of_neg hneg (sub_neg.2 hlt)) hD₀)
    have key := regionLoop_cross_of_jets hm hv' hu' (uIcc_comm u v ▸ Icc_subset_uIcc hx₁)
      (uIcc_comm u v ▸ Icc_subset_uIcc hx₀) hyb₀ hyb₁ (fun j hj hjy => ?_) (fun j hj hjy => ?_)
      fun j hj hjy => ?_
    · rw [g₁, g₂, g₃, g₄, ← hsu, hsv, ← inv_inj, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, key]
    · rw [uIcc_of_ge huv.le]
      exact ⟨(hmid j hj hjy).2.1, (hmid j hj hjy).1, fun hx => (hmid j hj hjy).2.2 hx.1 hx.2⟩
    · rw [uIcc_of_ge hx₁.1, uIcc_of_ge hx₁.2]
      exact ⟨fun hx => (hj₁ j hj hjy).2 hx ▸ hB₁, fun hx => (hj₁ j hj hjy).1 hx ▸ hA₁⟩
    · rw [uIcc_of_ge hx₀.1, uIcc_of_ge hx₀.2]
      exact ⟨fun hx => (hj₀ j hj hjy).1 hx ▸ hB₀, fun hx => (hj₀ j hj hjy).2 hx ▸ hA₀⟩

end TangleB
