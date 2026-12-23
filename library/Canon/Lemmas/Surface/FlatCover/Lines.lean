/-
Complete leaves of an irreducible flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.CompleteLeaves
import Canon.Lemmas.Surface.FlatCover.Injective
import Canon.Lemmas.Surface.FlatCover.Quadrilateral
import Canon.Lemmas.Surface.FlatCover.SideOrder
import Canon.Lemmas.Surface.FlatCover.Parity.Side

/-!
# Complete leaves

In an irreducible structure two horizontal leaves have one distance along vertical segments,
every leaf is a closed embedded line, and it cuts the surface into two connected sides; a
vertical segment crossing it has its two halves on different sides. Everything holds with the
foliations exchanged through `IsIrreducible.rotate`.

* `Surface.FlatCover.vdist_eq`: the distance of two leaves.
* `Surface.FlatCover.isClosedEmbedding_leaf`, `exists_nhds_transversal`.
* `Surface.FlatCover.leaf_sides`, `up_subset_up`: the sides of a leaf.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  {D : FlatCover G X} {l l' g : ℝ → X} {s : Set ℝ} {t₀ u₀ : ℝ}

/-! ### The distance of two leaves -/

omit [T2Space X] in
/-- A vertical segment between two parameters, with parameters starting at zero. -/
theorem IsVSeg.exists_normal {a b : ℝ} (hg : D.IsVSeg g (uIcc a b)) :
    ∃ m, D.IsVSeg m (Icc 0 |b - a|) ∧ m 0 = g a ∧ m |b - a| = g b := by
  rcases le_total a b with h | h
  · refine ⟨fun u => g (u + a), hg.comp_add_const a fun u hu => ?_, by simp, ?_⟩
    · rw [uIcc_of_le h, mem_Icc]
      rw [abs_of_nonneg (sub_nonneg.2 h)] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · simp [abs_of_nonneg (sub_nonneg.2 h)]
  · refine ⟨fun u => g (a - u), hg.comp_const_sub a fun u hu => ?_, by simp, ?_⟩
    · rw [uIcc_of_ge h, mem_Icc]
      rw [abs_of_nonpos (sub_nonpos.2 h)] at hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · simp [abs_of_nonpos (sub_nonpos.2 h)]

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Two vertical segments with a common start which end on one leaf have the same length. -/
theorem vdist_eq_of_start (P : D.IsIrreducible) {m m' : ℝ → X} {b b' : ℝ} (hb : 0 < b)
    (hb' : 0 < b') (hl : D.IsHSeg l univ) (hm : D.IsVSeg m (Icc 0 b))
    (hm' : D.IsVSeg m' (Icc 0 b')) (h0 : m 0 = m' 0) (hmb : m b ∈ range l)
    (hm'b : m' b' ∈ range l) : b = b' := by
  obtain ⟨x, hx⟩ := hmb
  obtain ⟨x', hx'⟩ := hm'b
  -- the vertical segments are horizontal after a quarter turn
  have turn : ∀ {m : ℝ → X} {b : ℝ}, D.IsVSeg m (Icc 0 b) → D.rotate.IsHSeg m (Icc 0 b) :=
    fun {m b} hm => isHSeg_rotate.2 (by
      simpa using hm.comp_const_sub 0 (s' := -Icc 0 b) fun u hu => by
        simpa [and_comm, neg_le] using hu)
  rcases (turn hm').eqOn_or_glue (turn hm) hb' hb h0.symm with heq | hglue
  · rcases le_total b b' with h | h
    · exact (meet_unique P ordConnected_univ ordConnected_Icc hl hm' (mem_univ x) (mem_univ x')
        ⟨hb.le, h⟩ ⟨hb'.le, le_rfl⟩
        (hx.trans (heq ⟨hb.le, le_min h le_rfl⟩).symm) hx').2
    · exact ((meet_unique P ordConnected_univ ordConnected_Icc hl hm (mem_univ x') (mem_univ x)
        ⟨hb'.le, h⟩ ⟨hb.le, le_rfl⟩
        (hx'.trans (heq ⟨hb'.le, le_min le_rfl h⟩)) hx).2).symm
  · -- in opposite directions they form one segment meeting the leaf twice
    exfalso
    rw [isHSeg_rotate] at hglue
    have := (meet_unique P ordConnected_univ (ordConnected_Icc (a := -b) (b := b')) hl
      (hglue.mono (by simp)) (mem_univ x) (mem_univ x') ⟨le_rfl, by linarith⟩
      ⟨by linarith, le_rfl⟩ (by simp [hb.le, hx])
      (by simp [not_le.2 (neg_neg_of_pos hb'), hx'])).2
    linarith

/-- **The distance of two leaves.** Vertical segments from one complete leaf to another have the
same length. -/
theorem vdist_eq (P : D.IsIrreducible) {g' : ℝ → X} {a b a' b' : ℝ} (hl : D.IsHSeg l univ)
    (hl' : D.IsHSeg l' univ) (hg : D.IsVSeg g (uIcc a b)) (hg' : D.IsVSeg g' (uIcc a' b'))
    (ha : g a ∈ range l) (hb : g b ∈ range l') (ha' : g' a' ∈ range l)
    (hb' : g' b' ∈ range l') : |b - a| = |b' - a'| := by
  by_cases hne : (range l ∩ range l').Nonempty
  · -- a segment from a leaf to itself is a point
    rw [← hl.range_eq hl' hne] at hb hb'
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    obtain ⟨x', hx'⟩ := ha'
    obtain ⟨y', hy'⟩ := hb'
    rw [(meet_unique P ordConnected_univ ordConnected_uIcc hl hg (mem_univ x) (mem_univ y)
        left_mem_uIcc right_mem_uIcc hx hy).2,
      (meet_unique P ordConnected_univ ordConnected_uIcc hl hg' (mem_univ x') (mem_univ y')
        left_mem_uIcc right_mem_uIcc hx' hy').2, sub_self, sub_self]
  obtain ⟨m, hm, em, emb⟩ := hg.exists_normal
  obtain ⟨m', hm', em', emb'⟩ := hg'.exists_normal
  set B := |b - a|
  set B' := |b' - a'|
  have hpos : ∀ {a b : ℝ} {g : ℝ → X}, g a ∈ range l → g b ∈ range l' → 0 < |b - a| :=
    fun h1 h2 => abs_pos.2 (sub_ne_zero.2 fun e => hne ⟨_, h1, e ▸ h2⟩)
  have hB : 0 < B := hpos ha hb
  have hB' : 0 < B' := hpos ha' hb'
  obtain ⟨x, hx⟩ := em ▸ ha
  obtain ⟨x', hx'⟩ := em' ▸ ha'
  obtain ⟨y, hy⟩ := emb ▸ hb
  obtain ⟨y', hy'⟩ := emb' ▸ hb'
  rcases eq_or_ne x x' with rfl | hxx
  · exact vdist_eq_of_start P hB hB' hl' hm hm' (hx.symm.trans hx') ⟨y, hy⟩ ⟨y', hy'⟩
  rcases eq_or_ne y y' with rfl | hyy
  · exact vdist_eq_of_start P hB hB' hl
      (hm.comp_const_sub B fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (hm'.comp_const_sub B' fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (by simp only [sub_zero]; exact hy.symm.trans hy') ⟨x, by simpa using hx⟩
      ⟨x', by simpa using hx'⟩
  -- the piece of a leaf between two points, with parameters starting at zero
  have piece : ∀ {l : ℝ → X} {x x' : ℝ}, D.IsHSeg l univ → x ≠ x' →
      ∃ h A, 0 < A ∧ D.IsHSeg h (Icc 0 A) ∧ h 0 = l x ∧ h A = l x' := by
    intro l x x' hl hxx
    rcases lt_or_gt_of_ne hxx with h | h
    · exact ⟨fun u => l (u + x), x' - x, sub_pos.2 h, hl.comp_add_const x (mapsTo_univ _ _),
        by simp, by simp⟩
    · exact ⟨fun u => l (x - u), x - x', sub_pos.2 h, hl.comp_const_sub x (mapsTo_univ _ _),
        by simp, by simp⟩
  obtain ⟨h, A, hA, hh, h0, hA'⟩ := piece hl hxx
  obtain ⟨h', A', hA0, hh', h0', hA''⟩ := piece hl' hyy
  exact ((exists_rectangle P hA hB hA0 hB' hh hm' hm hh' (h0.trans hx) (hA'.trans hx')
    (hy.symm.trans h0'.symm) (hA''.trans hy')).2.1).symm

/-! ### Leaves are closed lines -/

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A complete leaf is continuous. -/
theorem IsHSeg.continuous (hl : D.IsHSeg l univ) : Continuous l :=
  continuousOn_univ.1 hl.continuousOn

omit [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The half disc maps of a star repeat after half its period. -/
theorem halfMap_emod (q : D.Special) (j : ℤ) {n : ℕ} (hn : D.period q = 2 * n) :
    D.halfMap q j = D.halfMap q (j % (n : ℤ)) := by
  have h : ∀ i : ℤ, D.quarter q (2 * j + i) = D.quarter q (2 * (j % n) + i) := fun i =>
    quarter_eq_of_dvd q ⟨j / n, by
      rw [hn]
      push_cast
      linarith [Int.emod_add_mul_ediv j (n : ℤ)]⟩
  funext z
  have h0 := h 0
  simp only [add_zero] at h0
  simp only [halfMap, h0, h 1]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- A complete leaf which passes a height `y` of a half disc crosses its vertical diameter. -/
theorem IsHSeg.exists_cross_halfMap (hl : D.IsHSeg l univ) (q : D.Special) (j : ℤ) {x : X}
    (hx : D.point q = some x) {w : ℂ} (hw : w ∈ halfDisc (D.radius / 4)) {t : ℝ}
    (ht : l t = D.halfMap q j w) :
    w.im ∈ Ioo 0 D.radius ∧
      ∃ t₀, |t - t₀| ≤ D.radius ∧ l t₀ = D.halfMap q j ((w.im : ℂ) * I) := by
  obtain ⟨him, hw0, hwn⟩ := hw
  have hR := D.radius_pos
  have hre := abs_re_le_norm w
  have hima := abs_im_le_norm w
  have hmem : ∀ u : ℝ, |u| ≤ |w.re| → (u : ℂ) + (w.im : ℂ) * I ≠ 0 →
      (u : ℂ) + (w.im : ℂ) * I ∈ halfDisc D.radius := fun u hu hne => by
    refine ⟨by simpa using him, hne, ?_⟩
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, add_zero, zero_add]
    linarith
  -- the line at this height, towards the vertical diameter
  set S := {u : ℝ | |u| ≤ |w.re| ∧ 0 ≤ u * w.re ∧ (u : ℂ) + (w.im : ℂ) * I ≠ 0}
  have hwS : w.re ∈ S := ⟨le_rfl, mul_self_nonneg _, by rwa [re_add_im]⟩
  have hh : D.IsHSeg (fun u => D.halfMap q j ((u : ℂ) + (w.im : ℂ) * I)) S :=
    isHSeg_line (D.isNatural_halfMap q j) _ fun u hu => hmem u hu.1 hu.2.2
  have hconv : IsPreconnected S := by
    refine isPreconnected_iff_ordConnected.2 ⟨fun a ha b hb u hu => ?_⟩
    refine ⟨abs_le.2 ⟨by linarith [(abs_le.1 ha.1).1, hu.1], by linarith [(abs_le.1 hb.1).2, hu.2]⟩,
      ?_, fun h => ?_⟩
    · rcases le_total 0 w.re with h | h
      · exact le_trans ha.2.1 (mul_le_mul_of_nonneg_right hu.1 h)
      · exact le_trans hb.2.1 (mul_le_mul_of_nonpos_right hu.2 h)
    · have hi : w.im = 0 := by simpa using congrArg Complex.im h
      have hu0 : u = 0 := by simpa using congrArg Complex.re h
      have hr0 : w.re ≠ 0 := fun h0 => hw0 (Complex.ext h0 hi)
      have ha' : a ≠ 0 := fun e => ha.2.2 (by simp [e, hi])
      have hb' : b ≠ 0 := fun e => hb.2.2 (by simp [e, hi])
      rcases hr0.lt_or_gt with h | h
      · exact hb' (le_antisymm (by nlinarith [hb.2.1]) (hu0 ▸ hu.2))
      · exact ha' (le_antisymm (hu0 ▸ hu.1) (by nlinarith [ha.2.1]))
  obtain ⟨σ, hσ⟩ := hl.exists_reparam hh hconv hwS (u₀ := t) (by rw [re_add_im, ht])
  set t₀ : ℝ := ((σ : ℤ) : ℝ) * (0 - w.re) + t
  -- at height zero the line runs into the special point
  have hy : w.im ≠ 0 := by
    intro hi
    have hr0 : w.re ≠ 0 := fun h0 => hw0 (Complex.ext h0 hi)
    have hlim : Tendsto (fun a : ℝ => l (((σ : ℤ) : ℝ) * (a * w.re - w.re) + t)) (𝓝[>] 0)
        (𝓝 (l t₀)) :=
      (((hl.continuous.comp (by fun_prop)).tendsto' 0 _ (by simp [t₀])).mono_left
        nhdsWithin_le_nhds)
    have hS : ∀ᶠ a : ℝ in 𝓝[>] 0, a * w.re ∈ S := by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with a ha
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos ha.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ha.2
      · exact mul_assoc a w.re w.re ▸ mul_nonneg ha.1.le (mul_self_nonneg _)
      · simpa [hi] using And.intro ha.1.ne' hr0
    have hlim' : Tendsto (fun a : ℝ => D.halfMap q j (((a * w.re : ℝ) : ℂ) + (w.im : ℂ) * I))
        (𝓝[>] 0) (𝓝 x) := by
      have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, ((a * |w.re| : ℝ) : ℂ) ∈ quarterDisc D.radius := by
        filter_upwards [Ioc_mem_nhdsGT one_pos] with a ha
        exact ofReal_mem_quarterDisc ⟨mul_pos ha.1 (abs_pos.2 hr0),
          (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans_lt (by linarith)⟩
      have hk : ∀ k, Tendsto (fun a : ℝ => D.quarter q k ((a * |w.re| : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 x) :=
        fun k => (D.tendsto_point q x hx k).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds) ha)
      rcases hr0.lt_or_gt with h | h
      · refine (hk (2 * j + 2)).congr' ?_
        filter_upwards [Ioc_mem_nhdsGT one_pos] with a ha'
        rw [← D.halfMap_neg_ofReal q j (mul_pos ha'.1 (abs_pos.2 hr0))
          ((mul_le_of_le_one_left (abs_nonneg _) ha'.2).trans_lt (by linarith))]
        simp [abs_of_neg h, hi]
      · refine (hk (2 * j)).congr' ?_
        filter_upwards [Ioc_mem_nhdsGT one_pos] with a ha'
        rw [← D.halfMap_ofReal q j (mul_pos ha'.1 (abs_pos.2 hr0)).le]
        simp [abs_of_pos h, hi]
    refine hl.point_ne (mem_univ t₀) q (hx.trans (congrArg some ?_))
    exact tendsto_nhds_unique_of_eventuallyEq hlim' hlim (hS.mono fun a ha => hσ ha)
  have hy' : 0 < w.im := lt_of_le_of_ne him hy.symm
  refine ⟨⟨hy', by linarith [le_abs_self w.im]⟩, t₀, ?_, ?_⟩
  · have : |t - t₀| = |w.re| := by
      rcases Int.units_eq_one_or σ with h | h <;> simp [t₀, h]
    rw [this]
    linarith
  · simpa [t₀] using (hσ (show (0 : ℝ) ∈ S from ⟨by simp, by simp, by simpa using hy⟩)).symm

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Transversals.** Near each point every leaf crosses one of finitely many short vertical
segments, at a bounded distance along the leaf. -/
theorem exists_nhds_transversal (x : X) :
    ∃ U ∈ 𝓝 x, ∃ (n : ℕ) (v : Fin n → ℝ → X) (a b : Fin n → ℝ) (R : ℝ),
      (∀ i, D.IsVSeg (v i) (Ioo (a i) (b i))) ∧ ∀ l, D.IsHSeg l univ → ∀ t, l t ∈ U →
        ∃ i, ∃ s ∈ Ioo (a i) (b i), ∃ t₀, |t - t₀| ≤ R ∧ l t₀ = v i s := by
  by_cases hx : ∃ q, D.point q = some x
  · obtain ⟨q, hq⟩ := hx
    have hR := D.radius_pos
    have hp : D.period q ≠ 0 := fun h => by
      rw [(D.period_eq_zero_iff q).1 h] at hq
      exact Option.some_ne_none x hq.symm
    obtain ⟨n, hn⟩ := D.even_period q
    rw [← two_mul] at hn
    have hn0 : 0 < n := by omega
    refine ⟨_, D.mem_nhds_point q x hq (D.radius / 4) ⟨by linarith, by linarith⟩, n,
      fun i u => D.halfMap q (i : ℕ) ((u : ℂ) * I), fun _ => 0, fun _ => D.radius, D.radius,
      fun i => ?_, fun l hl t ht => ?_⟩
    · simpa using isVSeg_comp (D.isNatural_halfMap q (i : ℕ)) 1 0 (s := Ioo 0 D.radius)
        fun u hu => show _ ∈ halfDisc D.radius from
          ⟨by simpa using hu.1.le, by simp [hu.1.ne'],
            by simpa [abs_of_pos hu.1] using hu.2⟩
    · rcases ht with ht | ht
      · exact absurd (ht ▸ hq) (hl.point_ne (mem_univ t) q)
      · obtain ⟨k, z, hz, hzt⟩ := mem_iUnion.1 ht
        obtain ⟨j, w, hw, hjw⟩ := D.exists_halfMap_eq q k (by linarith) hz
        obtain ⟨hy, t₀, ht₀, he⟩ := hl.exists_cross_halfMap q j hq hw (hzt.symm.trans hjw.symm)
        have hlt : (j % (n : ℤ)).toNat < n := by
          have := Int.emod_lt_of_pos j (Int.ofNat_lt.2 hn0)
          omega
        refine ⟨⟨_, hlt⟩, w.im, hy, t₀, ht₀, he.trans ?_⟩
        show D.halfMap q j _ = D.halfMap q ((j % (n : ℤ)).toNat : ℤ) _
        rw [halfMap_emod q j hn,
          Int.toNat_of_nonneg (Int.emod_nonneg j (Int.natCast_ne_zero.2 hn0.ne'))]
  · obtain ⟨e, he, hxe⟩ := D.exists_chart x (not_exists.1 hx)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source hxe))
    refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) (ε / 2),
      (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨hxe, Metric.mem_ball_self (half_pos hε)⟩,
      1, fun _ u => e.symm ((u : ℂ) * I + e x), fun _ => -(ε / 2), fun _ => ε / 2, ε,
      fun _ => ?_, fun l hl t ht => ?_⟩
    · simpa using isVSeg_comp (D.isNatural_symm he) 1 (e x) (s := Ioo (-(ε / 2)) (ε / 2))
        fun u hu => hball (by
          simp only [Units.val_one, Int.cast_one, one_mul, Metric.mem_ball, dist_eq_norm,
            add_sub_cancel_right, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
          linarith [abs_lt.2 hu])
    · obtain ⟨hts, htb⟩ := ht
      rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at htb
      set d := e (l t) - e x
      have hd1 := (abs_re_le_norm d).trans_lt htb
      have hd2 := (abs_im_le_norm d).trans_lt htb
      have hh : D.IsHSeg (fun u => e.symm ((u : ℂ) + ((d.im : ℂ) * I + e x))) (uIcc d.re 0) :=
        isHSeg_line (D.isNatural_symm he) _ fun u hu => hball (by
          simp only [Metric.mem_ball, dist_eq_norm]
          refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
          have := abs_sub_left_of_mem_uIcc (uIcc_comm d.re 0 ▸ hu)
          simp only [sub_zero] at this
          simp
          linarith)
      obtain ⟨σ, hσ⟩ := hl.exists_reparam hh isPreconnected_uIcc left_mem_uIcc (u₀ := t) (by
        rw [show (d.re : ℂ) + ((d.im : ℂ) * I + e x) = e (l t) by
          rw [← add_assoc, re_add_im, sub_add_cancel], e.left_inv hts])
      refine ⟨0, d.im, abs_lt.1 hd2, ((σ : ℤ) : ℝ) * (0 - d.re) + t, ?_, ?_⟩
      · rcases Int.units_eq_one_or σ with h | h <;> simp [h] <;> linarith
      · simpa using (hσ right_mem_uIcc).symm

/-- Each point has a neighbourhood whose parameters on a leaf are bounded. -/
theorem exists_nhds_bounded (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ R, ∀ t, l t ∈ U → |t| ≤ R := by
  obtain ⟨U, hU, n, v, a, b, R, hv, hcross⟩ := exists_nhds_transversal (D := D) x
  have huniq : ∀ i, {t₀ | ∃ s ∈ Ioo (a i) (b i), l t₀ = v i s}.Subsingleton := by
    rintro i t ⟨s, hs, hts⟩ t' ⟨s', hs', hts'⟩
    exact (meet_unique P ordConnected_univ ordConnected_Ioo hl (hv i) (mem_univ t) (mem_univ t')
      hs hs' hts hts').1
  obtain ⟨M, hM⟩ := (finite_iUnion fun i => (huniq i).finite).image (|·|) |>.bddAbove
  refine ⟨U, hU, M + R, fun t ht => ?_⟩
  obtain ⟨i, s, hs, t₀, ht₀, he⟩ := hcross l hl t ht
  linarith [abs_sub_abs_le_abs_sub t t₀,
    hM (mem_image_of_mem (|·|) (mem_iUnion.2 ⟨i, s, hs, he⟩))]

/-- **A complete leaf is a closed embedded line.** -/
theorem isClosedEmbedding_leaf (P : D.IsIrreducible) (hl : D.IsHSeg l univ) :
    IsClosedEmbedding l := by
  refine .of_continuous_injective_isClosedMap hl.continuous (P.noInvariantLeaf l hl).1
    fun C hC => ?_
  refine closure_subset_iff_isClosed.1 fun x hx => ?_
  obtain ⟨U, hU, R, hR⟩ := exists_nhds_bounded P hl x
  have hc : IsClosed (l '' (C ∩ Icc (-R) R)) :=
    ((isCompact_Icc.inter_left hC).image hl.continuous).isClosed
  refine image_mono inter_subset_left (hc.closure_subset
    (mem_closure_iff_nhds.2 fun V hV => ?_))
  obtain ⟨_, ⟨hzV, hzU⟩, t, ht, rfl⟩ := mem_closure_iff_nhds.1 hx _ (inter_mem hV hU)
  exact ⟨l t, hzV, mem_image_of_mem l ⟨ht, abs_le.1 (hR t hzU)⟩⟩

/-! ### The sides of a leaf -/

/-- In a natural chart a complete leaf is a horizontal line near each of its points. -/
theorem isLine_leaf (P : D.IsIrreducible) (hl : D.IsHSeg l univ) {t : ℝ}
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (hx : l t ∈ e.source) :
    D.IsLine (range l) e im (l t) := by
  obtain ⟨σ, c, hev⟩ := D.exists_reading hl (mem_image_of_mem ofReal (mem_univ t)) he
    (by simpa using hx)
  simp only [nhdsWithin_real, eventually_map, nhdsWithin_univ, ofReal_re] at hev
  have him : ∀ᶠ u in 𝓝 t, (e (l u)).im = c.im := hev.mono fun u hu => by
    rw [hu.2]
    simp
  have hfwd : ∀ᶠ y in 𝓝[range l] l t, (e y).im = c.im := by
    rw [← (isClosedEmbedding_leaf P hl).isEmbedding.map_nhds_eq t, eventually_map]
    exact him
  have hlim : Tendsto (fun y => ((σ : ℤ) : ℝ) * ((e y).re - c.re)) (𝓝 (l t)) (𝓝 t) := by
    have h : ContinuousAt (fun y => ((σ : ℤ) : ℝ) * ((e y).re - c.re)) (l t) :=
      ((continuous_re.continuousAt.comp (e.continuousAt hx)).sub continuousAt_const).const_mul _
    convert h.tendsto using 2
    rw [hev.self_of_nhds.2]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine ⟨he, hx, Or.inr rfl, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 hfwd, hlim.eventually hev,
    e.open_source.eventually_mem hx] with y h1 h2 hys
  rw [him.self_of_nhds]
  refine ⟨h1, fun hy => ⟨_, e.injOn h2.1 hys (h2.2.trans (Complex.ext ?_ ?_))⟩⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  · simpa using hy.symm

/-- Near each point a complete leaf has two connected sides. -/
theorem exists_halves (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (t : ℝ) :
    ∃ B Bu Bl : Set X, IsOpen B ∧ l t ∈ B ∧ IsPreconnected Bu ∧ IsPreconnected Bl ∧
      B \ range l = Bu ∪ Bl ∧ B ∩ range l ⊆ closure Bu ∩ closure Bl := by
  obtain ⟨e, he, -, -, hs, -⟩ := isHSeg_iff.1 hl t (mem_univ t)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (e.open_target.mem_nhds (e.map_source hs))
      ((e.continuousAt_symm (e.map_source hs)).preimage_mem_nhds (by
        rw [e.left_inv hs]; exact (isLine_leaf P hl he hs).eventually_iff)))
  set c := e (l t)
  set B := e.symm '' Metric.ball c ε with hB
  have htar : Metric.ball c ε ⊆ e.target := fun w hw => (hsub hw).1
  have hline : ∀ w ∈ Metric.ball c ε, e.symm w ∈ range l ↔ w.im = c.im := fun w hw => by
    have h : e.symm w ∈ range l ↔ (e (e.symm w)).im = c.im := (hsub hw).2
    rwa [e.right_inv (htar hw)] at h
  have hconn : ∀ S : Set ℂ, Convex ℝ S → IsPreconnected (e.symm '' (Metric.ball c ε ∩ S)) :=
    fun S hS => ((convex_ball c ε).inter hS).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans htar))
  refine ⟨B, _, _, e.isOpen_image_symm_of_subset_target Metric.isOpen_ball htar,
    ⟨c, Metric.mem_ball_self hε, e.left_inv hs⟩,
    hconn {w | c.im < w.im} ((convex_Ioi c.im).linear_preimage imLm),
    hconn {w | w.im < c.im} ((convex_Iio c.im).linear_preimage imLm), ?_, ?_⟩
  · rw [← image_union, ← inter_union_distrib_left]
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hy⟩
      exact ⟨w, ⟨hw, (lt_or_gt_of_ne (mt (hline w hw).2 hy)).symm⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, mt (hline w hw).1 (hne.elim (fun h => ne_of_gt h) fun h => ne_of_lt h)⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, hwl⟩
    have hwc := (hline w hw).1 hwl
    have key : ∀ σ : ℤˣ, ∀ S : Set ℂ, (∀ u > (0 : ℝ), w + ((σ : ℤ) : ℂ) * u * I ∈ S) →
        e.symm w ∈ closure (e.symm '' (Metric.ball c ε ∩ S)) := fun σ S hS => by
      have hlim : Tendsto (fun u : ℝ => w + ((σ : ℤ) : ℂ) * u * I) (𝓝[>] 0) (𝓝 w) :=
        (Continuous.tendsto' (by fun_prop) 0 w (by simp)).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ((e.continuousAt_symm (htar hw)).tendsto.comp hlim) ?_
      filter_upwards [hlim.eventually (Metric.isOpen_ball.mem_nhds hw), self_mem_nhdsWithin]
        with u hu hu0 using ⟨_, ⟨hu, hS u hu0⟩, rfl⟩
    exact ⟨key 1 _ fun u hu => by simpa [hwc] using hu,
      key (-1) _ fun u hu => by simpa [hwc] using hu⟩

/-- A complete leaf has a function which is locally constant off it and changes its sign across
a given point. -/
theorem exists_flip (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (t₀ : ℝ)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (hx : l t₀ ∈ e.source) :
    ∃ f : X → ℤˣ, (∀ y ∉ range l, ∀ᶠ z in 𝓝 y, f z = f y) ∧
      FlipsIn (range l) f e im (l t₀) (-1) := by
  set g : ℤ → ℝ → X := fun n u => l (u + (n + t₀ + 1 / 2))
  have hemb := isClosedEmbedding_leaf P hl
  have htr : pieceSet g (fun _ => 1) = range l := by
    refine Subset.antisymm (iUnion_subset fun n => image_subset_iff.2 fun u _ => mem_range_self _)
      ?_
    rintro _ ⟨u, rfl⟩
    refine mem_iUnion.2 ⟨⌊u - t₀ - 1 / 2⌋, Int.fract (u - t₀ - 1 / 2),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, congrArg l ?_⟩
    rw [Int.fract]
    ring
  have hP : D.IsPieces g fun _ => 1 := by
    refine ⟨fun _ => one_pos, fun n => .inl ((hl.comp_add_const _ (mapsTo_univ _ _))), fun y => ?_⟩
    obtain ⟨U, hU, R, hR⟩ := exists_nhds_bounded P hl y
    refine ⟨U, hU, (finite_Icc ⌊-R - t₀ - 2⌋ ⌈R - t₀ + 2⌉).subset fun n hn => ?_⟩
    obtain ⟨_, ⟨u, ⟨hu0, hu1⟩, rfl⟩, huU⟩ := hn
    have h := abs_le.1 (hR _ huU)
    exact ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩
  have hev : ∀ y, Even (ends g (fun _ => 1) y) := fun y => by
    refine even_iff_two_dvd.2 ⟨{p ∈ passages g (fun _ => 1) y | p.2 = 0}.ncard, ?_⟩
    rw [ends, two_mul]
    refine congrArg₂ (· + ·) rfl (Set.ncard_congr (fun p _ => (p.1 + 1, (0 : ℝ))) ?_ ?_ ?_)
    · rintro ⟨n, u⟩ ⟨⟨-, hu⟩, rfl : u = 1⟩
      refine ⟨⟨⟨le_rfl, zero_le_one⟩, ?_⟩, rfl⟩
      rw [← hu]
      simp only [g]
      push_cast
      ring_nf
    · rintro ⟨n, u⟩ ⟨n', u'⟩ ⟨-, rfl : u = 1⟩ ⟨-, rfl : u' = 1⟩ h
      simpa using h
    · rintro ⟨n, u⟩ ⟨⟨-, hu⟩, rfl : u = 0⟩
      refine ⟨(n - 1, 1), ⟨⟨⟨zero_le_one, le_rfl⟩, ?_⟩, rfl⟩, by simp⟩
      rw [← hu]
      simp only [g]
      push_cast
      ring_nf
  obtain ⟨f, hf⟩ := hP.exists_isSide hev
  refine ⟨f, fun y hy => hf.eventually_eq y trivial (htr.symm ▸ hy), ?_⟩
  have hnear : ∀ᶠ y in 𝓝[range l] l t₀,
      multiplicity g (fun _ => 1) y = 1 := by
    rw [← hemb.isEmbedding.map_nhds_eq t₀, eventually_map]
    filter_upwards [Metric.ball_mem_nhds t₀ (half_pos one_pos)] with u hu
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    have hs : passages g (fun _ => 1) (l u) = {((-1 : ℤ), u - t₀ + 1 / 2)} := by
      ext ⟨n, v⟩
      simp only [passages, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq, g,
        hemb.injective.eq_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, h⟩
        obtain rfl : n = -1 := by
          have h2 : n ≤ -1 := Int.lt_add_one_iff.1 (show n < -1 + 1 by
            exact_mod_cast (show (n : ℝ) < 0 by linarith))
          have h3 : -1 ≤ n := Int.lt_add_one_iff.1 (show -1 < n + 1 by
            exact_mod_cast (show (-1 : ℝ) < n + 1 by linarith))
          omega
        exact ⟨rfl, by push_cast at h; linarith⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, by push_cast; ring⟩
    rw [multiplicity, hs, ncard_singleton]
  have := hf.flipsIn (l t₀) trivial e im 1 (htr.symm ▸ isLine_leaf P hl he hx) (by
    rw [htr]
    exact eventually_nhdsWithin_of_eventually_nhds (eventually_nhdsWithin_iff.1 hnear))
  rw [htr, pow_one] at this
  exact this

/-- **The two sides of a leaf.** A complete leaf cuts the surface into two connected sides, and a
vertical segment crossing it has its two halves on different sides. -/
theorem leaf_sides (P : D.IsIrreducible) (hl : D.IsHSeg l univ) {m : ℝ → X} (hs : s.OrdConnected)
    (hm : D.IsVSeg m s) {t t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) (ht₁ : t₁ < t) (ht₂ : t < t₂)
    (he : m t ∈ range l) :
    IsSidePair (range l) (connectedComponentIn (range l)ᶜ (m t₂))
        (connectedComponentIn (range l)ᶜ (m t₁)) ∧
      (∀ u ∈ s, t < u → m u ∈ connectedComponentIn (range l)ᶜ (m t₂)) ∧
      ∀ u ∈ s, u < t → m u ∈ connectedComponentIn (range l)ᶜ (m t₁) := by
  set L := range l
  set Cu := connectedComponentIn Lᶜ (m t₂)
  set Cd := connectedComponentIn Lᶜ (m t₁)
  obtain ⟨t₀, ht₀⟩ := he
  have htm : t ∈ s := hs.out h₁ h₂ ⟨ht₁.le, ht₂.le⟩
  -- the segment meets the leaf only once
  have hoff : ∀ u ∈ s, u ≠ t → m u ∉ L := fun u hu hne ⟨v, hv⟩ =>
    hne ((meet_unique P ordConnected_univ hs hl hm (mem_univ t₀) (mem_univ v) htm hu ht₀ hv).2).symm
  have hup : ∀ u ∈ s, t < u → m u ∈ Cu := fun u hu htu => by
    have hsub : uIcc t₂ u ⊆ s ∩ Ioi t := fun v hv =>
      ⟨hs.uIcc_subset h₂ hu hv, (lt_min ht₂ htu).trans_le hv.1⟩
    exact ((isPreconnected_uIcc.image m (hm.continuousOn.mono
      (hsub.trans inter_subset_left))).subset_connectedComponentIn (F := Lᶜ)
      (mem_image_of_mem m left_mem_uIcc) (image_subset_iff.2 fun v hv =>
        hoff v (hsub hv).1 (hsub hv).2.ne')) (mem_image_of_mem m right_mem_uIcc)
  have hdown : ∀ u ∈ s, u < t → m u ∈ Cd := fun u hu htu => by
    have hsub : uIcc t₁ u ⊆ s ∩ Iio t := fun v hv =>
      ⟨hs.uIcc_subset h₁ hu hv, hv.2.trans_lt (max_lt ht₁ htu)⟩
    exact ((isPreconnected_uIcc.image m (hm.continuousOn.mono
      (hsub.trans inter_subset_left))).subset_connectedComponentIn (F := Lᶜ)
      (mem_image_of_mem m left_mem_uIcc) (image_subset_iff.2 fun v hv =>
        hoff v (hsub hv).1 (hsub hv).2.ne)) (mem_image_of_mem m right_mem_uIcc)
  have hclosed : IsClosed L := (isClosedEmbedding_leaf P hl).isClosed_range
  have hCu : IsOpen Cu := hclosed.isOpen_compl.connectedComponentIn
  have hCd : IsOpen Cd := hclosed.isOpen_compl.connectedComponentIn
  -- a side function tells them apart
  have hdisj : Disjoint Cu Cd := by
    obtain ⟨e, hec, τ, c, hes, hev⟩ := isVSeg_iff.1 hm t htm
    rw [← ht₀] at hes
    obtain ⟨f, hf, σ, hσ⟩ := exists_flip P hl t₀ hec hes
    rw [ht₀] at hσ hes
    rw [nhdsWithin_eq_nhds.2 (mem_of_superset (Icc_mem_nhds ht₁ ht₂) (hs.out h₁ h₂))] at hev
    have hcont : ContinuousAt m t := hm.continuousOn.continuousAt
      (mem_of_superset (Icc_mem_nhds ht₁ ht₂) (hs.out h₁ h₂))
    have hval : ∀ᶠ u in 𝓝 t, u ≠ t → m u ∉ L ∧
        f (m u) = σ * if ((τ : ℤ) : ℝ) * (u - t) < 0 then -1 else 1 := by
      filter_upwards [hev, hcont.eventually hσ, Icc_mem_nhds ht₁ ht₂] with u hu h1 hus hne
      have hno := hoff u (hs.out h₁ h₂ hus) hne
      refine ⟨hno, (h1 hno).trans (congrArg (σ * ·) (if_congr ?_ rfl rfl))⟩
      rw [hu.2, hev.self_of_nhds.2, ← sub_neg]
      simp [mul_sub]
    have hconst : ∀ z, ∀ y ∈ connectedComponentIn Lᶜ z, ∀ y' ∈ connectedComponentIn Lᶜ z,
        f y = f y' := fun z y hy y' hy' => by
      refine isPreconnected_connectedComponentIn.constant (fun w hw => ?_) hy hy'
      exact (tendsto_nhds_of_eventually_eq
        (hf w (connectedComponentIn_subset _ _ hw))).mono_left nhdsWithin_le_nhds
    obtain ⟨u, ⟨hu, hut⟩, hu'⟩ := ((hval.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi t))).and
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht₂)) |>.exists
    obtain ⟨v, ⟨hv, hvt⟩, hv'⟩ := ((hval.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio t))).and
        (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₁)) |>.exists
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have hneq : f (m u) ≠ f (m v) := by
      rw [(hu hut.ne').2, (hv hvt.ne).2]
      have hlt : v < t := hvt
      have hgt : t < u := hut
      rcases Int.units_eq_one_or τ with rfl | rfl
      · simp only [Units.val_one, Int.cast_one, one_mul]
        rw [if_neg (by linarith), if_pos (by linarith)]
        simp
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        rw [if_pos (by linarith), if_neg (by linarith)]
        simp
    exact hneq ((hconst _ _ (hup u (hs.out h₁ h₂ ⟨by linarith [show t < u from hut],
      (show u < t₂ from hu').le⟩) hut) y hy).trans
      (hconst _ _ (hdown v (hs.out h₁ h₂ ⟨(show t₁ < v from hv').le,
        by linarith [show v < t from hvt]⟩) hvt) y hy').symm)
  -- the two components and the leaf fill the surface
  have hCL : ∀ z, connectedComponentIn Lᶜ z ⊆ Lᶜ := connectedComponentIn_subset _
  have hnear : ∀ v, l v ∈ closure Cu → l v ∈ closure Cd → ∃ B, IsOpen B ∧ l v ∈ B ∧
      B \ L ⊆ Cu ∪ Cd ∧ B ∩ L ⊆ closure Cu ∩ closure Cd := fun v hvu hvd => by
    obtain ⟨B, Bu, Bl, hBo, hvB, hBu, hBl, hB, hBcl⟩ := exists_halves P hl v
    have key : ∀ z, l v ∈ closure (connectedComponentIn Lᶜ z) →
        Bu ⊆ connectedComponentIn Lᶜ z ∨ Bl ⊆ connectedComponentIn Lᶜ z := fun z hz => by
      obtain ⟨y, hyB, hy⟩ := mem_closure_iff.1 hz B hBo hvB
      rw [connectedComponentIn_eq hy]
      rcases hB.subset ⟨hyB, hCL _ hy⟩ with h | h
      · exact Or.inl (hBu.subset_connectedComponentIn h fun w hw => (hB.symm.subset (Or.inl hw)).2)
      · exact Or.inr (hBl.subset_connectedComponentIn h fun w hw => (hB.symm.subset (Or.inr hw)).2)
    -- one half cannot lie in both components
    have hne : ∀ {S : Set X}, l v ∈ closure S → S ⊆ Cu → S ⊆ Cd → False := fun hS ha hb => by
      obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨_, hS⟩
      exact Set.disjoint_left.1 hdisj (ha hy) (hb hy)
    obtain ⟨h1, h2⟩ := hBcl ⟨hvB, mem_range_self v⟩
    refine ⟨B, hBo, hvB, fun w hw => ?_, fun w hw => ?_⟩ <;>
      rcases key _ hvu with a | a <;> rcases key _ hvd with b | b <;>
      first
        | exact (hne h1 a b).elim
        | exact (hne h2 a b).elim
        | exact (hB.subset hw).imp (fun h => a h) (fun h => b h)
        | exact ((hB.subset hw).imp (fun h => b h) (fun h => a h)).symm
        | exact ⟨closure_mono a (hBcl hw).1, closure_mono b (hBcl hw).2⟩
        | exact ⟨closure_mono a (hBcl hw).2, closure_mono b (hBcl hw).1⟩
  have hQ : ∀ t, l t ∈ closure Cu ∧ l t ∈ closure Cd := by
    have hclo : IsClosed {t | l t ∈ closure Cu ∧ l t ∈ closure Cd} :=
      (isClosed_closure.preimage hl.continuous).inter (isClosed_closure.preimage hl.continuous)
    have hopen : IsOpen {t | l t ∈ closure Cu ∧ l t ∈ closure Cd} := by
      refine isOpen_iff_mem_nhds.2 fun v ⟨hvu, hvd⟩ => ?_
      obtain ⟨B, hBo, hvB, -, hB⟩ := hnear v hvu hvd
      exact mem_of_superset ((hBo.preimage hl.continuous).mem_nhds hvB) fun v' hv' =>
        hB ⟨hv', mem_range_self v'⟩
    have hmem : t₀ ∈ {t | l t ∈ closure Cu ∧ l t ∈ closure Cd} := by
      have hc := (hm.continuousOn.continuousAt
        (mem_of_superset (Icc_mem_nhds ht₁ ht₂) (hs.out h₁ h₂))).tendsto
      rw [← ht₀] at hc
      exact ⟨mem_closure_of_tendsto (b := 𝓝[>] t) (hc.mono_left nhdsWithin_le_nhds) (by
          filter_upwards [Ioc_mem_nhdsGT ht₂] with u hu
          exact hup u (hs.out h₁ h₂ ⟨by linarith [hu.1], hu.2⟩) hu.1),
        mem_closure_of_tendsto (b := 𝓝[<] t) (hc.mono_left nhdsWithin_le_nhds) (by
          filter_upwards [Ico_mem_nhdsLT ht₁] with u hu
          exact hdown u (hs.out h₁ h₂ ⟨hu.1, by linarith [hu.2]⟩) hu.2)⟩
    exact fun u => (IsClopen.eq_univ ⟨hclo, hopen⟩ ⟨t₀, hmem⟩).symm.subset (mem_univ u)
  have hall : Lᶜ ⊆ Cu ∪ Cd := by
    intro x hxL
    have hopen : IsOpen (Cu ∪ Cd ∪ L) := by
      rw [isOpen_iff_mem_nhds]
      rintro y (hy | ⟨v, rfl⟩)
      · exact mem_of_superset ((hCu.union hCd).mem_nhds hy) subset_union_left
      obtain ⟨B, hBo, hvB, hB, -⟩ := hnear v (hQ v).1 (hQ v).2
      exact mem_of_superset (hBo.mem_nhds hvB) fun w hw =>
        (em (w ∈ L)).elim Or.inr fun hwL => Or.inl (hB ⟨hw, hwL⟩)
    have hclo : IsClosed (Cu ∪ Cd ∪ L) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy
      simp only [mem_compl_iff, mem_union, not_or] at hy
      have hyc : y ∈ connectedComponentIn Lᶜ y := mem_connectedComponentIn hy.2
      refine mem_of_superset ((hclosed.isOpen_compl.connectedComponentIn).mem_nhds hyc)
        fun w hw => ?_
      rintro ((h | h) | h)
      · exact hy.1.1 (((connectedComponentIn_eq hw).trans
          (connectedComponentIn_eq h).symm).subset hyc)
      · exact hy.1.2 (((connectedComponentIn_eq hw).trans
          (connectedComponentIn_eq h).symm).subset hyc)
      · exact hCL _ hw h
    exact ((IsClopen.eq_univ ⟨hclo, hopen⟩ ⟨l t₀, Or.inr (mem_range_self _)⟩).symm.subset
      (mem_univ x)).resolve_right hxL
  exact ⟨⟨⟨_, mem_range_self t₀⟩, isPreconnected_range hl.continuous, hCu, hCd,
    isPreconnected_connectedComponentIn, isPreconnected_connectedComponentIn, hdisj,
    Subset.antisymm (union_subset (hCL _) (hCL _)) hall,
    forall_mem_range.2 fun u => (hQ u).1, forall_mem_range.2 fun u => (hQ u).2⟩, hup, hdown⟩

/-- **Nesting along a segment.** If a vertical segment crosses one leaf and later another, the
upper side of the second lies in that of the first, and the lower side of the first in that of
the second. -/
theorem up_subset_up (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hl' : D.IsHSeg l' univ)
    {m : ℝ → X} (hs : s.OrdConnected) (hm : D.IsVSeg m s) {t t' t₁ t₂ : ℝ} (h₁ : t₁ ∈ s)
    (h₂ : t₂ ∈ s) (ht₁ : t₁ < t) (htt : t < t') (ht₂ : t' < t₂) (he : m t ∈ range l)
    (he' : m t' ∈ range l') :
    connectedComponentIn (range l')ᶜ (m t₂) ∪ range l' ⊆ connectedComponentIn (range l)ᶜ (m t₂) ∧
      connectedComponentIn (range l)ᶜ (m t₁) ∪ range l ⊆
        connectedComponentIn (range l')ᶜ (m t₁) := by
  obtain ⟨h, hup, -⟩ := leaf_sides P hl hs hm h₁ h₂ ht₁ (htt.trans ht₂) he
  obtain ⟨h', -, hdown'⟩ := leaf_sides P hl' hs hm h₁ h₂ (ht₁.trans htt) ht₂ he'
  have htm : t ∈ s := hs.out h₁ h₂ ⟨ht₁.le, (htt.trans ht₂).le⟩
  have htm' : t' ∈ s := hs.out h₁ h₂ ⟨(ht₁.trans htt).le, ht₂.le⟩
  have hdisj : Disjoint (range l') (range l) := Set.disjoint_left.2 fun z hz hz' =>
    h.notMem_of_mem_left (hup t' htm' htt) (hl.range_eq hl' ⟨z, hz', hz⟩ ▸ he')
  exact (h.subset_of_subset h'.symm
    (h.subset_of_mem (isPreconnected_range hl'.continuous) hdisj he' (hup t' htm' htt))
    (h'.symm.subset_of_mem (isPreconnected_range hl.continuous) hdisj.symm he
      (hdown' t htm htt))).symm

end Surface.FlatCover
