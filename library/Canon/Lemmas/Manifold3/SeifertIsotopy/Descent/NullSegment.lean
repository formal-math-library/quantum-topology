/-
Segments of a curve of the level that come back to their own spot.
-/
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Returns

/-!
# Null segments

A segment between two crossings of the bottom circle is null when its lift comes back to the spot
at which it starts. The lift is then a Jordan curve whose lattice translates are apart, so its
cell holds each class of the plane at most once. If a spot is inside, the segments that start at
that spot run inside and end at the spot of the curve or make a smaller null segment; since the
sides alternate at each crossing, some null segment has no spot inside. Among those an innermost
one has nothing of the curve inside.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsNullSegment`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_sides_cases`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_empty_nullSegment`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The two spots at half a turn are of different classes. -/
theorem latticeClass_half_ne (p : ℂ) : latticeClass (p + (1 / 2 : ℝ)) ≠ latticeClass p := by
  intro h
  obtain ⟨m, n, h⟩ := latticeClass_eq_iff.1 h
  have hre := congrArg Complex.re h
  simp at hre
  have h1 : (2 * m + 1 : ℝ) = 0 := by linarith
  have h2 : 2 * m + 1 = 0 := by exact_mod_cast h1
  omega

/-- There are two classes of spots. -/
theorem latticeClass_spot_cases {p q : ℂ} (hp : p ∈ spots) (hq : q ∈ spots) :
    latticeClass q = latticeClass p ∨ latticeClass q = latticeClass (p + (1 / 2 : ℝ)) := by
  obtain ⟨m, n, hm, hn⟩ := hp
  obtain ⟨i, j, hi, hj⟩ := hq
  obtain ⟨l, hl | hl⟩ := Int.even_or_odd' (m - i)
  · refine Or.inl (latticeClass_eq_iff.2 ⟨l, n - j, Complex.ext ?_ ?_⟩)
    · have : (m : ℝ) = i + 2 * l := by exact_mod_cast (show m = i + 2 * l by omega)
      simp [hm, hi]
      linarith
    · simp [hn, hj]
  · refine Or.inr (latticeClass_eq_iff.2 ⟨l + 1, n - j, Complex.ext ?_ ?_⟩)
    · have : (m : ℝ) = i + 2 * l + 1 := by exact_mod_cast (show m = i + 2 * l + 1 by omega)
      simp [hm, hi]
      linarith
    · simp [hn, hj]

/-- A Jordan curve in the cell of another has its inside inside the other. -/
theorem inside_subset_of_subset_cell {J K : Set ℂ} (hJ : Jordan.IsJordanCurve J)
    (hK : Jordan.IsJordanCurve K) (h : K ⊆ Jordan.cell J) : Jordan.inside K ⊆ Jordan.inside J := by
  obtain ⟨R, hR⟩ := (hJ.isCompact.union hK.isCompact).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, ha⟩ := Jordan.nonempty_compl_closedBall (0 : ℂ) R
  have haJ := Jordan.compl_closedBall_subset_outside (subset_union_left.trans hR) ha
  have haK := Jordan.compl_closedBall_subset_outside (subset_union_right.trans hR) ha
  have hout : Jordan.outside J ⊆ Jordan.outside K :=
    Jordan.subset_outside_of_isPreconnected (Jordan.isPreconnected_outside hJ.isCompact)
      ((Jordan.disjoint_cell_outside J).symm.mono_right h) haJ haK
  refine hJ.subset_inside_of_isOpen hK.isOpen_inside fun x hx => ?_
  by_contra hxc
  rcases Jordan.mem_inside_or_mem_outside (fun h' : x ∈ J => hxc (Or.inr h')) with h' | h'
  · exact hxc (Or.inl h')
  · exact (Jordan.disjoint_inside_outside K).le_bot ⟨hx, hout h'⟩

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- A segment between two points of the bottom circle whose lift comes back to its spot. -/
structure IsNullSegment (γ : ℝ → M) (a b : ℝ) (c : ℝ → ℂ) : Prop
    extends F.IsReturn γ a b c where
  mem_left : γ a ∈ D
  mem_right : γ b ∈ D
  off : ∀ t ∈ Ioo a b, γ t ∉ D
  eq_end : c a = c b

/-- Chart points of one class have one image. -/
theorem chart_eq_of_class {z w : ℂ} (hz : z ∉ spots) (hw : w ∉ spots)
    (h : latticeClass z = latticeClass w) : F.chart z = F.chart w :=
  (F.chart_eq_iff z hz w hw).2 (latticeClass_eq_iff.1 h)

/-- Chart points with one image have one class. -/
theorem class_eq_of_chart {z w : ℂ} (hz : z ∉ spots) (hw : w ∉ spots)
    (h : F.chart z = F.chart w) : latticeClass z = latticeClass w :=
  latticeClass_eq_iff.2 ((F.chart_eq_iff z hz w hw).1 h)

/-- The coordinates of a lifted curve tend to the class of the limit of the lift. -/
theorem tendsto_torusPoint_of_lift {γ : ℝ → M} {c : ℝ → ℂ} {l : Filter ℝ} {z : ℂ}
    (h : Tendsto c l (𝓝 z)) (hl : ∀ᶠ t in l, c t ∉ spots ∧ F.chart (c t) = γ t) :
    Tendsto (fun t => F.torusPoint (γ t)) l (𝓝 (latticeClass z)) := by
  refine ((continuous_latticeClass.tendsto z).comp h).congr' ?_
  filter_upwards [hl] with t ht
  rw [comp_apply, ← ht.2, F.torusPoint_chart ht.1]

variable {γ : C(ℝ, L)}

/-- The hypotheses on a circle of the level that crosses the bottom circle transversally. -/
structure IsCrossingCircle (γ : C(ℝ, L)) : Prop where
  planeCharts : Port.HasPlaneCharts L
  isClosed_disc : IsClosed D
  periodic : Periodic γ 1
  injOn : InjOn γ (Ico 0 1)
  finite : (range γ ∩ Subtype.val ⁻¹' D).Finite
  cross : ∀ t, (γ t : M) ∈ D → ∃ c : OpenPartialHomeomorph L ℂ, γ t ∈ c.source ∧ c (γ t) = 0 ∧
    c '' (range γ ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
    c '' ((Subtype.val ⁻¹' D) ∩ c.source) = {z | z.re = 0} ∩ c.target

namespace IsCrossingCircle

variable {F} (hγ : IsCrossingCircle (D := D) γ)

include hγ

theorem apply_add_int (t : ℝ) (k : ℤ) : γ (t + k) = γ t := by
  have := hγ.periodic.int_mul k t
  rwa [mul_one] at this

theorem exists_int_of_eq {s t : ℝ} (h : γ s = γ t) : ∃ k : ℤ, t = s + k := by
  have h' : γ (Int.fract s) = γ (Int.fract t) := by
    rw [← hγ.apply_add_int (Int.fract s) ⌊s⌋, ← hγ.apply_add_int (Int.fract t) ⌊t⌋,
      Int.fract_add_floor, Int.fract_add_floor, h]
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hγ.injOn ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ h'.symm)
  exact ⟨z, by linarith⟩

theorem eq_of_abs_lt {s t : ℝ} (h : γ s = γ t) (hst : |t - s| < 1) : s = t := by
  obtain ⟨k, rfl⟩ := hγ.exists_int_of_eq h
  rw [add_sub_cancel_left] at hst
  have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hst)
  simp [this]

/-- The curve off the bottom circle between two crossings around a point. -/
theorem exists_gap {a s : ℝ} (ha : (γ a : M) ∈ D) (hs : (γ s : M) ∉ D) :
    ∃ t₀ t₁ : ℝ, t₀ < s ∧ s < t₁ ∧ (γ t₀ : M) ∈ D ∧ (γ t₁ : M) ∈ D ∧
      ∀ t ∈ Ioo t₀ t₁, (γ t : M) ∉ D := by
  set T : Set ℝ := {t | (γ t : M) ∈ D}
  have hT : IsClosed T :=
    hγ.isClosed_disc.preimage (continuous_subtype_val.comp γ.continuous)
  set k := ⌊s - a⌋
  have hk1 : (k : ℝ) ≤ s - a := Int.floor_le _
  have hk2 : s - a < k + 1 := Int.lt_floor_add_one _
  have hak : ∀ j : ℤ, a + j ∈ T := fun j => by
    show (γ _ : M) ∈ D
    rwa [hγ.apply_add_int]
  obtain ⟨t₀, ht₀, hmax⟩ := ((isCompact_Icc (a := s - 1) (b := s)).inter_right hT).exists_isGreatest
    ⟨a + k, ⟨by linarith, by linarith⟩, hak k⟩
  obtain ⟨t₁, ht₁, hmin⟩ := ((isCompact_Icc (a := s) (b := s + 1)).inter_right hT).exists_isLeast
    ⟨a + (k + 1 : ℤ), ⟨by push_cast; linarith, by push_cast; linarith⟩, hak _⟩
  refine ⟨t₀, t₁, lt_of_le_of_ne ht₀.1.2 fun e => hs (e ▸ ht₀.2),
    lt_of_le_of_ne ht₁.1.1 fun e => hs (e.symm ▸ ht₁.2), ht₀.2, ht₁.2, fun t ht htD => ?_⟩
  rcases le_total t s with h | h
  · exact ht.1.not_ge (hmax ⟨⟨by linarith [ht.1, ht₀.1.1], h⟩, htD⟩)
  · exact ht.2.not_ge (hmin ⟨⟨h, by linarith [ht.2, ht₁.1.2]⟩, htD⟩)

variable (F) in
/-- **The sides at a crossing**: one side runs to the spot `p`, inside the circle of its bank,
the other to the spot half a turn away. -/
theorem exists_sides_cases {p : ℂ} (hp : p ∈ spots) {t : ℝ} (ht : (γ t : M) ∈ D) :
    ∃ w : ℝ → ℂ, ContinuousAt w t ∧ ‖w t‖ = 1 ∧
      (∀ᶠ s in 𝓝 t, w s ∈ bankBand ∧ F.bankMap p (w s) = γ s) ∧
      (((∀ᶠ s in 𝓝[>] t, ‖w s‖ < 1) ∧
          Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] t) (𝓝 (latticeClass p)) ∧
          Tendsto (fun s => F.torusPoint (γ s)) (𝓝[<] t) (𝓝 (latticeClass (p + (1 / 2 : ℝ))))) ∨
       ((∀ᶠ s in 𝓝[<] t, ‖w s‖ < 1) ∧
          Tendsto (fun s => F.torusPoint (γ s)) (𝓝[<] t) (𝓝 (latticeClass p)) ∧
          Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] t)
            (𝓝 (latticeClass (p + (1 / 2 : ℝ)))))) := by
  have hinj : InjOn γ (Icc (t - 1 / 4) (t + 1 / 4)) := fun x hx y hy h =>
    hγ.eq_of_abs_lt h (abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)
  have hE : (Subtype.val ⁻¹' (Subtype.val '' range γ) : Set L) = range γ :=
    preimage_image_eq _ Subtype.val_injective
  obtain ⟨δ, w, σ, hδ, -, hσ, hwc, hwt, hside⟩ := F.exists_sides hγ.planeCharts hp γ.continuous
    (by norm_num : (0 : ℝ) < 1 / 4) hinj (E := Subtype.val '' range γ)
    (fun s => mem_image_of_mem _ (mem_range_self s)) ht (by rw [hE]; exact hγ.cross t ht)
  have hI : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hwA : ContinuousAt w t := hwc.continuousAt hI
  have hmem : ∀ᶠ s in 𝓝 t, w s ∈ bankBand ∧ F.bankMap p (w s) = γ s :=
    eventually_of_mem hI fun s hs => ⟨(hside s hs).1, (hside s hs).2.1⟩
  have hR := F.tendsto_torusPoint_of_sides hp (l := 𝓝[>] t) (γ := fun s => (γ s : M))
    (hwA.tendsto.mono_left nhdsWithin_le_nhds) hwt (hmem.filter_mono nhdsWithin_le_nhds)
  have hL := F.tendsto_torusPoint_of_sides hp (l := 𝓝[<] t) (γ := fun s => (γ s : M))
    (hwA.tendsto.mono_left nhdsWithin_le_nhds) hwt (hmem.filter_mono nhdsWithin_le_nhds)
  have hIr : ∀ᶠ s in 𝓝[>] t, 0 < σ * (1 - ‖w s‖) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : t < t + δ)] with s hs
    have := (hside s ⟨by linarith [hs.1], hs.2.le⟩).2.2 hs.1.ne'
    nlinarith [hs.1]
  have hIl : ∀ᶠ s in 𝓝[<] t, σ * (1 - ‖w s‖) < 0 := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : t - δ < t)] with s hs
    have := (hside s ⟨hs.1.le, by linarith [hs.2]⟩).2.2 hs.2.ne
    nlinarith [hs.2]
  refine ⟨w, hwA, hwt, hmem, ?_⟩
  rcases hσ with rfl | rfl
  · exact Or.inl ⟨hIr.mono fun s hs => by linarith, hR.1 (hIr.mono fun s hs => by linarith),
      hL.2 (hIl.mono fun s hs => by linarith)⟩
  · exact Or.inr ⟨hIl.mono fun s hs => by linarith, hL.1 (hIl.mono fun s hs => by linarith),
      hR.2 (hIr.mono fun s hs => by linarith)⟩

variable (F) in
/-- The lift of a stretch of the curve between two crossings. -/
theorem exists_lift {t₀ t₁ : ℝ} (h : t₀ < t₁) (h1 : (γ t₁ : M) ∈ D)
    (hoff : ∀ t ∈ Ioo t₀ t₁, (γ t : M) ∉ D) {P : ℂ}
    (hP : Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] t₀) (𝓝 (latticeClass P))) :
    ∃ c : ℝ → ℂ, ContinuousOn c (Icc t₀ t₁) ∧ c t₀ = P ∧ c t₁ ∈ spots ∧
      ∀ t ∈ Ioo t₀ t₁, c t ∉ spots ∧ F.chart (c t) = γ t := by
  obtain ⟨Q, hQ, hQt⟩ : ∃ Q ∈ spots,
      Tendsto (fun s => F.torusPoint (γ s)) (𝓝[<] t₁) (𝓝 (latticeClass Q)) := by
    obtain ⟨w, -, -, -, ⟨-, -, h'⟩ | ⟨-, h', -⟩⟩ := hγ.exists_sides_cases F zero_mem_spots h1
    exacts [⟨_, add_half_mem_spots zero_mem_spots, h'⟩, ⟨_, zero_mem_spots, h'⟩]
  obtain ⟨c, hc, hc0, hc1, -, hlift⟩ := F.exists_segment_lift (γ := fun s => (γ s : M))
    (continuous_subtype_val.comp γ.continuous) h (fun t ht => ⟨(γ t).2, hoff t ht⟩) hQ hP hQt
  exact ⟨c, hc, hc0, hc1, hlift⟩

end IsCrossingCircle

namespace IsNullSegment

variable {F} {a b : ℝ} {c : ℝ → ℂ} (hγ : IsCrossingCircle (D := D) γ)
  (h : F.IsNullSegment (fun t => (γ t : M)) a b c)

include h in
theorem tendsto_right :
    Tendsto (fun t => F.torusPoint (γ t)) (𝓝[>] a) (𝓝 (latticeClass (c a))) :=
  F.tendsto_torusPoint_of_lift ((h.continuousOn a (left_mem_Icc.2 h.lt.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT h.lt))) (eventually_of_mem (Ioo_mem_nhdsGT h.lt) h.lift)

include h in
theorem tendsto_left :
    Tendsto (fun t => F.torusPoint (γ t)) (𝓝[<] b) (𝓝 (latticeClass (c a))) := by
  rw [h.eq_end]
  exact F.tendsto_torusPoint_of_lift
    ((h.continuousOn b (right_mem_Icc.2 h.lt.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT h.lt))) (eventually_of_mem (Ioo_mem_nhdsLT h.lt) h.lift)

include hγ h

/-- A null segment is shorter than a period. -/
theorem sub_lt_one : b - a < 1 := by
  by_contra hcon
  have hle : b ≤ a + 1 := le_of_not_gt fun hlt =>
    h.off (a + (1 : ℤ)) ⟨by push_cast; linarith, by push_cast; linarith⟩
      (by rw [hγ.apply_add_int]; exact h.mem_left)
  obtain rfl : b = a + 1 := by linarith [not_lt.1 hcon]
  have hl : Tendsto (fun t => F.torusPoint (γ t)) (𝓝[<] a) (𝓝 (latticeClass (c a))) := by
    have hs : Tendsto (fun t : ℝ => t + 1) (𝓝[<] a) (𝓝[<] (a + 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const _).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
    refine (h.tendsto_left.comp hs).congr fun t => ?_
    simp [hγ.periodic t]
  obtain ⟨w, -, -, -, ⟨-, -, hh⟩ | ⟨-, -, hh⟩⟩ := hγ.exists_sides_cases F h.mem_start h.mem_left
  · exact latticeClass_half_ne _ (tendsto_nhds_unique hh hl)
  · exact latticeClass_half_ne _ (tendsto_nhds_unique hh h.tendsto_right)

/-- The ends are different points. -/
theorem ne_ends : γ a ≠ γ b := fun e => h.lt.ne
  (hγ.eq_of_abs_lt e (by rw [abs_of_pos (sub_pos.2 h.lt)]; exact h.sub_lt_one hγ))

theorem injOn : InjOn c (Ico a b) := by
  intro t ht u hu e
  rcases ht.1.eq_or_lt with rfl | ht' <;> rcases hu.1.eq_or_lt with rfl | hu'
  · rfl
  · exact absurd (e ▸ h.mem_start) (h.lift u ⟨hu', hu.2⟩).1
  · exact absurd (e.symm ▸ h.mem_start) (h.lift t ⟨ht', ht.2⟩).1
  · have : γ t = γ u := Subtype.ext
      ((h.lift t ⟨ht', ht.2⟩).2.symm.trans ((congrArg F.chart e).trans (h.lift u ⟨hu', hu.2⟩).2))
    have := h.sub_lt_one hγ
    exact hγ.eq_of_abs_lt ‹γ t = γ u› (abs_lt.2 ⟨by linarith [ht.2, hu.1], by linarith [ht.1, hu.2]⟩)

/-- The lift is a Jordan curve. -/
theorem isJordanCurve : Jordan.IsJordanCurve (c '' Icc a b) := by
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith [h.lt]
  have hmb : m < b := by simp only [m]; linarith [h.lt]
  have hinj := h.injOn hγ
  have hi2 : InjOn c (Icc m b) := by
    have key : ∀ t ∈ Icc m b, t ≠ b → c t ≠ c b := fun t ht htb e => (lt_of_lt_of_le ham ht.1).ne'
      (hinj ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 htb⟩ ⟨le_rfl, h.lt⟩ (e.trans h.eq_end.symm))
    intro t ht u hu e
    by_cases htb : t = b <;> by_cases hub : u = b
    · rw [htb, hub]
    · exact absurd (htb ▸ e).symm (key u hu hub)
    · exact absurd (hub ▸ e) (key t ht htb)
    · exact hinj ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 htb⟩
        ⟨by linarith [hu.1], lt_of_le_of_ne hu.2 hub⟩ e
  have A₁ := Jordan.IsArc.of_Icc ham (h.continuousOn.mono (Icc_subset_Icc le_rfl hmb.le))
    (hinj.mono (show Icc a m ⊆ Ico a b from fun t ht => ⟨ht.1, ht.2.trans_lt hmb⟩))
  have A₂ := Jordan.IsArc.of_Icc hmb (h.continuousOn.mono (Icc_subset_Icc ham.le le_rfl)) hi2
  rw [← h.eq_end] at A₂
  have hJ := A₁.isJordanCurve_union A₂ (Subset.antisymm ?_ ?_)
  · rwa [← image_union, Icc_union_Icc_eq_Icc ham.le hmb.le] at hJ
  · rintro z ⟨⟨t, ht, rfl⟩, u, hu, e⟩
    rcases hu.2.eq_or_lt with rfl | hub
    · exact Or.inl (show c t ∈ ({c a} : Set ℂ) from e.symm.trans h.eq_end.symm)
    · have := hinj ⟨ht.1, ht.2.trans_lt hmb⟩ ⟨ham.le.trans hu.1, hub⟩ e.symm
      exact Or.inr (congrArg c (show t = m by linarith [ht.2, hu.1]))
  · rintro z (rfl | rfl)
    · exact ⟨mem_image_of_mem c ⟨le_rfl, ham.le⟩, ⟨b, ⟨hmb.le, le_rfl⟩, h.eq_end.symm⟩⟩
    · exact ⟨mem_image_of_mem c ⟨ham.le, le_rfl⟩, mem_image_of_mem c ⟨le_rfl, hmb.le⟩⟩

omit hγ in
theorem mem_curve_cases {z : ℂ} (hz : z ∈ c '' Icc a b) :
    z = c a ∨ ∃ t ∈ Ioo a b, c t = z := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.eq_or_lt with rfl | hat
  · exact Or.inl rfl
  rcases ht.2.eq_or_lt with rfl | htb
  · exact Or.inl h.eq_end.symm
  · exact Or.inr ⟨t, ⟨hat, htb⟩, rfl⟩

/-- The cell holds each class once. -/
theorem eq_of_class {z w : ℂ} (hz : z ∈ Jordan.cell (c '' Icc a b))
    (hw : w ∈ Jordan.cell (c '' Icc a b)) (he : latticeClass z = latticeClass w) : z = w := by
  obtain ⟨m, n, rfl⟩ := latticeClass_eq_iff.1 he
  by_contra hne
  set v : ℂ := m + n * Complex.I
  have hv : v ≠ 0 := fun e => hne (by rw [e, add_zero])
  refine ((h.isJordanCurve hγ).disjoint_cell_translate hv ?_).le_bot ⟨hw, z, hz, rfl⟩
  rw [disjoint_left]
  rintro x hx ⟨y, hy, rfl⟩
  have hcl : latticeClass y = latticeClass (y + v) := latticeClass_eq_iff.2 ⟨m, n, rfl⟩
  rcases h.mem_curve_cases hy with rfl | ⟨u, hu, rfl⟩ <;>
    rcases h.mem_curve_cases hx with e | ⟨t, ht, e⟩
  · exact hv (add_eq_left.1 e)
  · exact (h.lift t ht).1 (e ▸ mem_spots_of_class h.mem_start hcl)
  · exact (h.lift u hu).1 (mem_spots_of_class h.mem_start (e ▸ hcl.symm))
  · beta_reduce at e
    rw [← e] at hcl
    have heq : γ u = γ t := Subtype.ext ((h.lift u hu).2.symm.trans
      ((F.chart_eq_of_class (h.lift u hu).1 (h.lift t ht).1 hcl).trans (h.lift t ht).2))
    have := h.sub_lt_one hγ
    obtain rfl := hγ.eq_of_abs_lt heq
      (abs_lt.2 ⟨by linarith [ht.1, hu.2], by linarith [ht.2, hu.1]⟩)
    exact hv (add_eq_left.1 e.symm)

/-- A lift of another stretch that meets the inside stays inside. -/
theorem lift_inside {t₀ t₁ : ℝ} {c' : ℝ → ℂ} (ht : t₀ < t₁)
    (hoff : ∀ t ∈ Ioo t₀ t₁, (γ t : M) ∉ D) (hc : ContinuousOn c' (Icc t₀ t₁))
    (hlift : ∀ t ∈ Ioo t₀ t₁, c' t ∉ spots ∧ F.chart (c' t) = γ t) {r : ℝ} (hr : r ∈ Ioo t₀ t₁)
    (hin : c' r ∈ Jordan.inside (c '' Icc a b)) :
    c' '' Ioo t₀ t₁ ⊆ Jordan.inside (c '' Icc a b) ∧
      c' '' Icc t₀ t₁ ⊆ Jordan.cell (c '' Icc a b) := by
  have hdisj : Disjoint (c' '' Ioo t₀ t₁) (c '' Icc a b) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsJ
    rcases h.mem_curve_cases hsJ with e | ⟨u, hu, e⟩
    · exact (hlift s hs).1 (e ▸ h.mem_start)
    have heq : γ u = γ s := Subtype.ext
      ((h.lift u hu).2.symm.trans ((congrArg F.chart e).trans (hlift s hs).2))
    obtain ⟨k, rfl⟩ := hγ.exists_int_of_eq heq
    -- then the whole stretch is a translate of the segment
    have hru : r - k ∈ Ioo a b := by
      constructor
      · by_contra hcon
        exact hoff (a + k) ⟨by linarith [hr.1, not_lt.1 hcon], by linarith [hs.2, hu.1]⟩
          (by rw [hγ.apply_add_int]; exact h.mem_left)
      · by_contra hcon
        exact hoff (b + k) ⟨by linarith [hs.1, hu.2], by linarith [hr.2, not_lt.1 hcon]⟩
          (by rw [hγ.apply_add_int]; exact h.mem_right)
    have hcl : latticeClass (c (r - k)) = latticeClass (c' r) := by
      refine F.class_eq_of_chart (h.lift _ hru).1 (hlift r hr).1 ?_
      rw [(h.lift _ hru).2, (hlift r hr).2]
      exact congrArg Subtype.val (by rw [← hγ.apply_add_int (r - k) k, sub_add_cancel])
    refine (Jordan.disjoint_inside _).le_bot ⟨hin, ?_⟩
    rw [← h.eq_of_class hγ (Or.inr (mem_image_of_mem c (Ioo_subset_Icc_self hru))) (Or.inl hin) hcl]
    exact mem_image_of_mem c (Ioo_subset_Icc_self hru)
  have hsub := Jordan.subset_inside_of_isPreconnected
    (isPreconnected_Ioo.image _ (hc.mono Ioo_subset_Icc_self)) hdisj (mem_image_of_mem c' hr) hin
  refine ⟨hsub, ?_⟩
  rw [(h.isJordanCurve hγ).cell_eq_closure]
  refine Subset.trans ?_ (closure_mono hsub)
  rw [← closure_Ioo ht.ne]
  exact (hc.mono (by rw [closure_Ioo ht.ne])).image_closure

/-- A stretch of the curve through a point inside lifts through it. -/
theorem exists_lift_through {x : ℂ} (hxs : x ∉ spots) {s : ℝ} (hx : F.chart x = γ s) :
    ∃ t₀ t₁ : ℝ, ∃ c' : ℝ → ℂ, t₀ < s ∧ s < t₁ ∧ (γ t₀ : M) ∈ D ∧ (γ t₁ : M) ∈ D ∧
      (∀ t ∈ Ioo t₀ t₁, (γ t : M) ∉ D) ∧ ContinuousOn c' (Icc t₀ t₁) ∧ c' t₀ ∈ spots ∧
      c' t₁ ∈ spots ∧ c' s = x ∧ ∀ t ∈ Ioo t₀ t₁, c' t ∉ spots ∧ F.chart (c' t) = γ t := by
  obtain ⟨t₀, t₁, h0, h1, hD0, hD1, hoff⟩ :=
    hγ.exists_gap (a := a) h.mem_left (hx ▸ (F.chart_mem hxs).2)
  obtain ⟨P, hP, hPt⟩ : ∃ P ∈ spots,
      Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] t₀) (𝓝 (latticeClass P)) := by
    obtain ⟨w, -, -, -, ⟨-, h', -⟩ | ⟨-, -, h'⟩⟩ := hγ.exists_sides_cases F zero_mem_spots hD0
    exacts [⟨_, zero_mem_spots, h'⟩, ⟨_, add_half_mem_spots zero_mem_spots, h'⟩]
  obtain ⟨c', hc, hc0, hc1, hlift⟩ := hγ.exists_lift F (h0.trans h1) hD1 hoff hPt
  obtain ⟨m, n, hmn⟩ := latticeClass_eq_iff.1
    (F.class_eq_of_chart (hlift s ⟨h0, h1⟩).1 hxs ((hlift s ⟨h0, h1⟩).2.trans hx.symm))
  have hcl : ∀ t, latticeClass (c' t) = latticeClass (c' t + (m + n * Complex.I)) :=
    fun t => latticeClass_eq_iff.2 ⟨m, n, rfl⟩
  refine ⟨t₀, t₁, fun t => c' t + (m + n * Complex.I), h0, h1, hD0, hD1, hoff,
    hc.add continuousOn_const, mem_spots_of_class (hc0 ▸ hP) (hcl t₀),
    mem_spots_of_class hc1 (hcl t₁), hmn.symm, fun t ht => ?_⟩
  have hns : c' t + (m + n * Complex.I) ∉ spots := fun e =>
    (hlift t ht).1 (mem_spots_of_class e (hcl t).symm)
  exact ⟨hns, (F.chart_eq_of_class hns (hlift t ht).1 (hcl t).symm).trans (hlift t ht).2⟩

end IsNullSegment

variable {F} (hγ : IsCrossingCircle (D := D) γ)

include hγ

/-- **A null segment with no spot inside exists if any null segment does.** -/
theorem exists_spotFree_nullSegment {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsNullSegment (fun t => (γ t : M)) a b c) :
    ∃ (a' b' : ℝ) (c' : ℝ → ℂ), F.IsNullSegment (fun t => (γ t : M)) a' b' c' ∧
      Disjoint (Jordan.inside (c' '' Icc a' b')) spots := by
  by_contra! hall
  obtain ⟨q, hq, hqs⟩ := not_disjoint_iff.1 (hall a b c h)
  set p := c a
  set J := c '' Icc a b
  have hJ := h.isJordanCurve hγ
  have hpJ' : p ∈ J := mem_image_of_mem c (left_mem_Icc.2 h.lt.le)
  have hpJ : p ∈ Jordan.cell J := Or.inr hpJ'
  have hqp : latticeClass q = latticeClass (p + (1 / 2 : ℝ)) :=
    (latticeClass_spot_cases h.mem_start hqs).resolve_left fun e =>
      (Jordan.disjoint_inside J).le_bot
        ⟨hq, by rw [h.eq_of_class hγ (Or.inl hq) hpJ e]; exact hpJ'⟩
  -- the crossings of the other stretch after which the curve starts at the class of `q`
  set S : Set ℝ := {t | t ∈ Icc b (a + 1) ∧ (γ t : M) ∈ D ∧
    Tendsto (fun s => F.torusPoint (γ s)) (𝓝[>] t) (𝓝 (latticeClass q))}
  have hba := h.sub_lt_one hγ
  have hfinT : {t | t ∈ Icc b (a + 1) ∧ (γ t : M) ∈ D}.Finite := by
    refine Set.Finite.of_finite_image (hγ.finite.subset
      (image_subset_iff.2 fun t ht => ⟨mem_range_self t, ht.2⟩)) fun t ht u hu e => ?_
    exact hγ.eq_of_abs_lt e (abs_lt.2
      ⟨by linarith [ht.1.2, hu.1.1, h.lt], by linarith [ht.1.1, hu.1.2, h.lt]⟩)
  have hSb : b ∈ S := by
    refine ⟨⟨le_rfl, by linarith⟩, h.mem_right, ?_⟩
    obtain ⟨w, -, -, -, ⟨-, -, hh⟩ | ⟨-, -, hh⟩⟩ := hγ.exists_sides_cases F h.mem_start h.mem_right
    · exact absurd (tendsto_nhds_unique hh h.tendsto_left) (latticeClass_half_ne _)
    · exact hqp ▸ hh
  obtain ⟨t₀, ⟨ht₀, ht₀D, ht₀q⟩, hmax⟩ :=
    Set.exists_max_image S id (hfinT.subset fun t ht => ⟨ht.1, ht.2.1⟩) ⟨b, hSb⟩
  have ht₀lt : t₀ < a + 1 := by
    refine lt_of_le_of_ne ht₀.2 ?_
    rintro rfl
    have hs : Tendsto (fun t : ℝ => t + 1) (𝓝[>] a) (𝓝[>] (a + 1)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const _).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => by simpa using ht⟩
    refine latticeClass_half_ne p (hqp.symm.trans
      (tendsto_nhds_unique ((ht₀q.comp hs).congr fun t => ?_) h.tendsto_right))
    simp [hγ.periodic t]
  obtain ⟨t₁, ⟨ht₁, ht₁D⟩, hmin⟩ := Set.exists_min_image
    {t | t ∈ Ioc t₀ (a + 1) ∧ (γ t : M) ∈ D} id
    (hfinT.subset fun t ht => ⟨⟨ht₀.1.trans ht.1.1.le, ht.1.2⟩, ht.2⟩)
    ⟨a + 1, ⟨ht₀lt, le_rfl⟩, by simpa [hγ.periodic a] using h.mem_left⟩
  have hoff : ∀ t ∈ Ioo t₀ t₁, (γ t : M) ∉ D := fun t ht htD =>
    ht.2.not_ge (hmin t ⟨⟨ht.1, ht.2.le.trans ht₁.2⟩, htD⟩)
  obtain ⟨c', hc, hc0, hc1, hlift⟩ := hγ.exists_lift F ht₁.1 ht₁D hoff ht₀q
  obtain ⟨r, hr, hrt⟩ : ∃ r, c' r ∈ Jordan.inside J ∧ r ∈ Ioo t₀ t₁ :=
    (((hc t₀ (left_mem_Icc.2 ht₁.1.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT ht₁.1))).eventually
        (hJ.isOpen_inside.mem_nhds (hc0.symm ▸ hq))).and
      (Ioo_mem_nhdsGT ht₁.1) |>.exists
  obtain ⟨hIoo, hIcc⟩ := h.lift_inside hγ ht₁.1 hoff hc hlift hrt hr
  have hc1J := hIcc (mem_image_of_mem c' (right_mem_Icc.2 ht₁.1.le))
  rcases latticeClass_spot_cases h.mem_start hc1 with e | e
  · -- the stretch ends at the spot of the segment
    have hl : Tendsto (fun s => F.torusPoint (γ s)) (𝓝[<] t₁) (𝓝 (latticeClass p)) := by
      have := F.tendsto_torusPoint_of_lift (γ := fun s => (γ s : M))
        ((hc t₁ (right_mem_Icc.2 ht₁.1.le)).tendsto.mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ht₁.1)))
        (eventually_of_mem (Ioo_mem_nhdsLT ht₁.1) hlift)
      rwa [e] at this
    obtain ⟨w, -, -, -, ⟨-, -, hh⟩ | ⟨-, -, hh⟩⟩ :=
      hγ.exists_sides_cases F h.mem_start ht₁D
    · exact latticeClass_half_ne _ (tendsto_nhds_unique hh hl)
    · exact ht₁.1.not_ge (hmax t₁ ⟨⟨ht₀.1.trans ht₁.1.le, ht₁.2⟩, ht₁D, hqp ▸ hh⟩)
  · -- a smaller null segment at the spot inside
    have hend : c' t₁ = q := h.eq_of_class hγ hc1J (Or.inl hq) (e.trans hqp.symm)
    have h' : F.IsNullSegment (fun t => (γ t : M)) t₀ t₁ c' :=
      ⟨⟨ht₁.1, hc, hc0 ▸ hqs, by rw [hc0, hend], hlift⟩, ht₀D, ht₁D, hoff, by rw [hc0, hend]⟩
    obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.1 (hall _ _ _ h')
    have hxJ := inside_subset_of_subset_cell hJ (h'.isJordanCurve hγ) hIcc hx
    have hxq : x = q := by
      refine h.eq_of_class hγ (Or.inl hxJ) (Or.inl hq) (Eq.trans ?_ hqp.symm)
      exact (latticeClass_spot_cases h.mem_start hxs).resolve_left fun e' =>
        (Jordan.disjoint_inside J).le_bot
          ⟨hxJ, by rw [h.eq_of_class hγ (Or.inl hxJ) hpJ e']; exact hpJ'⟩
    exact (Jordan.disjoint_inside _).le_bot
      ⟨hx, by rw [hxq, ← hc0]; exact mem_image_of_mem c' (left_mem_Icc.2 ht₁.1.le)⟩

/-- **An innermost null segment.** Some null segment has neither a spot nor a point of the curve
inside, if any null segment exists. -/
theorem exists_empty_nullSegment {a b : ℝ} {c : ℝ → ℂ}
    (h : F.IsNullSegment (fun t => (γ t : M)) a b c) :
    ∃ (a' b' : ℝ) (c' : ℝ → ℂ), F.IsNullSegment (fun t => (γ t : M)) a' b' c' ∧
      ∀ x ∈ Jordan.inside (c' '' Icc a' b'), x ∉ spots ∧ ∀ s, F.chart x ≠ γ s := by
  let K : Set ℂ → Set L := fun J => {y | y ∈ range γ ∩ Subtype.val ⁻¹' D ∧
    ∃ t, γ t = y ∧ ∀ᶠ s in 𝓝[>] t, ∃ x ∈ Jordan.inside J, F.chart x = γ s}
  suffices key : ∀ n : ℕ, ∀ (a b : ℝ) (c : ℝ → ℂ), F.IsNullSegment (fun t => (γ t : M)) a b c →
      Disjoint (Jordan.inside (c '' Icc a b)) spots → (K (c '' Icc a b)).ncard ≤ n →
      ∃ (a' b' : ℝ) (c' : ℝ → ℂ), F.IsNullSegment (fun t => (γ t : M)) a' b' c' ∧
        ∀ x ∈ Jordan.inside (c' '' Icc a' b'), x ∉ spots ∧ ∀ s, F.chart x ≠ γ s by
    obtain ⟨a', b', c', h', hfree⟩ := exists_spotFree_nullSegment hγ h
    exact key _ a' b' c' h' hfree le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c h hfree hn
    by_cases hemp : ∀ x ∈ Jordan.inside (c '' Icc a b), ∀ s, F.chart x ≠ γ s
    · exact ⟨a, b, c, h, fun x hx => ⟨disjoint_left.1 hfree hx, hemp x hx⟩⟩
    push Not at hemp
    obtain ⟨x, hx, s, hs⟩ := hemp
    obtain ⟨t₀, t₁, c', h0, h1, hD0, hD1, hoff, hc, hc0, hc1, rfl, hlift⟩ :=
      h.exists_lift_through hγ (disjoint_left.1 hfree hx) hs
    obtain ⟨hIoo, hIcc⟩ := h.lift_inside hγ (h0.trans h1) hoff hc hlift ⟨h0, h1⟩ hx
    -- both ends are the spot of the segment
    have hend : ∀ t ∈ Icc t₀ t₁, c' t ∈ spots → c' t = c a := by
      intro t ht hts
      rcases hIcc (mem_image_of_mem c' ht) with hh | hh
      · exact absurd hts (disjoint_left.1 hfree hh)
      · rcases h.mem_curve_cases hh with e | ⟨u, hu, e⟩
        · exact e
        · exact absurd (e ▸ hts) (h.lift u hu).1
    have he : c' t₀ = c' t₁ := (hend t₀ (left_mem_Icc.2 (h0.trans h1).le) hc0).trans
      (hend t₁ (right_mem_Icc.2 (h0.trans h1).le) hc1).symm
    have h' : F.IsNullSegment (fun t => (γ t : M)) t₀ t₁ c' :=
      ⟨⟨h0.trans h1, hc, hc0, by rw [he], hlift⟩, hD0, hD1, hoff, he⟩
    have hsub := inside_subset_of_subset_cell (h.isJordanCurve hγ) (h'.isJordanCurve hγ) hIcc
    have hlt : (K (c' '' Icc t₀ t₁)).ncard < (K (c '' Icc a b)).ncard := by
      refine Set.ncard_lt_ncard ⟨fun y ⟨hy, t, hty, hev⟩ =>
        ⟨hy, t, hty, hev.mono fun _ ⟨x, hx, he⟩ => ⟨x, hsub hx, he⟩⟩, fun hsup => ?_⟩
        (hγ.finite.subset fun y hy => hy.1)
      obtain ⟨-, t, htt, hev⟩ := hsup (show γ t₀ ∈ K (c '' Icc a b) from
        ⟨⟨mem_range_self t₀, hD0⟩, t₀, rfl, eventually_of_mem (Ioo_mem_nhdsGT (h0.trans h1))
          fun u hu => ⟨c' u, hIoo (mem_image_of_mem c' hu), (hlift u hu).2⟩⟩)
      obtain ⟨k, rfl⟩ := hγ.exists_int_of_eq htt.symm
      obtain ⟨u, ⟨y, hy, hyu⟩, hu⟩ :=
        (hev.and (Ioo_mem_nhdsGT (show t₀ + k < t₁ + k by linarith [h0.trans h1]))).exists
      have hu' : u - k ∈ Ioo t₀ t₁ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hyc : latticeClass y = latticeClass (c' (u - k)) := by
        refine F.class_eq_of_chart (disjoint_left.1 hfree (hsub hy)) (hlift _ hu').1 ?_
        rw [hyu, (hlift _ hu').2]
        exact congrArg Subtype.val (by rw [← hγ.apply_add_int (u - k) k, sub_add_cancel])
      refine (Jordan.disjoint_inside _).le_bot ⟨hy, ?_⟩
      rw [h'.eq_of_class hγ (Or.inl hy)
        (Or.inr (mem_image_of_mem c' (Ioo_subset_Icc_self hu'))) hyc]
      exact mem_image_of_mem c' (Ioo_subset_Icc_self hu')
    exact ih _ (hlt.trans_le hn) t₀ t₁ c' h' (hfree.mono_left hsub) le_rfl

end LevelFrame

end Manifold3.SeifertIsotopy
