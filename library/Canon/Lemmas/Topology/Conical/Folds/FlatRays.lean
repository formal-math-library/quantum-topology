import Canon.Lemmas.Topology.Conical.Folds.Covers
import Canon.Lemmas.Topology.Conical.Folds.RayPoints

/-!
# The rays of an open mapping cylinder are flat over the wall

If two rays of an open mapping cylinder at a wall have a common point, they agree, and so do the
rays with these labels over all other points of the wall.  Compact sets of labels contain all rays
that are not near `X₀`.

## Main results

* `Topology.Fold.IsPolarCover.ray_flat`: the rays are flat over the wall.
* `Topology.Fold.IsPolarCover.exists_isCompact_labels`: compact sets of labels.
-/

open Set

noncomputable section

namespace Topology.Fold

section Sides

variable {E : Type} {s Q : Set ℤˣ} {ε : ℤˣ} {δ : ℝ}

theorem mem_range_height_of_nonneg (hε : ε ∈ s) {t : ℝ} (ht : 0 ≤ ((ε : ℤ) : ℝ) * t) :
    t ∈ range (OpenCone.height (s := s)) := by
  refine OpenCone.mem_range_height_iff.2 ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨.inl hε, .inr (by simpa using ht)⟩
  · exact ⟨.inr (by simpa using ht), .inl hε⟩

/-- All numbers on a side that is not flat are labels. -/
theorem mul_mem_labels (hQ : Q ⊆ s) (hε : ε ∈ Q) {a : ℝ} (ha : 0 < a) :
    (ε : ℤ) * a ∈ labels s Q δ := fun ε' h => by
  obtain rfl : ε' = ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
      simp_all [ha.not_gt]
  exact ⟨hQ hε, fun h => absurd hε h⟩

/-- Where the height is zero, the polar height is the coordinate times `t`. -/
theorem polarHeight_of_eq_zero {g : E × ℝ → ℝ} {u : E} {r t : ℝ} (h₀ : g (u, 0) = 0)
    (h : g (u, r) = 0) (ht : 0 ≤ t) : polarHeight g ((u, r), t) = r * t := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [polarHeight]
  · simp [polarHeight, dslope_of_ne _ hr, slope_def_field, h, h₀, Real.sqrt_sq ht]

/-- The labels which are at most two over the sides that are not flat, and at most the half of the
bound over the flat ones, lie in a compact set. -/
theorem exists_isCompact_subset_labels (hQ : Q ⊆ s) :
    ∃ B ⊆ labels s Q δ, IsCompact B ∧ ∀ l ∈ labels s Q δ, (∀ ε ∈ Q, ((ε : ℤ) : ℝ) * l ≤ 2) →
      (∀ ε ∉ Q, ((ε : ℤ) : ℝ) * l ≤ δ / 2) → l ∈ B := by
  classical
  let b (ε : ℤˣ) : ℝ := if ε ∈ Q then 2 else if ε ∈ s then δ / 2 else 0
  have hb (l : ℝ) : l ∈ Icc (-b (-1)) (b 1) ↔ ∀ ε : ℤˣ, ((ε : ℤ) : ℝ) * l ≤ b ε := by
    refine ⟨fun h ε => ?_, fun h => ⟨?_, ?_⟩⟩
    · rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa using h.2
      · have := h.1
        push_cast
        linarith
    · have := h (-1)
      push_cast at this
      linarith
    · simpa using h 1
  refine ⟨Icc (-b (-1)) (b 1), fun l hl ε hε => ?_, isCompact_Icc, fun l hl h₁ h₂ =>
    (hb l).2 fun ε => ?_⟩
  · have h := (hb l).1 hl ε
    simp only [b] at h
    split_ifs at h with hεQ hεs
    · exact ⟨hQ hεQ, fun h => absurd hεQ h⟩
    · exact ⟨hεs, fun _ => by rw [abs_eq_of_nonneg hε.le]; linarith⟩
    · exact absurd h hε.not_ge
  · simp only [b]
    split_ifs with hεQ hεs
    · exact h₁ ε hεQ
    · exact h₂ ε hεQ
    · exact not_lt.1 fun h => hεs (hl ε h).1

end Sides

variable {E V V' J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {X₀ A₀ : Set V'} {U A : Set V} {p : V → V'} {s₀ : Set ℤˣ} {δ₀ δ η : ℝ}
  {c₀ : E × ℝ → V'} {φ₀ : V' → E × ℝ}

section Chart

variable {C : Chart E V} {Q : Set ℤˣ} {S : E × ℝ × ℝ → ℝ}

/-- The rays over the flat sides and over the wall are the segments over the points of the chart. -/
theorem IsPolar.ray_eq_of_height_eq_zero (hS : IsPolar C Q S η δ)
    (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C) {u : E} {l : ℝ}
    (hz : (u, l) ∈ sideBox E C.sides δ) (h0 : C.height (u, l) = 0) :
    l ∈ labels C.sides Q δ ∧ ∀ v : E × ℝ, ‖v.1‖ < η ∧ 0 < v.2 ∧ v.2 < η →
      ray C Q S (v, l) = (C.param (v.1, l), v.2) := by
  have hQ : ∀ ε ∈ Q, (ε : ℤ) * l ≤ 0 := fun ε hε =>
    not_lt.1 fun h => hS.height_ne ε hε _ hz h h0
  have hl : l ∈ labels C.sides Q δ := fun ε hε =>
    ⟨mem_sides_of_mem_sideBox hz hε, fun _ => hz.1.2⟩
  refine ⟨hl, fun ⟨v, ρ⟩ ⟨hv, hρ, hρη⟩ => ?_⟩
  have hs : speed Q l = 1 := speed_eq_one fun ε hε => (hQ ε hε).trans (by norm_num)
  have hvδ := hv.trans hS.lt
  have hvz : (v, l) ∈ sideBox E C.sides δ := ⟨⟨hvδ, hz.1.2⟩, hz.2⟩
  have hv0 : C.height (v, l) = 0 := by
    rcases eq_or_ne l 0 with rfl | hl0
    · exact hC.height_zero v hvδ
    · obtain ⟨ε, hε, hεl⟩ := exists_pos_of_mem_sideBox hvz hl0
      exact hS.height_eq ε ⟨hε, fun h => (hQ ε h).not_gt hεl⟩ _ hvz hεl
  have hp := polarHeight_of_eq_zero (hC.height_zero v hvδ) hv0 hρ.le
  have hm := mem_region (ρ := ρ) hl hv hρ hρη
  rw [hs, mul_one, ← hp] at hm
  simp only [ray, hs, mul_one]
  rw [← hp, hS.eq _ _ _ hvz hm]

/-- The points of a ray depend continuously on the label. -/
theorem IsPolar.continuousOn_ray (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C)
    {w : E × ℝ} (hw : ‖w.1‖ < η ∧ 0 < w.2 ∧ w.2 < η) :
    ContinuousOn (fun l => ray C Q S (w, l)) (labels C.sides Q δ) := by
  have hs := (contDiff_speed Q).continuous
  have hm : MapsTo (fun l => (w.1, l * (w.2 * speed Q l), w.2 * speed Q l)) (labels C.sides Q δ)
      (region E C.sides Q η δ) := fun l hl => mem_region hl hw.1 hw.2.1 hw.2.2
  have h : ContinuousOn (fun l => (w.1, S (w.1, l * (w.2 * speed Q l), w.2 * speed Q l)))
      (labels C.sides Q δ) :=
    continuousOn_const.prodMk (hS.contDiffOn.continuousOn.comp (by fun_prop) hm)
  exact (hC.isBoxChart.contDiffOn.continuousOn.comp h fun l hl => (hS.mem _ (hm hl)).1.1).prodMk
    (by fun_prop)

/-- Over a side that is not flat the image lies on one side of the wall. -/
theorem IsPolar.exists_side (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C) {ε : ℤˣ}
    (hε : ε ∈ Q) :
    ∃ σ ∈ s₀, ∀ z ∈ sideBox E C.sides δ, 0 < ((ε : ℤ) : ℝ) * z.2 →
      0 < ((σ : ℤ) : ℝ) * C.height z := by
  have hδ : 0 < δ := hS.pos.trans hS.lt
  let D : Set (E × ℝ) := Metric.ball 0 δ ∩ {z | 0 < ((ε : ℤ) : ℝ) * z.2}
  have hD : ∀ z ∈ D, z ∈ sideBox E C.sides δ := fun z hz =>
    ⟨box_eq_ball.ge hz.1, mem_range_height_of_nonneg (hS.subset hε) hz.2.le⟩
  have hDc : IsPreconnected D := ((convex_ball _ _).inter (convex_halfSpace_gt
    (f := fun z : E × ℝ => ((ε : ℤ) : ℝ) * z.2) ⟨fun _ _ => mul_add _ _ _, fun _ _ =>
      mul_left_comm _ _ _⟩ 0)).isPreconnected
  have hne : ∀ z ∈ D, C.height z ≠ 0 := fun z hz => hS.height_ne ε hε z (hD z hz) hz.2
  have h0 : ((0, (ε : ℤ) * (δ / 2)) : E × ℝ) ∈ D := by
    have h : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
    refine ⟨box_eq_ball.le ⟨by simpa, ?_⟩, ?_⟩ <;>
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa
  obtain ⟨σ, hσ⟩ := exists_nonneg (C.height (0, (ε : ℤ) * (δ / 2)))
  have hσ0 : ((σ : ℤ) : ℝ) ≠ 0 := by simp
  refine ⟨σ, mem_sides_of_mem_sideBox (hC.map_eq _ (hD _ h0)).1
    (hσ.lt_of_ne' (mul_ne_zero hσ0 (hne _ h0))), fun z hz hzε => ?_⟩
  have hzD : z ∈ D := ⟨box_eq_ball.le hz.1, hzε⟩
  by_contra! h
  obtain ⟨x, hx, hx0⟩ := hDc.intermediate_value hzD h0 (f := fun z => ((σ : ℤ) : ℝ) * C.height z)
    (continuousOn_const.mul (hC.contDiffOn.continuousOn.mono fun z hz => box_eq_ball.ge hz.1))
      ⟨h, hσ⟩
  exact mul_ne_zero hσ0 (hne x hx) hx0

/-- The points of the rays lie in the second part of the mapping cylinder. -/
theorem IsPolar.ray_mem (hS : IsPolar C Q S η δ) (hC : IsFoldChart U A p s₀ δ₀ c₀ δ C) (hη : η ≤ 1)
    {l : ℝ}
    (hl : l ∈ labels C.sides Q δ) {w : E × ℝ} (hw : ‖w.1‖ < η ∧ 0 < w.2 ∧ w.2 < η) :
    ray C Q S (w, l) ∈ U ×ˢ Ioo (0 : ℝ) 1 := by
  obtain ⟨r, hr, he, -⟩ := hS.ray_eq hl hw.1 hw.2.1 hw.2.2
  obtain ⟨O, -, hO⟩ := hC.isBoxChart.exists_isOpen
  rw [he]
  refine ⟨(hO.ge (mem_image_of_mem _ hr)).1, mul_pos hw.2.1 (speed_pos _ _), ?_⟩
  exact (mul_le_of_le_one_right hw.2.1.le (speed_le_one _ _)).trans_lt (hw.2.2.trans_le hη)

end Chart

variable [NormedAddCommGroup V'] [NormedSpace ℝ V'] {C : J → Chart E V} {Q : J → Set ℤˣ}
  {S : J → E × ℝ × ℝ → ℝ}

/-- **The rays are flat over the wall**: if two rays have a common point, their coordinates on the
wall and times agree there, and the rays agree. -/
theorem IsPolarCover.ray_flat (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) {i j : J}
    {l l' : ℝ} (hl : l ∈ labels (C i).sides (Q i) δ) (hl' : l' ∈ labels (C j).sides (Q j) δ)
    {w w' : E × ℝ} (hw : ‖w.1‖ < η ∧ 0 < w.2 ∧ w.2 < η) (hw' : ‖w'.1‖ < η ∧ 0 < w'.2 ∧ w'.2 < η)
    (hr : ray (C i) (Q i) (S i) (w, l) = ray (C j) (Q j) (S j) (w', l')) :
    w = w' ∧ (i = j → l = l') ∧ ∀ v : E × ℝ, ‖v.1‖ < η ∧ 0 < v.2 ∧ v.2 < η →
      ray (C i) (Q i) (S i) (v, l) = ray (C j) (Q j) (S j) (v, l') := by
  obtain ⟨r, hz, he, hp⟩ := (h.isPolar i).ray_eq hl hw.1 hw.2.1 hw.2.2
  obtain ⟨r', hz', he', hp'⟩ := (h.isPolar j).ray_eq hl' hw'.1 hw'.2.1 hw'.2.2
  have hc := h.isCover
  have hi := hc.isFoldChart i
  have hj := hc.isFoldChart j
  obtain ⟨u, ρ⟩ := w
  obtain ⟨u', ρ'⟩ := w'
  have heq := hr
  rw [he, he', Prod.mk.injEq] at heq
  obtain ⟨hq, ht⟩ := heq
  obtain ⟨hm, hpi⟩ := hi.map_eq _ hz
  obtain ⟨hm', hpj⟩ := hj.map_eq _ hz'
  have hb : (u, (C i).height (u, r)) = (u', (C j).height (u', r')) := by
    rw [← hc.isBoxChart.left_inv _ hm, ← hc.isBoxChart.left_inv _ hm', ← hpi, ← hpj, hq]
  obtain ⟨rfl, hb⟩ := Prod.mk.inj hb
  have ht0 : 0 < ρ * speed (Q i) l := mul_pos hw.2.1 (speed_pos _ _)
  by_cases hij : i = j
  · subst hij
    have hrr : (u, r) = (u, r') := by
      rw [← hi.isBoxChart.left_inv _ hz, hq, hi.isBoxChart.left_inv _ hz']
    obtain rfl := (Prod.mk.inj hrr).2
    rw [← ht] at hp'
    obtain rfl := mul_right_cancel₀ ht0.ne' (hp.symm.trans hp')
    exact ⟨Prod.ext rfl (mul_right_cancel₀ (speed_pos _ _).ne' ht), fun _ => rfl, fun _ _ => rfl⟩
  · have h0 := hc.height_eq i j hij _ hz _ hz' hq
    have h0' : (C j).height (u, r') = 0 := hb.symm.trans h0
    rw [polarHeight_of_eq_zero (hi.height_zero u hz.1.1) h0 ht0.le] at hp
    rw [polarHeight_of_eq_zero (hj.height_zero u hz.1.1) h0' (ht ▸ ht0.le)] at hp'
    obtain rfl := mul_right_cancel₀ ht0.ne' hp
    obtain rfl := mul_right_cancel₀ (ht ▸ ht0.ne') hp'
    have hf := ((h.isPolar i).ray_eq_of_height_eq_zero hi hz h0).2
    have hf' := ((h.isPolar j).ray_eq_of_height_eq_zero hj hz' h0').2
    rw [hf _ hw, hf' _ hw', Prod.mk.injEq] at hr
    refine ⟨Prod.ext rfl hr.2, fun h => absurd h hij, fun v hv => ?_⟩
    rw [hf v hv, hf' v hv,
      hc.param_eq i j u r r' hz hz' h0 hr.1 v.1 (hv.1.trans (h.isPolar i).lt)]

/-- Every ray that is not over a side where the map is not flat has a small label in a chart. -/
theorem IsPolarCover.exists_ray_eq_of_nonpos
    (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η) {j : J} {l : ℝ}
    (hl : l ∈ labels (C j).sides (Q j) δ) (hQ : ∀ ε ∈ Q j, ((ε : ℤ) : ℝ) * l ≤ 0) {w : E × ℝ}
    (hw : ‖w.1‖ < η ∧ 0 < w.2 ∧ w.2 < η) :
    ∃ i, ∃ l' ∈ labels (C i).sides (Q i) δ, |l'| ≤ δ / 2 ∧ (∀ ε ∈ Q i, ((ε : ℤ) : ℝ) * l' ≤ 0) ∧
      ray (C j) (Q j) (S j) (w, l) = ray (C i) (Q i) (S i) (w, l') := by
  have hc := h.isCover
  have hj := hc.isFoldChart j
  have hδ := h.pos.trans h.lt
  have hu := hw.1.trans h.lt
  obtain ⟨hz, h0⟩ : (w.1, l) ∈ sideBox E (C j).sides δ ∧ (C j).height (w.1, l) = 0 := by
    rcases eq_or_ne l 0 with rfl | hl0
    · exact ⟨⟨⟨hu, by simpa⟩, OpenCone.apex, rfl⟩, hj.height_zero _ hu⟩
    · obtain ⟨ε, hε⟩ := exists_nonneg l
      replace hε : 0 < ((ε : ℤ) : ℝ) * l := hε.lt_of_ne' (mul_ne_zero (by simp) hl0)
      have hεQ : ε ∉ Q j := fun h => (hQ ε h).not_gt hε
      obtain ⟨hs, hlδ⟩ := hl ε hε
      have hz : (w.1, l) ∈ sideBox E (C j).sides δ :=
        ⟨⟨hu, hlδ hεQ⟩, mem_range_height_of_nonneg hs hε.le⟩
      exact ⟨hz, (h.isPolar j).height_eq ε ⟨hs, hεQ⟩ _ hz hε⟩
  obtain ⟨hm, hp⟩ := hj.map_eq _ hz
  obtain ⟨O, -, hO⟩ := hj.isBoxChart.exists_isOpen
  obtain ⟨i, ⟨u, r⟩, hzr, hr⟩ := h.covers _ (hO.ge (mem_image_of_mem _ hz)).1
    (hp ▸ mem_image_of_mem _ ⟨⟨hw.1, by simp [h0, h.pos]⟩, hm.2⟩)
  have hz' : (u, r) ∈ sideBox E (C i).sides δ :=
    ⟨⟨hzr.1.1.trans (half_lt_self hδ), hzr.1.2.trans (half_lt_self hδ)⟩, hzr.2⟩
  obtain ⟨hm', hp'⟩ := (hc.isFoldChart i).map_eq _ hz'
  have hb : (w.1, (C j).height (w.1, l)) = (u, (C i).height (u, r)) := by
    rw [← hc.isBoxChart.left_inv _ hm, ← hp, ← hr, hp', hc.isBoxChart.left_inv _ hm']
  obtain ⟨rfl, hb⟩ := Prod.mk.inj hb
  have h0' := hb.symm.trans h0
  obtain ⟨hl', hf⟩ := (h.isPolar i).ray_eq_of_height_eq_zero (hc.isFoldChart i) hz' h0'
  refine ⟨i, r, hl', hzr.1.2.le, fun ε hε => not_lt.1 fun hlt =>
    (h.isPolar i).height_ne ε hε _ hz' hlt h0', ?_⟩
  rw [((h.isPolar j).ray_eq_of_height_eq_zero hj hz h0).2 _ hw, hf _ hw, hr]

/-- Compact sets of labels contain those of all rays through the points over a point of the wall, at
a given time, except for those with large labels over the sides where the map is not flat. -/
theorem IsPolarCover.exists_isCompact_labels (h : IsPolarCover X₀ A₀ U A p s₀ δ₀ c₀ φ₀ C Q S δ η)
    {w : E × ℝ} (hw : ‖w.1‖ < η ∧ 0 < w.2 ∧ w.2 < η) :
    ∃ B : ∀ j, Set (labels (C j).sides (Q j) δ), (∀ j, IsCompact (B j)) ∧
      ∀ j (l : labels (C j).sides (Q j) δ), (∃ ε ∈ Q j, 2 < ((ε : ℤ) : ℝ) * l) ∨
        ∃ i, ∃ l' ∈ B i, ray (C j) (Q j) (S j) (w, l) = ray (C i) (Q i) (S i) (w, l') := by
  choose B hBl hBc hB using fun j =>
    exists_isCompact_subset_labels (δ := δ) (h.isPolar j).subset
  refine ⟨fun j => {l | l.1 ∈ B j}, fun j => Subtype.isCompact_iff.2 ?_, fun j l => ?_⟩
  · convert hBc j using 1
    exact (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 (hBl j))
  · refine or_iff_not_imp_left.2 fun hl => ?_
    push Not at hl
    by_cases hl0 : ∀ ε ∈ Q j, ((ε : ℤ) : ℝ) * l ≤ 0
    · obtain ⟨i, l', hl', h1, h2, h3⟩ := h.exists_ray_eq_of_nonpos l.2 hl0 hw
      refine ⟨i, ⟨l', hl'⟩, hB i l' hl' (fun ε hε => (h2 ε hε).trans zero_le_two) fun ε _ =>
        (le_abs_self _).trans ?_, h3⟩
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using h1
    · push Not at hl0
      obtain ⟨ε, hε, hε0⟩ := hl0
      refine ⟨j, l, hB j l l.2 hl fun ε' hε' => ?_, rfl⟩
      have hδ := half_pos (h.pos.trans h.lt)
      obtain rfl : ε' = -ε := Int.units_ne_iff_eq_neg.1 fun he => hε' (he ▸ hε)
      push_cast
      linarith

end Topology.Fold

end
