/-
Clusters of finitely many points of the plane along an ultrafilter.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Clusters of finitely many moving points

Finitely many distinct points of the plane move along an ultrafilter.  A set of labels is a
cluster when its diameter becomes negligible against its distance from the other points.
Clusters are nested or disjoint; in the coordinate that gives a cluster diameter one its points
tend to finitely many limits, and the labels with one limit form the largest clusters below it.
So the plane falls into the bodies of the clusters and the necks between them: this is the
cluster tree that the branch values of covers of bounded degree give.

## Main definitions

* `StableMappingClass.Moduli.Cluster.IsCluster`: clusters.
* `StableMappingClass.Moduli.Cluster.coord`: the coordinate of a cluster.
* `StableMappingClass.Moduli.Cluster.point`: the limit of a point in that coordinate.
* `StableMappingClass.Moduli.Cluster.child`: the labels with the same limit.

## Main results

* `StableMappingClass.Moduli.Cluster.eventually_norm_sub_point_lt`: a smaller cluster sits at
  its limit point.
* `StableMappingClass.Moduli.Cluster.eventually_zones`: the zones of the clusters are eventually
  nested in the discs round the limit points, which are disjoint.
* `StableMappingClass.Moduli.Cluster.exists_body_or_neck`: every point lies in a body or a neck.
-/

open Filter Topology Set Metric

noncomputable section

namespace StableMappingClass.Moduli.Cluster

variable {α : Type*} {m : ℕ} (l : Ultrafilter α) (z : Fin m → α → ℂ)

/-- The labels in `S` form a cluster: their distances are negligible against those to the
others. -/
def IsCluster (S : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S,
    Tendsto (fun D => ‖z i D - z j D‖ / ‖z i D - z k D‖) l (𝓝 0)

/-- The diameter of the points of a set of labels. -/
def radius (S : Finset (Fin m)) (D : α) : ℝ := diam ((fun i => z i D) '' S)

/-- The point with the least label. -/
def center (S : Finset (Fin m)) (D : α) : ℂ := if h : S.Nonempty then z (S.min' h) D else 0

/-- The coordinate in which the points of `S` have diameter one and the first is at zero. -/
def coord (S : Finset (Fin m)) (D : α) (w : ℂ) : ℂ := (w - center z S D) / (radius z S D : ℂ)

/-- The limit of the `i`-th point in the coordinate of `S`. -/
def point (S : Finset (Fin m)) (i : Fin m) : ℂ :=
  limUnder (l : Filter α) fun D => coord z S D (z i D)

/-- The labels of `S` with the same limit as `i`. -/
def child (S : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  S.filter fun j => point l z S j = point l z S i

/-- The zone of a cluster in the plane. -/
def zone (δ : ℝ) (S : Finset (Fin m)) (D : α) : Set ℂ := {w | ‖coord z S D w‖ ≤ 1 / δ}

/-- The disc of the cluster `S` round the points of the sub-cluster `T`. -/
def disc (δ : ℝ) (S T : Finset (Fin m)) (D : α) : Set ℂ :=
  {w | ‖coord z S D w - coord z S D (center z T D)‖ < δ}

variable {z} in
/-- The radius is not negative. -/
theorem radius_nonneg (S : Finset (Fin m)) (D : α) : 0 ≤ radius z S D := diam_nonneg

variable {z} in
/-- Distances in `S` are at most the radius. -/
theorem norm_sub_le_radius {S : Finset (Fin m)} {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (D : α) :
    ‖z i D - z j D‖ ≤ radius z S D := by
  rw [← dist_eq_norm]
  exact dist_le_diam_of_mem (S.finite_toSet.image _).isBounded (mem_image_of_mem _ hi)
    (mem_image_of_mem _ hj)

variable {z} in
/-- The center is one of the points. -/
theorem exists_mem_eq_center {S : Finset (Fin m)} (hS : S.Nonempty) (D : α) :
    ∃ i ∈ S, center z S D = z i D :=
  ⟨S.min' hS, S.min'_mem hS, dif_pos hS⟩

/-- A difference of coordinates. -/
theorem coord_sub (S : Finset (Fin m)) (D : α) (w w' : ℂ) :
    coord z S D w - coord z S D w' = (w - w') / (radius z S D : ℂ) := by
  simp only [coord, ← sub_div]
  ring

/-- The norm of a difference of coordinates. -/
theorem norm_coord_sub (S : Finset (Fin m)) (D : α) (w w' : ℂ) :
    ‖coord z S D w - coord z S D w'‖ = ‖w - w'‖ / radius z S D := by
  rw [coord_sub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg S D)]

variable {l z}

/-- **Clusters are nested or disjoint.** -/
theorem IsCluster.subset_or_subset_or_disjoint (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S T : Finset (Fin m)} (hS : IsCluster l z S) (hT : IsCluster l z T) :
    S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
  by_contra! h
  obtain ⟨hST, hTS, hd⟩ := h
  obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.1 hST
  obtain ⟨k, hkT, hkS⟩ := Finset.not_subset.1 hTS
  obtain ⟨j, hjS, hjT⟩ := Finset.not_disjoint_iff.1 hd
  have h1 := hS.2 j hjS i hiS k hkS
  have h2 := hT.2 j hjT k hkT i hiT
  have hne : ∀ᶠ D in l, z j D ≠ z i D ∧ z j D ≠ z k D :=
    (hz (by rintro rfl; exact hiT hjT)).and (hz (by rintro rfl; exact hkS hjS))
  have hlt : ∀ᶠ D in l, ‖z j D - z i D‖ / ‖z j D - z k D‖ < 1 ∧
      ‖z j D - z k D‖ / ‖z j D - z i D‖ < 1 :=
    (h1.eventually_lt_const one_pos).and (h2.eventually_lt_const one_pos)
  obtain ⟨D, ⟨hi, hk⟩, h1', h2'⟩ := (hne.and hlt).exists
  rw [div_lt_one (norm_pos_iff.2 (sub_ne_zero.2 hk))] at h1'
  rw [div_lt_one (norm_pos_iff.2 (sub_ne_zero.2 hi))] at h2'
  exact lt_irrefl _ (h1'.trans h2')

/-- All labels form a cluster. -/
theorem isCluster_univ [NeZero m] : IsCluster l z Finset.univ :=
  ⟨Finset.univ_nonempty, fun _ _ _ _ k hk => absurd (Finset.mem_univ k) hk⟩

/-- A single label forms a cluster. -/
theorem isCluster_singleton (i : Fin m) : IsCluster l z {i} := by
  refine ⟨Finset.singleton_nonempty i, fun a ha b hb k _ => ?_⟩
  rw [Finset.mem_singleton] at ha hb
  simp [ha, hb]

/-- The radius of two or more points is eventually positive. -/
theorem eventually_radius_pos (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S : Finset (Fin m)} (hS : 1 < S.card) : ∀ᶠ D in l, 0 < radius z S D := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hS
  filter_upwards [hz hij] with D hD
  exact lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 hD)) (norm_sub_le_radius hi hj D)

/-- The points of `S` have limits in its coordinate. -/
theorem tendsto_point (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D) {S : Finset (Fin m)}
    (hS : 1 < S.card) {i : Fin m} (hi : i ∈ S) :
    Tendsto (fun D => coord z S D (z i D)) l (𝓝 (point l z S i)) := by
  refine tendsto_nhds_limUnder ?_
  have hb : (l.map fun D => coord z S D (z i D)) ≤ 𝓟 (closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [eventually_radius_pos hz hS] with D hD
    obtain ⟨c, hc, hcD⟩ := exists_mem_eq_center (z := z) ⟨i, hi⟩ D
    rw [mem_preimage, mem_closedBall_zero_iff, coord, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hD.le, div_le_one hD, hcD]
    exact norm_sub_le_radius hi hc D
  obtain ⟨q, -, hq⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds _ hb
  exact ⟨q, hq⟩

/-- The limits of the points of `S` lie in the closed unit disc. -/
theorem norm_point_le (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D) {S : Finset (Fin m)}
    (hS : 1 < S.card) {i : Fin m} (hi : i ∈ S) : ‖point l z S i‖ ≤ 1 := by
  refine le_of_tendsto (tendsto_point hz hS hi).norm ?_
  filter_upwards [eventually_radius_pos hz hS] with D hD
  obtain ⟨c, hc, hcD⟩ := exists_mem_eq_center (z := z) ⟨i, hi⟩ D
  rw [coord, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le, div_le_one hD, hcD]
  exact norm_sub_le_radius hi hc D

/-- Two of the limits are at distance one. -/
theorem exists_norm_point_sub_eq_one (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S : Finset (Fin m)} (hS : 1 < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, ‖point l z S i - point l z S j‖ = 1 := by
  have hne : (S ×ˢ S).Nonempty := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    exact ⟨(i, i), Finset.mk_mem_product hi hi⟩
  have hmax : ∀ D, ∃ p ∈ S ×ˢ S, ‖z p.1 D - z p.2 D‖ = radius z S D := fun D => by
    obtain ⟨p, hp, hmax⟩ := (S ×ˢ S).exists_max_image (fun p => ‖z p.1 D - z p.2 D‖) hne
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    refine ⟨p, hp, le_antisymm (norm_sub_le_radius hp1 hp2 D)
      (diam_le_of_forall_dist_le (norm_nonneg _) ?_)⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm]
    exact hmax (a, b) (Finset.mk_mem_product ha hb)
  have hev : ∀ᶠ D in l, ∃ p ∈ (↑(S ×ˢ S) : Set (Fin m × Fin m)),
      ‖z p.1 D - z p.2 D‖ = radius z S D :=
    Eventually.of_forall fun D => by simpa using hmax D
  obtain ⟨p, hp, hpD⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (S ×ˢ S).finite_toSet).1 hev
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hp)
  refine ⟨p.1, hp1, p.2, hp2, tendsto_nhds_unique
    ((tendsto_point hz hS hp1).sub (tendsto_point hz hS hp2)).norm
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [hpD, eventually_radius_pos hz hS] with D hD hpos
  rw [norm_coord_sub, hD, div_self hpos.ne']

/-- The distances in `S` are negligible against those to the other points. -/
theorem IsCluster.tendsto_radius_div {S : Finset (Fin m)} (hS : IsCluster l z S) {i k : Fin m}
    (hi : i ∈ S) (hk : k ∉ S) :
    Tendsto (fun D => radius z S D / ‖z i D - z k D‖) l (𝓝 0) := by
  have hsum := tendsto_finsetSum S fun a ha => hS.2 i hi a ha k hk
  refine squeeze_zero (g := fun D => 2 * ∑ a ∈ S, ‖z i D - z a D‖ / ‖z i D - z k D‖)
    (fun D => div_nonneg diam_nonneg (norm_nonneg _)) (fun D => ?_)
    (by simpa using hsum.const_mul 2)
  rw [← Finset.sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (diam_le_of_forall_dist_le
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun c _ => norm_nonneg _)) ?_) (norm_nonneg _)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  calc dist (z a D) (z b D) ≤ dist (z a D) (z i D) + dist (z i D) (z b D) := dist_triangle _ _ _
    _ ≤ (∑ c ∈ S, ‖z i D - z c D‖) + ∑ c ∈ S, ‖z i D - z c D‖ := by
      gcongr
      · rw [dist_comm, dist_eq_norm]
        exact Finset.single_le_sum (f := fun c => ‖z i D - z c D‖) (fun c _ => norm_nonneg _) ha
      · rw [dist_eq_norm]
        exact Finset.single_le_sum (f := fun c => ‖z i D - z c D‖) (fun c _ => norm_nonneg _) hb
    _ = 2 * ∑ c ∈ S, ‖z i D - z c D‖ := (two_mul _).symm

/-- The radius of a smaller cluster is negligible against that of a larger one. -/
theorem IsCluster.tendsto_radius_div_radius (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S T : Finset (Fin m)} (hT : IsCluster l z T) (hTS : T ⊂ S) :
    Tendsto (fun D => radius z T D / radius z S D) l (𝓝 0) := by
  obtain ⟨i, hi⟩ := hT.1
  obtain ⟨k, hkS, hkT⟩ := Finset.exists_of_ssubset hTS
  refine squeeze_zero' (Eventually.of_forall fun D => div_nonneg diam_nonneg diam_nonneg) ?_
    (hT.tendsto_radius_div hi hkT)
  filter_upwards [hz (show i ≠ k by rintro rfl; exact hkT hi)] with D hD
  exact div_le_div_of_nonneg_left diam_nonneg (norm_pos_iff.2 (sub_ne_zero.2 hD))
    (norm_sub_le_radius (hTS.1 hi) hkS D)

/-- The points of a smaller cluster have one limit. -/
theorem IsCluster.subset_child (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S T : Finset (Fin m)} (hS : 1 < S.card) (hT : IsCluster l z T) (hTS : T ⊂ S) {i : Fin m}
    (hi : i ∈ T) : T ⊆ child l z S i := fun j hj => by
  refine Finset.mem_filter.2 ⟨hTS.1 hj, sub_eq_zero.1 (tendsto_nhds_unique
    ((tendsto_point hz hS (hTS.1 hj)).sub (tendsto_point hz hS (hTS.1 hi))) ?_)⟩
  refine squeeze_zero_norm (fun D => ?_) (hT.tendsto_radius_div_radius hz hTS)
  rw [norm_coord_sub]
  exact div_le_div_of_nonneg_right (norm_sub_le_radius hj hi D) diam_nonneg

/-- The label itself is in its child. -/
theorem mem_child {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) : i ∈ child l z S i :=
  Finset.mem_filter.2 ⟨hi, rfl⟩

/-- A child is a proper subset. -/
theorem child_ssubset (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D) {S : Finset (Fin m)}
    (hS : 1 < S.card) (i : Fin m) : child l z S i ⊂ S := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_norm_point_sub_eq_one hz hS
  refine Finset.filter_ssubset.2 ?_
  by_cases h : point l z S a = point l z S i
  · exact ⟨b, hb, fun hb' => by simp [h, hb'] at hab⟩
  · exact ⟨a, ha, h⟩

/-- The others are infinitely far in the coordinate of a cluster. -/
theorem IsCluster.tendsto_norm_coord_atTop (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S : Finset (Fin m)} (hS : IsCluster l z S) (hcard : 1 < S.card) {k : Fin m} (hk : k ∉ S) :
    Tendsto (fun D => ‖coord z S D (z k D)‖) l atTop := by
  have hc := S.min'_mem hS.1
  have h1 : ∀ᶠ D in l, 0 < radius z S D / ‖z (S.min' hS.1) D - z k D‖ := by
    filter_upwards [eventually_radius_pos hz hcard,
      hz (show S.min' hS.1 ≠ k by rintro rfl; exact hk hc)] with D hD hD'
    exact div_pos hD (norm_pos_iff.2 (sub_ne_zero.2 hD'))
  refine ((tendsto_nhdsWithin_iff.2
    ⟨hS.tendsto_radius_div hc hk, h1⟩).inv_tendsto_nhdsGT_zero).congr' ?_
  filter_upwards with D
  simp [coord, center, hS.1, norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg S D)]

/-- **The children of a cluster are clusters.** -/
theorem IsCluster.isCluster_child (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S : Finset (Fin m)}
    (hS : IsCluster l z S) (hcard : 1 < S.card) {i : Fin m} (hi : i ∈ S) :
    IsCluster l z (child l z S i) := by
  refine ⟨⟨i, mem_child hi⟩, fun a ha b hb k hk => ?_⟩
  obtain ⟨haS, haq⟩ := Finset.mem_filter.1 ha
  obtain ⟨hbS, hbq⟩ := Finset.mem_filter.1 hb
  by_cases hkS : k ∈ S
  · have hne : point l z S a ≠ point l z S k := fun h =>
      hk (Finset.mem_filter.2 ⟨hkS, h.symm.trans haq⟩)
    have h1 := ((tendsto_point hz hcard haS).sub (tendsto_point hz hcard hbS)).norm.div
      ((tendsto_point hz hcard haS).sub (tendsto_point hz hcard hkS)).norm
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
    rw [haq, hbq, sub_self, norm_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_radius_pos hz hcard] with D hD
    simp only [Pi.div_apply, norm_coord_sub]
    exact div_div_div_cancel_right₀ hD.ne' _ _
  · exact hS.2 a haS b hbS k hkS

/-- Two children that meet are equal. -/
theorem child_eq_of_mem {S : Finset (Fin m)} {i j : Fin m} (h : j ∈ child l z S i) :
    child l z S j = child l z S i :=
  Finset.filter_congr fun _ _ => by rw [(Finset.mem_filter.1 h).2]

/-- **A cluster other than the largest is a child.** -/
theorem IsCluster.exists_parent [NeZero m] (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {T : Finset (Fin m)} (hT : IsCluster l z T) (hne : T ≠ Finset.univ) :
    ∃ S i, IsCluster l z S ∧ 1 < S.card ∧ i ∈ S ∧ T ⊂ S ∧ child l z S i = T := by
  classical
  obtain ⟨S, hSmem, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun S => IsCluster l z S ∧ T ⊂ S) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, isCluster_univ,
      Finset.ssubset_univ_iff.2 hne⟩⟩
  obtain ⟨-, hS, hTS⟩ := Finset.mem_filter.1 hSmem
  have hcard : 1 < S.card :=
    lt_of_le_of_lt (Finset.card_pos.2 hT.1) (Finset.card_lt_card hTS)
  obtain ⟨i, hi⟩ := hT.1
  refine ⟨S, i, hS, hcard, hTS.1 hi, hTS,
    (eq_of_le_of_not_lt (hT.subset_child hz hcard hTS hi) fun hlt => ?_).symm⟩
  exact absurd (hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    hS.isCluster_child hz hcard (hTS.1 hi),
    hlt⟩)) (not_le.2 (Finset.card_lt_card (child_ssubset hz hcard i)))

/-- **A smaller cluster sits at its limit point**, with any bounded part of its coordinate. -/
theorem eventually_norm_sub_point_lt (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S T : Finset (Fin m)} (hS : 1 < S.card) (hT : IsCluster l z T) (hTS : T ⊂ S) {i : Fin m}
    (hi : i ∈ T) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D in l, ∀ w, ‖w - center z T D‖ ≤ R * radius z T D →
      ‖coord z S D w - point l z S i‖ < η := by
  have h1 : Tendsto (fun D => |R| * (radius z T D / radius z S D) +
      radius z T D / radius z S D + ‖coord z S D (z i D) - point l z S i‖) l (𝓝 0) := by
    simpa using (((hT.tendsto_radius_div_radius hz hTS).const_mul |R|).add
      (hT.tendsto_radius_div_radius hz hTS)).add
      (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_point hz hS (hTS.1 hi)))
  filter_upwards [h1.eventually_lt_const hη] with D hD w hw
  obtain ⟨c, hc, hcD⟩ := exists_mem_eq_center (z := z) hT.1 D
  refine lt_of_le_of_lt ?_ hD
  rw [← sub_add_sub_cancel (coord z S D w) (coord z S D (z i D)) (point l z S i),
    ← sub_add_sub_cancel (coord z S D w) (coord z S D (center z T D)) (coord z S D (z i D))]
  refine (norm_add₃_le).trans ?_
  gcongr
  · rw [norm_coord_sub, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (hw.trans ?_) diam_nonneg
    exact mul_le_mul_of_nonneg_right (le_abs_self R) (radius_nonneg T D)
  · rw [norm_coord_sub, hcD]
    exact div_le_div_of_nonneg_right (norm_sub_le_radius hc hi D) diam_nonneg

/-- The center of a smaller cluster tends to its limit point. -/
theorem tendsto_coord_center (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    {S T : Finset (Fin m)} (hS : 1 < S.card) (hT : IsCluster l z T) (hTS : T ⊂ S) {i : Fin m}
    (hi : i ∈ T) :
    Tendsto (fun D => coord z S D (center z T D)) l (𝓝 (point l z S i)) :=
  Metric.tendsto_nhds.2 fun η hη => by
    filter_upwards [eventually_norm_sub_point_lt hz hS hT hTS hi 0 hη] with D hD
    rw [dist_eq_norm]
    exact hD _ (by simp)

/-- A separation of all limit points exists. -/
theorem exists_separation :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖ := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 4 ∧ ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖ := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
      ?_
    simp only [eventually_all]
    intro S i j hne
    refine (Tendsto.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 hne)) ?_)
    exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ0, hδ.1, hδ.2⟩

/-- **The zones are eventually nested**: for a separation `δ`, eventually the zone of a smaller
cluster lies in the disc of its child, discs of a cluster lie in its zone, and discs of
different children are disjoint. -/
theorem eventually_zones (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin m)) (i j : Fin m),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖) :
    ∀ᶠ D in l, ∀ S, IsCluster l z S → 1 < S.card →
      (∀ T, IsCluster l z T → 1 < T.card → T ⊂ S → ∀ i ∈ T,
        zone z δ T D ⊆ disc z δ S (child l z S i) D) ∧
      (∀ i ∈ S, disc z δ S (child l z S i) D ⊆ zone z δ S D) ∧
      ∀ i ∈ S, ∀ j ∈ S, child l z S i ≠ child l z S j →
        Disjoint (disc z δ S (child l z S i) D) (disc z δ S (child l z S j) D) := by
  simp only [eventually_all]
  intro S hS hcard
  have hch : ∀ i ∈ S, Tendsto (fun D => coord z S D (center z (child l z S i) D)) l
      (𝓝 (point l z S i)) := fun i hi =>
    tendsto_coord_center hz hcard (hS.isCluster_child hz hcard hi)
      (child_ssubset hz hcard i) (mem_child hi)
  have hnear : ∀ᶠ D in l, ∀ i ∈ S,
      ‖coord z S D (center z (child l z S i) D) - point l z S i‖ < δ / 2 := by
    simp only [eventually_all]
    intro i hi
    exact (tendsto_iff_norm_sub_tendsto_zero.1 (hch i hi)).eventually_lt_const (by positivity)
  refine (Eventually.and ?_ (Eventually.and ?_ ?_))
  · simp only [eventually_all]
    intro T hT hTc hTS i hi
    filter_upwards [hnear, eventually_radius_pos hz hTc,
      eventually_norm_sub_point_lt hz hcard hT hTS hi (1 / δ) (half_pos hδ)] with D hn hpos hD w hw
    have h1 := hn i (hTS.1 hi)
    have h2 : ‖coord z S D w - point l z S i‖ < δ / 2 := hD w (by
      have := hw
      rwa [zone, mem_ofPred, coord, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_le_iff₀ hpos] at this)
    calc ‖coord z S D w - coord z S D (center z (child l z S i) D)‖
        ≤ ‖coord z S D w - point l z S i‖ +
          ‖point l z S i - coord z S D (center z (child l z S i) D)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ := by rw [norm_sub_rev (point l z S i)]; linarith
  · filter_upwards [hnear] with D hn i hi w hw
    have h1 := hn i hi
    have h2 := norm_point_le hz hcard hi
    have h3 : ‖coord z S D w - coord z S D (center z (child l z S i) D)‖ < δ := hw
    have h4 : (4 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ]; linarith
    have h5 := norm_sub_le_norm_sub_add_norm_sub (coord z S D w)
      (coord z S D (center z (child l z S i) D)) (point l z S i)
    have h6 := norm_le_insert' (coord z S D w) (point l z S i)
    change ‖coord z S D w‖ ≤ 1 / δ
    linarith
  · filter_upwards [hnear] with D hn i hi j hj hne
    have hq : point l z S i ≠ point l z S j := fun h => hne <| by
      simp only [child, h]
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    have h1 := hsep S i j hq
    have h2 := hn i hi
    have h3 := hn j hj
    have h4 : ‖coord z S D w - coord z S D (center z (child l z S i) D)‖ < δ := hw
    have h5 : ‖coord z S D w - coord z S D (center z (child l z S j) D)‖ < δ := hw'
    have h6 := norm_sub_le_norm_sub_add_norm_sub (point l z S i)
      (coord z S D (center z (child l z S i) D)) (point l z S j)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (coord z S D (center z (child l z S i) D))
      (coord z S D w) (point l z S j)
    have h8 := norm_sub_le_norm_sub_add_norm_sub (coord z S D w)
      (coord z S D (center z (child l z S j) D)) (point l z S j)
    rw [norm_sub_rev (point l z S i) (coord z S D (center z (child l z S i) D))] at h6
    rw [norm_sub_rev (coord z S D (center z (child l z S i) D)) (coord z S D w)] at h7
    linarith

/-- **Every point of the plane is in a body, in a neck, or outside the largest zone.** -/
theorem exists_body_or_neck [NeZero m] (hz : Pairwise fun i j => ∀ᶠ D in l, z i D ≠ z j D)
    (hm : 1 < m) {δ : ℝ} (D : α) {w : ℂ} (hw : w ∈ zone z δ Finset.univ D) :
    ∃ S, IsCluster l z S ∧ 1 < S.card ∧ w ∈ zone z δ S D ∧
      ((∀ i ∈ S, w ∉ disc z δ S (child l z S i) D) ∨
        ∃ i ∈ S, w ∈ disc z δ S (child l z S i) D ∧
          (1 < (child l z S i).card → w ∉ zone z δ (child l z S i) D)) := by
  classical
  obtain ⟨S, hSmem, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun S => IsCluster l z S ∧ 1 < S.card ∧ w ∈ zone z δ S D) Finset.card
    ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, isCluster_univ, by simpa using hm, hw⟩⟩
  obtain ⟨-, hS, hcard, hwS⟩ := Finset.mem_filter.1 hSmem
  refine ⟨S, hS, hcard, hwS, or_iff_not_imp_left.2 fun h => ?_⟩
  push Not at h
  obtain ⟨i, hi, hwi⟩ := h
  exact ⟨i, hi, hwi, fun hc hwc => absurd
    (hmin _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS.isCluster_child hz hcard hi, hc, hwc⟩))
    (not_le.2 (Finset.card_lt_card (child_ssubset hz hcard i)))⟩

end StableMappingClass.Moduli.Cluster
