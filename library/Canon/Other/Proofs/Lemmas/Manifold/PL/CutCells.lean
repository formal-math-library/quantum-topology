import Canon.Other.Proofs.Lemmas.Combinatorics.MonotoneCoupling
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# The zero set of a map with given vertex values as a set of triangles

When a map with given vertex values is positive on some vertices and negative on the others, its
zero points on the mixed edges span, along the cuts through the tetrahedra with their diagonals, a
geometric realisation of the frontier which fills the zero set.
-/

open Set
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero point on the segment between two vertices of the affine map with the given values
there. -/
noncomputable def cutPoint (h : E → ℝ) (p : E × E) : E :=
  (-h p.2 / (h p.1 - h p.2)) • p.1 + (h p.1 / (h p.1 - h p.2)) • p.2

variable [LinearOrder E]

/-- The weights on the vertices of a weighted sum of cut points. -/
noncomputable def vertexWeight (h : E → ℝ) (X : Finset (E × E)) (w : E × E → ℝ) (v : E) : ℝ :=
  (∑ p ∈ X.filter (·.1 = v), w p * (-h p.2 / (h p.1 - h p.2))) +
    ∑ p ∈ X.filter (·.2 = v), w p * (h p.1 / (h p.1 - h p.2))

variable {K : Geometry.SimplicialComplex ℝ E} {A q s : Finset E} {h : E → ℝ}
  {X Y Y' : Finset (E × E)} {w : E × E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The two coordinates of a pair in a grid. -/
theorem mem_grid {p : E × E} : p ∈ grid A q ↔ (p.1 ∈ q ∧ p.1 ∈ A) ∧ p.2 ∈ q ∧ p.2 ∉ A := by
  simp [grid]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On a grid with signs a pair has positive and negative value. -/
theorem sub_pos_of_mem (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0) {p : E × E}
    (hp : p ∈ grid A q) : 0 < h p.1 ∧ h p.2 < 0 ∧ 0 < h p.1 - h p.2 := by
  obtain ⟨⟨-, ha⟩, hb, hb'⟩ := mem_grid.1 hp
  have := hA _ ha
  have := hB _ hb hb'
  exact ⟨hA _ ha, hB _ hb hb', by linarith⟩

/-- A weighted sum of cut points is that of the vertices with the vertex weights, and the totals
agree. -/
theorem sum_smul_cutPoint (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hX : X ⊆ grid A q) (w : E × E → ℝ) :
    ∑ p ∈ X, w p • cutPoint h p = ∑ v ∈ q, vertexWeight h X w v • v ∧
      ∑ v ∈ q, vertexWeight h X w v = ∑ p ∈ X, w p := by
  have h1 : ∀ p ∈ X, p.1 ∈ q := fun p hp ↦ (mem_grid.1 (hX hp)).1.1
  have h2 : ∀ p ∈ X, p.2 ∈ q := fun p hp ↦ (mem_grid.1 (hX hp)).2.1
  constructor
  · simp only [vertexWeight, add_smul, Finset.sum_add_distrib, Finset.sum_smul, cutPoint,
      smul_add, smul_smul]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to h1]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun p hp ↦ by
        rw [(Finset.mem_filter.1 hp).2]
    · rw [← Finset.sum_fiberwise_of_maps_to h2]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun p hp ↦ by
        rw [(Finset.mem_filter.1 hp).2]
  · simp only [vertexWeight, Finset.sum_add_distrib]
    rw [Finset.sum_fiberwise_of_maps_to h1, Finset.sum_fiberwise_of_maps_to h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := (sub_pos_of_mem hA hB (hX hp)).2.2
    field_simp
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Times the value of the map, the vertex weights are the marginals of a weight on the pairs. -/
theorem vertexWeight_mul (hX : X ⊆ grid A q) (w : E × E → ℝ) :
    (∀ x, ∑ p ∈ X.filter (·.1 = x), w p * (h p.1 * -h p.2 / (h p.1 - h p.2)) =
        if x ∈ A then vertexWeight h X w x * h x else 0) ∧
      ∀ y, ∑ p ∈ X.filter (·.2 = y), w p * (h p.1 * -h p.2 / (h p.1 - h p.2)) =
        if y ∈ A then 0 else vertexWeight h X w y * -h y := by
  constructor <;> intro v <;> split_ifs with hv
  · have : X.filter (·.2 = v) = ∅ := Finset.filter_eq_empty_iff.2 fun p hp he ↦
      (mem_grid.1 (hX hp)).2.2 (he ▸ hv)
    rw [vertexWeight, this, Finset.sum_empty, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.1 hp).2]
    ring
  · rw [Finset.filter_eq_empty_iff.2 fun p hp (he : p.1 = v) ↦ hv (he ▸ (mem_grid.1 (hX hp)).1.2),
      Finset.sum_empty]
  · rw [Finset.filter_eq_empty_iff.2 fun p hp (he : p.2 = v) ↦ (mem_grid.1 (hX hp)).2.2 (he ▸ hv),
      Finset.sum_empty]
  · have : X.filter (·.1 = v) = ∅ := Finset.filter_eq_empty_iff.2 fun p hp he ↦
      hv (he ▸ (mem_grid.1 (hX hp)).1.2)
    rw [vertexWeight, this, Finset.sum_empty, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.1 hp).2]
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Non-negative weights give non-negative vertex weights. -/
theorem vertexWeight_nonneg (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hX : X ⊆ grid A q) (hw : ∀ p ∈ X, 0 ≤ w p) (v : E) : 0 ≤ vertexWeight h X w v := by
  refine add_nonneg (Finset.sum_nonneg fun p hp ↦ ?_) (Finset.sum_nonneg fun p hp ↦ ?_) <;>
    obtain ⟨h1, h2, h3⟩ := sub_pos_of_mem hA hB (hX (Finset.mem_filter.1 hp).1)
  · exact mul_nonneg (hw p (Finset.mem_filter.1 hp).1) (div_pos (neg_pos.2 h2) h3).le
  · exact mul_nonneg (hw p (Finset.mem_filter.1 hp).1) (div_pos h1 h3).le

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Positive weights give positive vertex weights on the coordinates. -/
theorem vertexWeight_pos (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hX : X ⊆ grid A q) (hw : ∀ p ∈ X, 0 < w p) :
    ∀ v ∈ coords X, 0 < vertexWeight h X w v := by
  intro v hv
  have t1 : ∀ p ∈ X, 0 < w p * (-h p.2 / (h p.1 - h p.2)) := fun p hp ↦ by
    obtain ⟨-, h2, h3⟩ := sub_pos_of_mem hA hB (hX hp)
    exact mul_pos (hw p hp) (div_pos (neg_pos.2 h2) h3)
  have t2 : ∀ p ∈ X, 0 < w p * (h p.1 / (h p.1 - h p.2)) := fun p hp ↦ by
    obtain ⟨h1, -, h3⟩ := sub_pos_of_mem hA hB (hX hp)
    exact mul_pos (hw p hp) (div_pos h1 h3)
  rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  · exact add_pos_of_pos_of_nonneg (Finset.sum_pos (fun r hr ↦ t1 r (Finset.mem_filter.1 hr).1)
      ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩)
      (Finset.sum_nonneg fun r hr ↦ (t2 r (Finset.mem_filter.1 hr).1).le)
  · exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun r hr ↦ (t1 r (Finset.mem_filter.1 hr).1).le) (Finset.sum_pos
      (fun r hr ↦ t2 r (Finset.mem_filter.1 hr).1) ⟨p, Finset.mem_filter.2 ⟨hp, rfl⟩⟩)

/-- A positive combination of cut points lies in the open face on their coordinates. -/
theorem mem_openFace_coords (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hX : X ⊆ grid A q) (hw : ∀ p ∈ X, 0 < w p) (hw₁ : ∑ p ∈ X, w p = 1) :
    ∑ p ∈ X, w p • cutPoint h p ∈ openFace (coords X) := by
  have hsub : coords X ⊆ q := fun v hv ↦ by
    rcases Finset.mem_union.1 hv with hv | hv <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    exacts [(mem_grid.1 (hX hp)).1.1, (mem_grid.1 (hX hp)).2.1]
  have hX' : X ⊆ grid A (coords X) := fun p hp ↦ mem_grid.2
    ⟨⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp), (mem_grid.1 (hX hp)).1.2⟩,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp), (mem_grid.1 (hX hp)).2.2⟩
  have hB' : ∀ b ∈ coords X, b ∉ A → h b < 0 := fun b hb ↦ hB b (hsub hb)
  obtain ⟨hsum, htot⟩ := sum_smul_cutPoint hA hB' hX' w
  exact ⟨vertexWeight h X w, vertexWeight_pos hA hB' hX' hw, htot.trans hw₁, hsum.symm⟩

/-- The coordinates of a combination of cut points. -/
theorem bary_sum_cutPoint (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hq : q ∈ K.faces) (hX : X ⊆ grid A q) (hw : ∀ p ∈ X, 0 ≤ w p) (hw₁ : ∑ p ∈ X, w p = 1)
    (v : E) : bary K v (∑ p ∈ X, w p • cutPoint h p) = vertexWeight h X w v := by
  obtain ⟨hsum, htot⟩ := sum_smul_cutPoint hA hB hX w
  have hnn := vertexWeight_nonneg hA hB hX hw
  rw [hsum, bary_eq hq (fun v _ ↦ hnn v) (htot.trans hw₁)]
  split_ifs with hv
  · rfl
  · rw [vertexWeight, Finset.filter_eq_empty_iff.2, Finset.filter_eq_empty_iff.2,
      Finset.sum_empty, Finset.sum_empty, add_zero]
    · exact fun p hp he ↦ hv (he ▸ (mem_grid.1 (hX hp)).2.1)
    · exact fun p hp he ↦ hv (he ▸ (mem_grid.1 (hX hp)).1.1)

/-- The cut points of one triangle of the frontier are affinely independent. -/
theorem affineIndependent_cutPoint (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hq : q ∈ K.faces) (hY : Y ∈ cells A q) :
    AffineIndependent ℝ fun p : Y ↦ cutPoint h p := by
  classical
  have hsub := (mem_cells hY).1
  rw [affineIndependent_iff]
  intro t d hd hsum p hp
  let w : E × E → ℝ := fun r ↦ if hr : r ∈ Y then (if
    (⟨r, hr⟩ : Y) ∈ t then d ⟨r, hr⟩ else 0) else 0
  have key : ∑ r ∈ Y, w r • cutPoint h r = ∑ r ∈ t, d r • cutPoint h r ∧
      ∑ r ∈ Y, w r = ∑ r ∈ t, d r := by
    constructor <;>
    · rw [← Finset.sum_coe_sort Y, ← Finset.sum_subset (Finset.subset_univ t)]
      · exact Finset.sum_congr rfl fun r hr ↦ by simp [w, r.2, hr]
      · intro r _ hr
        simp [w, hr]
  obtain ⟨hv, htot⟩ := sum_smul_cutPoint hA hB hsub w
  have h1 : ∑ r ∈ Y, w r = 0 := key.2.trans hd
  have h0 : ∀ v ∈ q, vertexWeight h Y w v = 0 :=
    weights_unique (K.indep hq) (w' := fun _ ↦ 0) (by simpa [h1] using htot)
      (by rw [← hv, key.1]; simpa using hsum)
  have hzero : ∀ v, vertexWeight h Y w v = 0 := fun v ↦ by
    by_cases hvq : v ∈ q
    · exact h0 v hvq
    · rw [vertexWeight, Finset.filter_eq_empty_iff.2, Finset.filter_eq_empty_iff.2,
        Finset.sum_empty, Finset.sum_empty, add_zero]
      · exact fun p hp he ↦ hvq (he ▸ (mem_grid.1 (hsub hp)).2.1)
      · exact fun p hp he ↦ hvq (he ▸ (mem_grid.1 (hsub hp)).1.1)
  have hmono : IsMonotone Y := (Finset.mem_filter.1 hY).2
  obtain ⟨hrow, hcol⟩ := vertexWeight_mul (h := h) hsub w
  have hz := eq_zero_of_marginals hmono hmono
    (d := fun r ↦ w r * (h r.1 * -h r.2 / (h r.1 - h r.2)))
    (fun r hr _ ↦ by simpa using hr) (fun r hr _ ↦ by simpa using hr)
    (fun x ↦ by rw [Finset.union_idempotent, hrow]; simp [hzero])
    (fun y ↦ by rw [Finset.union_idempotent, hcol]; simp [hzero])
    p.1 (by simp [p.2])
  obtain ⟨g1, g2, g3⟩ := sub_pos_of_mem hA hB (hsub p.2)
  have hne : h p.1.1 * -h p.1.2 / (h p.1.1 - h p.1.2) ≠ 0 :=
    (div_pos (mul_pos g1 (neg_pos.2 g2)) g3).ne'
  simpa [w, p.2, hp] using (mul_eq_zero.1 hz).resolve_right hne

/-- A point of a realised cell is a non-negative combination of its cut points. -/
theorem exists_cutPoint_weights (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hq : q ∈ K.faces) (hY : Y ∈ cells A q) (hX : X ⊆ Y) {z : E}
    (hz : z ∈ convexHull ℝ (cutPoint h '' X)) :
    ∃ w : E × E → ℝ, (∀ p ∈ X, 0 ≤ w p) ∧ ∑ p ∈ X, w p = 1 ∧ ∑ p ∈ X, w p • cutPoint h p = z := by
  classical
  have hinj : InjOn (cutPoint h) (X : Set (E × E)) := fun a ha b hb hab ↦
    congrArg Subtype.val
      ((affineIndependent_cutPoint hA hB hq hY).injective (a₁ := ⟨a, hX ha⟩) (a₂ := ⟨b, hX hb⟩) hab)
  rw [← Finset.coe_image] at hz
  obtain ⟨u, hu, hu₁, huz⟩ := Finset.mem_convexHull'.1 hz
  rw [Finset.sum_image hinj] at hu₁ huz
  exact ⟨fun p ↦ u (cutPoint h p), fun p hp ↦ hu _ (Finset.mem_image_of_mem _ hp), hu₁, huz⟩

/-- Realised triangles of the frontier meet in common faces. -/
theorem cutPoint_inter {Q : Finset (Finset E)} (hA : ∀ a ∈ A, 0 < h a)
    (hB : ∀ q ∈ Q, ∀ b ∈ q, b ∉ A → h b < 0) (hQ : ∀ q ∈ Q, q ∈ K.faces)
    (hY : Y ∈ frontier Q A) (hY' : Y' ∈ frontier Q A) :
    convexHull ℝ (cutPoint h '' Y) ∩ convexHull ℝ (cutPoint h '' Y') ⊆
      convexHull ℝ (cutPoint h '' ↑(Y ∩ Y')) := by
  classical
  rintro z ⟨hz, hz'⟩
  obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
  obtain ⟨q', hq', hYq'⟩ := mem_frontier.1 hY'
  obtain ⟨w, hw, hw₁, hwz⟩ := exists_cutPoint_weights hA (hB q hq) (hQ q hq) hYq subset_rfl hz
  obtain ⟨w', hw', hw₁', hwz'⟩ := exists_cutPoint_weights hA (hB q' hq')
    (hQ q' hq') hYq' subset_rfl hz'
  have hsub := (mem_cells hYq).1
  have hsub' := (mem_cells hYq').1
  have hbeq : ∀ v, vertexWeight h Y w v = vertexWeight h Y' w' v := fun v ↦ by
    rw [← bary_sum_cutPoint hA (hB q hq) (hQ q hq) hsub hw hw₁ v,
      ← bary_sum_cutPoint hA (hB q' hq') (hQ q' hq') hsub' hw' hw₁' v, hwz, hwz']
  let c : E × E → ℝ := fun r ↦ h r.1 * -h r.2 / (h r.1 - h r.2)
  let d : E × E → ℝ := fun r ↦
    (if r ∈ Y then w r * c r else 0) - if r ∈ Y' then w' r * c r else 0
  have hc : ∀ r ∈ Y, 0 < c r := fun r hr ↦ by
    obtain ⟨g1, g2, g3⟩ := sub_pos_of_mem hA (hB q hq) (hsub hr)
    exact div_pos (mul_pos g1 (neg_pos.2 g2)) g3
  have hc' : ∀ r ∈ Y', 0 < c r := fun r hr ↦ by
    obtain ⟨g1, g2, g3⟩ := sub_pos_of_mem hA (hB q' hq') (hsub' hr)
    exact div_pos (mul_pos g1 (neg_pos.2 g2)) g3
  have hd := eq_zero_of_marginals (X := Y) (X' := Y') (Finset.mem_filter.1 hYq).2
    (Finset.mem_filter.1 hYq').2 (d := d) ?_ ?_ ?_ ?_
  · have hout : ∀ r ∈ Y, r ∉ Y' → w r = 0 := fun r hr hr' ↦ by
      have := hd r (Finset.mem_union_left _ hr)
      simpa [d, hr, hr', (hc r hr).ne'] using this
    rw [← Finset.coe_image]
    rw [← hwz, ← Finset.sum_subset (Finset.inter_subset_left (s₂ := Y')) fun r hr hr' ↦ by
      rw [hout r hr fun h' ↦ hr' (Finset.mem_inter.2 ⟨hr, h'⟩), zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun r hr ↦ hw r (Finset.mem_inter.1 hr).1) ?_
      fun r hr ↦ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hr))
    rw [← hw₁]
    exact Finset.sum_subset Finset.inter_subset_left fun r hr hr' ↦
      hout r hr fun h' ↦ hr' (Finset.mem_inter.2 ⟨hr, h'⟩)
  · intro r hr hpos
    by_contra hn
    simp only [d, hn, if_false, zero_sub, neg_pos] at hpos
    split_ifs at hpos with h'
    · nlinarith [hw' r h', hc' r h']
    · exact lt_irrefl _ hpos
  · intro r hr hneg
    by_contra hn
    simp only [d, hn, if_false, sub_zero] at hneg
    split_ifs at hneg with h'
    · nlinarith [hw r h', hc r h']
    · exact lt_irrefl _ hneg
  all_goals
    intro v
    simp only [d, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_filter]
  · rw [show (Y ∪ Y').filter (fun r ↦ r.1 = v ∧ r ∈ Y) = Y.filter (·.1 = v) by ext r; simp; tauto,
      show (Y ∪ Y').filter (fun r ↦ r.1 = v ∧ r ∈ Y') = Y'.filter (·.1 = v) by ext r; simp; tauto,
      (vertexWeight_mul hsub w).1, (vertexWeight_mul hsub' w').1, hbeq, sub_self]
  · rw [show (Y ∪ Y').filter (fun r ↦ r.2 = v ∧ r ∈ Y) = Y.filter (·.2 = v) by ext r; simp; tauto,
      show (Y ∪ Y').filter (fun r ↦ r.2 = v ∧ r ∈ Y') = Y'.filter (·.2 = v) by ext r; simp; tauto,
      (vertexWeight_mul hsub w).2, (vertexWeight_mul hsub' w').2, hbeq, sub_self]

/-- The map with the given vertex values vanishes on a realised cell. -/
theorem vertexMap_eq_zero_of_mem (hA : ∀ a ∈ A, 0 < h a) (hB : ∀ b ∈ q, b ∉ A → h b < 0)
    (hq : q ∈ K.faces) (hY : Y ∈ cells A q) {z : E} (hz : z ∈ convexHull ℝ (cutPoint h '' Y)) :
    z ∈ K.space ∧ vertexMap K h z = 0 := by
  classical
  obtain ⟨w, hw, hw₁, rfl⟩ := exists_cutPoint_weights hA hB hq hY subset_rfl hz
  have hsub := (mem_cells hY).1
  obtain ⟨hsum, htot⟩ := sum_smul_cutPoint hA hB hsub w
  have hb := bary_sum_cutPoint hA hB hq hsub hw hw₁
  have hmem : ∑ p ∈ Y, w p • cutPoint h p ∈ convexHull ℝ (q : Set E) := by
    rw [hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ ↦ vertexWeight_nonneg hA hB hsub hw v)
      (htot.trans hw₁) fun v hv ↦ subset_convexHull ℝ _ hv
  refine ⟨K.convexHull_subset_space hq hmem, ?_⟩
  obtain ⟨hrow, hcol⟩ := vertexWeight_mul (h := h) hsub w
  rw [vertexMap_eq_sum hq hmem]
  simp only [hb, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not q (· ∈ A),
    Finset.sum_congr rfl fun v hv ↦ (if_pos (Finset.mem_filter.1 hv).2).symm.trans (hrow v).symm,
    Finset.sum_congr rfl (s₁ := q.filter fun v ↦ ¬ v ∈ A)
      (g := fun v ↦ -∑ p ∈ Y.filter (·.2 = v), w p * (h p.1 * -h p.2 / (h p.1 - h p.2)))
      fun v hv ↦ by rw [hcol, if_neg (Finset.mem_filter.1 hv).2]; ring,
    Finset.sum_neg_distrib, Finset.sum_fiberwise_of_maps_to, Finset.sum_fiberwise_of_maps_to,
    add_neg_cancel]
  · exact fun p hp ↦ Finset.mem_filter.2 ⟨(mem_grid.1 (hsub hp)).2.1, (mem_grid.1 (hsub hp)).2.2⟩
  · exact fun p hp ↦ Finset.mem_filter.2 ⟨(mem_grid.1 (hsub hp)).1.1, (mem_grid.1 (hsub hp)).1.2⟩

/-- Every zero of the map with the given vertex values lies in a realised cell. -/
theorem exists_cell_of_eq_zero {Q : Finset (Finset E)} (h4 : ∀ q ∈ Q, q.card = 4)
    (hpure : ∀ s ∈ K.faces, ∃ q ∈ Q, s ⊆ q) (hA : ∀ a ∈ A, 0 < h a)
    (hB : ∀ q ∈ Q, ∀ b ∈ q, b ∉ A → h b < 0) {z : E} (hz : z ∈ K.space)
    (h0 : vertexMap K h z = 0) : ∃ Y ∈ frontier Q A, z ∈ convexHull ℝ (cutPoint h '' Y) := by
  classical
  obtain ⟨s, hs, hzs⟩ := exists_face_mem_openFace K hz
  have hzs' := openFace_subset_convexHull s hzs
  obtain ⟨hnn, -, h1, hzsum⟩ := bary_spec hs hzs'
  obtain ⟨q, hq, hsq⟩ := hpure s hs
  rw [vertexMap_eq_sum hs hzs', ← Finset.sum_filter_add_sum_filter_not s (· ∈ A)] at h0
  simp only [smul_eq_mul] at h0
  have hP : s.filter (· ∈ A) = s ∩ A := by ext; simp
  have hM : s.filter (fun v ↦ ¬ v ∈ A) = s \ A := by ext; simp
  rw [hP, hM] at h0
  obtain ⟨m, hm, hmono, hrow, hcol⟩ := exists_monotone_coupling (s ∩ A) (s \ A)
    (fun x ↦ bary K x z * h x) (fun y ↦ bary K y z * -h y)
    (fun x hx ↦ mul_nonneg (hnn x) (hA x (Finset.mem_inter.1 hx).2).le)
    (fun y hy ↦ mul_nonneg (hnn y) (neg_nonneg.2
      (hB q hq y (hsq (Finset.mem_sdiff.1 hy).1) (Finset.mem_sdiff.1 hy).2).le))
    (by simp only [mul_neg, Finset.sum_neg_distrib]; linarith)
  set X := ((s ∩ A) ×ˢ (s \ A)).filter (m · ≠ 0) with hX
  have hXgrid : X ⊆ grid A s := Finset.filter_subset _ _
  have hB' : ∀ b ∈ s, b ∉ A → h b < 0 := fun b hb ↦ hB q hq b (hsq hb)
  let c : E × E → ℝ := fun r ↦ h r.1 * -h r.2 / (h r.1 - h r.2)
  let w : E × E → ℝ := fun r ↦ m r / c r
  have hcpos : ∀ r ∈ X, 0 < c r := fun r hr ↦ by
    obtain ⟨g1, g2, g3⟩ := sub_pos_of_mem hA hB' (hXgrid hr)
    exact div_pos (mul_pos g1 (neg_pos.2 g2)) g3
  obtain ⟨hvrow, hvcol⟩ := vertexWeight_mul (h := h) hXgrid w
  have hvw : ∀ v ∈ s, vertexWeight h X w v = bary K v z := fun v hv ↦ by
    by_cases hvA : v ∈ A
    · have h' := hvrow v
      rw [if_pos hvA, Finset.sum_congr rfl (g := m)
        fun r hr ↦ div_mul_cancel₀ _ (hcpos r (Finset.mem_filter.1 hr).1).ne'] at h'
      have hxP : v ∈ s ∩ A := Finset.mem_inter.2 ⟨hv, hvA⟩
      have : ∑ r ∈ X.filter (·.1 = v), m r = bary K v z * h v := by
        rw [← hrow v hxP, hX, Finset.filter_comm, Finset.sum_filter_ne_zero, Finset.sum_filter,
          Finset.sum_product, Finset.sum_eq_single v (fun b _ hb ↦ by simp [hb])
          (fun hn ↦ absurd hxP hn)]
        simp
      exact mul_right_cancel₀ (hA v hvA).ne' (h'.symm.trans this)
    · have h' := hvcol v
      rw [if_neg hvA, Finset.sum_congr rfl (g := m)
        fun r hr ↦ div_mul_cancel₀ _ (hcpos r (Finset.mem_filter.1 hr).1).ne'] at h'
      have hyM : v ∈ s \ A := Finset.mem_sdiff.2 ⟨hv, hvA⟩
      have : ∑ r ∈ X.filter (·.2 = v), m r = bary K v z * -h v := by
        rw [← hcol v hyM, hX, Finset.filter_comm, Finset.sum_filter_ne_zero, Finset.sum_filter,
          Finset.sum_product_right, Finset.sum_eq_single v (fun b _ hb ↦ by simp [hb])
          (fun hn ↦ absurd hyM hn)]
        simp
      exact mul_right_cancel₀ (neg_pos.2 (hB' v hv hvA)).ne' (h'.symm.trans this)
  obtain ⟨hsum, htot⟩ := sum_smul_cutPoint hA hB' hXgrid w
  rw [Finset.sum_congr rfl (s₁ := s) (g := fun v ↦ bary K v z • v) fun v hv ↦ by rw [hvw v hv],
    hzsum] at hsum
  rw [Finset.sum_congr rfl fun v hv ↦ hvw v hv, h1] at htot
  have hne : X.Nonempty := Finset.nonempty_of_sum_ne_zero (htot ▸ one_ne_zero : ∑ r ∈ X, w r ≠ 0)
  obtain ⟨Y, hY, hXY⟩ := exists_cell_superset (h4 q hq)
    (Finset.nonempty_product.1 (hne.mono (hXgrid.trans (grid_mono hsq))))
    (hXgrid.trans (grid_mono hsq)) hmono
  refine ⟨Y, mem_frontier.2 ⟨q, hq, hY⟩, ?_⟩
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun r hr ↦ div_nonneg (hm r) (hcpos r hr).le) htot.symm
    fun r hr ↦ subset_convexHull ℝ _ ⟨r, hXY hr, rfl⟩

end Canon
