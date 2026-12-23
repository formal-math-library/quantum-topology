import Canon.Other.Proofs.Lemmas.Knot.Polygon.KnotType
import Mathlib.Analysis.Convex.Segment

/-!
# Refining embedded polygons

A refinement of a polygon has vertices on it, in the same cyclic order, so that it covers the same
points and each of its edges lies in an edge of the old one. Vertices are added one at a time
inside edges, and an injective map that is affine on the edges carries refinements to refinements.
-/

noncomputable section

open Set

namespace Canon.Polygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m n k : ℕ} {p q r : ℕ → E}

/-- The points of a polygon. -/
def pointSet (m : ℕ) (p : ℕ → E) : Set E := ⋃ i ∈ Iio m, segment ℝ (p i) (p (i + 1))

/-- An embedded polygon `q` that covers the points of `p`, each edge inside an edge of `p`. -/
structure IsRefinement (m : ℕ) (p : ℕ → E) (n : ℕ) (q : ℕ → E) : Prop where
  isEmbedded : IsEmbedded n q
  exists_edge : ∀ i < n, ∃ j < m, segment ℝ (q i) (q (i + 1)) ⊆ segment ℝ (p j) (p (j + 1))
  pointSet_eq : pointSet n q = pointSet m p

/-- An embedded polygon refines itself. -/
theorem IsEmbedded.isRefinement (h : IsEmbedded m p) : IsRefinement m p m p :=
  ⟨h, fun i hi => ⟨i, hi, subset_rfl⟩, rfl⟩

/-- A refinement of a refinement is a refinement. -/
theorem IsRefinement.trans (h : IsRefinement m p n q) (h' : IsRefinement n q k r) :
    IsRefinement m p k r := by
  refine ⟨h'.isEmbedded, fun i hi => ?_, h'.pointSet_eq.trans h.pointSet_eq⟩
  obtain ⟨j, hj, hij⟩ := h'.exists_edge i hi
  obtain ⟨l, hl, hjl⟩ := h.exists_edge j hj
  exact ⟨l, hl, hij.trans hjl⟩

/-- A map that is affine on each edge and injective on the polygon keeps it embedded. -/
theorem IsEmbedded.comp (h : IsEmbedded m p) {f : E → E}
    (haff : ∀ i < m, ∀ a ∈ Icc (0 : ℝ) 1,
      f (p i + a • (p (i + 1) - p i)) = f (p i) + a • (f (p (i + 1)) - f (p i)))
    (hinj : InjOn f (pointSet m p)) : IsEmbedded m (f ∘ p) := by
  refine ⟨h.pos, congrArg f h.closed, fun i hi j hj a ha b hb e => ?_⟩
  refine h.injective i hi j hj a ha b hb (hinj ?_ ?_ ?_)
  · exact mem_biUnion (mem_Iio.2 hi) (segment_eq_image' ℝ (p i) (p (i + 1)) ▸
      mem_image_of_mem _ (Ico_subset_Icc_self ha))
  · exact mem_biUnion (mem_Iio.2 hj) (segment_eq_image' ℝ (p j) (p (j + 1)) ▸
      mem_image_of_mem _ (Ico_subset_Icc_self hb))
  · rw [haff i hi a (Ico_subset_Icc_self ha), haff j hj b (Ico_subset_Icc_self hb)]
    exact e

/-- An embedded polygon has at least three edges. -/
theorem IsEmbedded.three_le (h : IsEmbedded m p) : 3 ≤ m := by
  by_contra hm
  have := h.pos
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · exact h.edge_ne_zero one_pos (by simp [h.closed])
  · exact h.edge_ne_neg_smul (i := 0) (j := 1) two_pos one_lt_two rfl one_pos
      (by simp [h.closed])

/-- An edge of an embedded polygon is known by its pair of ends. -/
theorem IsEmbedded.injOn_pair (h : IsEmbedded m p) :
    InjOn (fun i => ({p i, p (i + 1)} : Set E)) (Iio m) := fun j hj i hi e => by
  rcases pair_eq_pair_iff.1 e with ⟨e1, -⟩ | ⟨e1, e2⟩
  · exact (h.injective j hj i hi 0 ⟨le_rfl, one_pos⟩ 0 ⟨le_rfl, one_pos⟩ (by simpa using e1)).1
  · exact (h.injective j hj i hi (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2)
      ⟨by norm_num, by norm_num⟩ (by rw [e1, e2]; module)).1

/-- The image of the points is the point set of the image when the map is affine on each edge. -/
theorem pointSet_comp {f : E → E}
    (haff : ∀ i < m, ∀ a ∈ Icc (0 : ℝ) 1,
      f (p i + a • (p (i + 1) - p i)) = f (p i) + a • (f (p (i + 1)) - f (p i))) :
    pointSet m (f ∘ p) = f '' pointSet m p := by
  simp only [pointSet, image_iUnion₂]
  refine iUnion₂_congr fun i hi => ?_
  rw [segment_eq_image', segment_eq_image', image_image]
  exact image_congr fun a ha => (haff i hi a ha).symm

/-- The pairs of ends of the edges of a closed polygon do not change when it is renumbered. -/
theorem image_pair_rotate (hm : 0 < m) (hp : p m = p 0) (l : ℕ) :
    (fun i => ({rotate m l p i, rotate m l p (i + 1)} : Set E)) '' Iio m =
      (fun i => ({p i, p (i + 1)} : Set E)) '' Iio m := by
  have key : ∀ i, rotate m l p i = p ((i + l) % m) ∧
      rotate m l p (i + 1) = p ((i + l) % m + 1) := fun i => ⟨rfl, by
    rw [← closed_mod hp (show (i + l) % m + 1 ≤ m from Nat.mod_lt _ hm), rotate,
      Nat.mod_add_mod, Nat.add_right_comm]⟩
  rw [show (fun i => ({rotate m l p i, rotate m l p (i + 1)} : Set E)) =
    fun i => {p ((i + l) % m), p ((i + l) % m + 1)} from
      funext fun i => by rw [(key i).2, (key i).1]]
  ext e
  simp only [mem_image, mem_Iio]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨(i + l) % m, Nat.mod_lt _ hm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + (m - l % m)) % m, Nat.mod_lt _ hm, ?_⟩
    have : ((i + (m - l % m)) % m + l) % m = i := by
      have h₁ := Nat.div_add_mod l m
      have h₂ := Nat.mod_lt l hm
      rw [Nat.mod_add_mod, show i + (m - l % m) + l = i + m * (l / m + 1) by
        rw [Nat.mul_add, Nat.mul_one]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    rw [this]

/-- A vertex put inside an edge of an embedded polygon gives a refinement, whose edges are the
old ones with that edge cut in two. -/
theorem IsEmbedded.exists_insert_inEdge (h : IsEmbedded m p) {i : ℕ} (hi : i < m) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ q, IsRefinement m p (m + 1) q ∧
      (fun j => ({q j, q (j + 1)} : Set E)) '' Iio (m + 1) =
        (fun j => ({p j, p (j + 1)} : Set E)) '' (Iio m \ {i}) ∪
          {{p i, p i + θ • (p (i + 1) - p i)}, {p i + θ • (p (i + 1) - p i), p (i + 1)}} := by
  have hm := h.pos
  set r := Polygon.rotate m (i + 1) p with hr
  have hrm : r (m - 1) = p i ∧ r m = p (i + 1) := by
    refine ⟨?_, ?_⟩
    · rw [hr, Polygon.rotate, show m - 1 + (i + 1) = i + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    · rw [hr, Polygon.rotate, Nat.add_mod_left, closed_mod h.closed (show i + 1 ≤ m from hi)]
  set c := p i + θ • (p (i + 1) - p i)
  have hc : c = r (m - 1) + θ • (r m - r (m - 1)) := by rw [hrm.1, hrm.2]
  have he := (h.rotate (i + 1)).insertLast_inEdge hθ
  rw [← hr, ← hc] at he
  have hrot := image_pair_rotate hm h.closed (i + 1)
  rw [← hr] at hrot
  -- the edge cut is no other edge
  have hnot : ∀ j < m, j ≠ i → ¬({p j, p (j + 1)} : Set E) = {p i, p (i + 1)} :=
    fun j hj hji e => hji (h.injOn_pair (mem_Iio.2 hj) (mem_Iio.2 hi) e)
  set e' : ℕ → Set E := fun j => {insertLast m r c j, insertLast m r c (j + 1)}
  have hold : ∀ j < m - 1, e' j = {r j, r (j + 1)} := fun j hj => by
    simp [e', insertLast, show j < m by omega, show j + 1 < m by omega]
  have hnew : e' (m - 1) = {p i, c} ∧ e' m = {c, p (i + 1)} := by
    have : r 0 = r m := (h.rotate (i + 1)).closed.symm
    simp [e', insertLast, show m - 1 < m by omega, show m - 1 + 1 = m by omega, hrm, this]
  have himg : e' '' Iio (m + 1) =
      (fun j => ({p j, p (j + 1)} : Set E)) '' (Iio m \ {i}) ∪
        {{p i, c}, {c, p (i + 1)}} := by
    ext e
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain hj' | rfl | rfl : j < m - 1 ∨ j = m - 1 ∨ j = m := by
        have := mem_Iio.1 hj; omega
      · obtain ⟨l, hl, hle⟩ := hrot.le (mem_image_of_mem _ (mem_Iio.2 (show j < m by omega)))
        refine .inl ⟨l, ⟨hl, fun hli : l = i => ?_⟩, hle.trans (hold j hj').symm⟩
        subst hli
        simp only [← hrm.1, ← hrm.2] at hle
        have hre := h.rotate (l + 1)
        rw [← hr] at hre
        rcases pair_eq_pair_iff.1 hle with ⟨e1, -⟩ | ⟨e1, e2⟩
        · have := (hre.injective j (by omega) (m - 1) (by omega) 0 ⟨le_rfl, one_pos⟩ 0
            ⟨le_rfl, one_pos⟩ (by simpa using e1.symm)).1
          omega
        · have := (hre.injective j (by omega) (m - 1) (by omega) (1 / 2)
            ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
            (by rw [Nat.sub_add_cancel hm, e1, e2]; module)).1
          omega
      · exact .inr (.inl hnew.1)
      · exact .inr (.inr hnew.2)
    · rintro (⟨l, ⟨hl, hli⟩, rfl⟩ | rfl | rfl)
      · obtain ⟨j, hj, hje⟩ := hrot.ge ⟨l, hl, rfl⟩
        have hj' : j < m - 1 := by
          rcases Nat.lt_or_ge j (m - 1) with h' | h'
          · exact h'
          · obtain rfl : j = m - 1 := by have := mem_Iio.1 hj; omega
            simp only [Nat.sub_add_cancel hm, hrm.1, hrm.2] at hje
            exact absurd hje.symm (hnot l (mem_Iio.1 hl) hli)
        exact ⟨j, mem_Iio.2 (by omega), (hold j hj').trans hje⟩
      · exact ⟨m - 1, mem_Iio.2 (by omega), hnew.1⟩
      · exact ⟨m, mem_Iio.2 (by omega), hnew.2⟩
  have hsub : segment ℝ (p i) c ⊆ segment ℝ (p i) (p (i + 1)) ∧
      segment ℝ c (p (i + 1)) ⊆ segment ℝ (p i) (p (i + 1)) := by
    have hcm : c ∈ segment ℝ (p i) (p (i + 1)) :=
      segment_eq_image' ℝ (p i) (p (i + 1)) ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hθ)
    exact ⟨(convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hcm,
      (convex_segment _ _).segment_subset hcm (right_mem_segment ℝ _ _)⟩
  have hull : ∀ {a b a' b' : E}, ({a, b} : Set E) = {a', b'} →
      segment ℝ a b = segment ℝ a' b' := fun h => by rw [← convexHull_pair, h, convexHull_pair]
  refine ⟨insertLast m r c, ⟨he, fun j hj => ?_, subset_antisymm ?_ ?_⟩, himg⟩
  · rcases himg.le ⟨j, hj, rfl⟩ with ⟨l, ⟨hl, -⟩, hle⟩ | hje | hje
    · exact ⟨l, hl, (hull hle.symm).subset⟩
    · exact ⟨i, hi, (hull hje).subset.trans hsub.1⟩
    · exact ⟨i, hi, (hull hje).subset.trans hsub.2⟩
  · refine iUnion₂_subset fun j hj => ?_
    rcases himg.le ⟨j, hj, rfl⟩ with ⟨l, ⟨hl, -⟩, hle⟩ | hje | hje
    · exact (hull hle.symm).subset.trans
        (subset_biUnion_of_mem (u := fun l => segment ℝ (p l) (p (l + 1))) hl)
    · exact ((hull hje).subset.trans hsub.1).trans
        (subset_biUnion_of_mem (u := fun l => segment ℝ (p l) (p (l + 1))) (mem_Iio.2 hi))
    · exact ((hull hje).subset.trans hsub.2).trans
        (subset_biUnion_of_mem (u := fun l => segment ℝ (p l) (p (l + 1))) (mem_Iio.2 hi))
  · refine iUnion₂_subset fun l hl => ?_
    rcases eq_or_ne l i with rfl | hli
    · obtain ⟨j, hj, hje⟩ := himg.ge (.inr (.inl rfl))
      obtain ⟨j', hj', hje'⟩ := himg.ge (.inr (.inr rfl))
      intro z hz
      rw [segment_eq_image'] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      rcases le_total a θ with hle | hle
      · refine mem_biUnion hj (hull hje ▸ ?_)
        rw [segment_eq_image']
        refine ⟨a / θ, ⟨div_nonneg ha.1 hθ.1.le, (div_le_one hθ.1).2 hle⟩, ?_⟩
        simp only [c]
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hθ.1.ne']
      · refine mem_biUnion hj' (hull hje' ▸ ?_)
        rw [segment_eq_image']
        refine ⟨(a - θ) / (1 - θ), ⟨div_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hθ.2.le),
          (div_le_one (sub_pos.2 hθ.2)).2 (by linarith [ha.2])⟩, ?_⟩
        simp only [c]
        rw [show p (l + 1) - (p l + θ • (p (l + 1) - p l)) = (1 - θ) • (p (l + 1) - p l) by module,
          smul_smul, div_mul_cancel₀ _ (sub_pos.2 hθ.2).ne']
        module
    · obtain ⟨j, hj, hje⟩ := himg.ge (.inl ⟨l, ⟨hl, hli⟩, rfl⟩)
      exact (hull hje).superset.trans
        (subset_biUnion_of_mem
          (u := fun l => segment ℝ (insertLast m r c l) (insertLast m r c (l + 1))) hj)

end Canon.Polygon
