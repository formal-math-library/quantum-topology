/-
The piecewise linear Alexander trick in the coordinate triangle.
-/
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Lemmas.SimplicialComplex.PLInverse
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Alexander trick in the coordinate triangle

`TriangleAlexander.Δ` is the triangle of nonnegative points with sum one in `ℝ³`, `centre` its
centre and, for a map `F` that is the identity outside the open triangle, `cone F t` is the map
that equals `F` shrunk by `t` about the centre on the triangle shrunk by `t` and the identity
elsewhere.

* `TriangleAlexander.exists_cover_cone`: if `F` is affine on the faces of a subdivision of the
  triangle, the cylinder over the triangle is covered by finitely many polytopes on each of which
  `(y, t) ↦ cone F t y` is affine.
* `TriangleAlexander.exists_subdivision_cone`: each single map `cone F t` is affine on the faces
  of a subdivision.
* `TriangleAlexander.bijOn_tent`, `TriangleAlexander.exists_subdivision_tent`: the tent map moves
  the centre, fixes the edges, and is a piecewise affine bijection of the triangle.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace TriangleAlexander

/-- The ambient space. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinate triangle. -/
def Δ : Set V := {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

/-- The centre of the triangle. -/
def centre : V := WithLp.toLp 2 fun _ => 1 / 3

/-- The coordinate vector of an index. -/
def vert (k : Fin 3) : V := EuclideanSpace.single k 1

/-- The centre of the triangle has all coordinates `1/3`. -/
theorem centre_apply (k : Fin 3) : centre k = 1 / 3 := rfl

/-- The vertex `k` has coordinate one at `k` and zero elsewhere. -/
theorem vert_apply (k i : Fin 3) : vert k i = if i = k then 1 else 0 := by simp [vert]

/-- The centre lies in the triangle. -/
theorem centre_mem : centre ∈ Δ := ⟨fun k => by norm_num [centre_apply], by simp [centre_apply]⟩

/-- The vertices lie in the triangle. -/
theorem vert_mem (k : Fin 3) : vert k ∈ Δ :=
  ⟨fun i => by rw [vert_apply]; split_ifs <;> norm_num, by simp [vert_apply]⟩

/-- The triangle is convex. -/
theorem convex_Δ : Convex ℝ Δ := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k => ?_, ?_⟩
  · have := mul_nonneg ha (hx.1 k)
    have := mul_nonneg hb (hy.1 k)
    simp; linarith
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]

/-- Each coordinate function on three-space is continuous. -/
theorem continuous_apply' (k : Fin 3) : Continuous fun x : V => x k :=
  (continuous_apply k).comp (PiLp.continuous_ofLp 2 _)

/-- Enlargement by `1 / t` about the centre. -/
def enlarge (t : ℝ) (y : V) : V := centre + t⁻¹ • (y - centre)

/-- Coordinatewise, `enlarge` scales the distance from `1/3` by `t⁻¹`. -/
theorem enlarge_apply (t : ℝ) (y : V) (k : Fin 3) :
    enlarge t y k = 1 / 3 + t⁻¹ * (y k - 1 / 3) := by
  simp [enlarge, centre_apply]

/-- The enlargement as an affine map. -/
def enlargeAff (t : ℝ) : V →ᵃ[ℝ] V :=
  (t⁻¹ • (LinearMap.id : V →ₗ[ℝ] V)).toAffineMap + AffineMap.const ℝ V (centre - t⁻¹ • centre)

/-- The affine map `enlargeAff` is `enlarge`. -/
theorem enlargeAff_apply (t : ℝ) (y : V) : enlargeAff t y = enlarge t y := by
  simp [enlargeAff, enlarge, smul_sub]; abel

/-- Enlarging about the centre keeps the coordinate sum equal to one. -/
theorem sum_enlarge (t : ℝ) {y : V} (hy : ∑ k, y k = 1) : ∑ k, enlarge t y k = 1 := by
  simp only [enlarge_apply, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hy]
  simp

/-- The shrunk copy of `F` on the shrunk triangle, the identity elsewhere. -/
def cone (F : V → V) (t : ℝ) (y : V) : V :=
  if t = 0 then y else centre + t • (F (enlarge t y) - centre)

/-- At time zero the cone of a map is the identity. -/
theorem cone_zero (F : V → V) (y : V) : cone F 0 y = y := if_pos rfl

/-- At time one the cone of a map is the map. -/
theorem cone_one (F : V → V) (y : V) : cone F 1 y = F y := by simp [cone, enlarge]

/-- Enlarging undoes shrinking about the centre by a nonzero factor. -/
theorem enlarge_shrink {t : ℝ} (ht : t ≠ 0) (x : V) :
    enlarge t (centre + t • (x - centre)) = x := by
  simp [enlarge, smul_smul, inv_mul_cancel₀ ht]

/-- Shrinking undoes enlarging about the centre by a nonzero factor. -/
theorem shrink_enlarge {t : ℝ} (ht : t ≠ 0) (y : V) :
    centre + t • (enlarge t y - centre) = y := by
  simp [enlarge, smul_smul, mul_inv_cancel₀ ht]

/-- The cone of a left inverse is a left inverse of the cone, at each time. -/
theorem cone_cone {F G : V → V} (t : ℝ) (h : ∀ x, G (F x) = x) (y : V) :
    cone G t (cone F t y) = y := by
  by_cases ht : t = 0
  · simp [ht, cone_zero]
  · rw [cone, if_neg ht, cone, if_neg ht, enlarge_shrink ht, h, shrink_enlarge ht]

/-- The cone fixes a point whose enlargement the map fixes. -/
theorem cone_eq_self {F : V → V} {t : ℝ} {y : V} (h : F (enlarge t y) = enlarge t y) :
    cone F t y = y := by
  by_cases ht : t = 0
  · simp [ht, cone_zero]
  · rw [cone, if_neg ht, h, shrink_enlarge ht]

/-- A point of the triangle with a small coordinate is not moved. -/
theorem cone_eq_self_of_le {F : V → V} (hF : ∀ x, (∃ k, x k ≤ 0) → F x = x) {t : ℝ}
    (ht : 0 ≤ t) {y : V} {k : Fin 3} (hk : y k ≤ (1 - t) / 3) : cone F t y = y := by
  rcases ht.eq_or_lt with rfl | ht
  · exact cone_zero F y
  refine cone_eq_self (hF _ ⟨k, ?_⟩)
  rw [enlarge_apply]
  have : t⁻¹ * (y k - 1 / 3) ≤ t⁻¹ * (-t / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 ht.le)
  have : t⁻¹ * (-t / 3) = -(1 / 3) := by field_simp
  linarith

/-- A map that is the identity outside the open triangle is not moved at the boundary. -/
theorem cone_eq_self_of_boundary {F : V → V} (hF : ∀ x, (∃ k, x k ≤ 0) → F x = x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {y : V} {k : Fin 3} (hk : y k ≤ 0) : cone F t y = y :=
  cone_eq_self_of_le hF ht.1 (k := k) (le_trans hk (by linarith [ht.2]))

/-- For a map of the triangle that fixes the outside of its interior, every cone maps the triangle
into itself. -/
theorem cone_mem {F : V → V} (hF : ∀ x, (∃ k, x k ≤ 0) → F x = x) (hΔ : ∀ x ∈ Δ, F x ∈ Δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : V} (hy : y ∈ Δ) : cone F t y ∈ Δ := by
  by_cases h0 : t = 0
  · rwa [h0, cone_zero]
  by_cases h : ∀ k, 0 ≤ enlarge t y k
  · rw [cone, if_neg h0]
    exact convex_Δ.add_smul_sub_mem centre_mem (hΔ _ ⟨h, sum_enlarge t hy.2⟩) ht
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rwa [cone_eq_self (hF _ ⟨k, (not_le.1 hk).le⟩)]

section Cover

variable {T : SimplicialComplex ℝ V} {F : V → V}

open scoped Classical in
/-- The cone over a face, at time one, with apex the centre at time zero. -/
def coneCell (s : Finset V) : Finset (V × ℝ) :=
  insert (centre, (0 : ℝ)) (s.image fun v => (v, (1 : ℝ)))

/-- The pyramid over the prism on the edge opposite to `k`, with apex the centre at time zero. -/
def sideCell (k : Fin 3) : Finset (V × ℝ) :=
  insert (centre, (0 : ℝ))
    ((({k + 1, k + 2} : Finset (Fin 3)).image vert) ×ˢ ({0, 1} : Finset ℝ))

open scoped Classical in
/-- The hull of a cone cell consists of the points of the face shrunk by `t` about the centre, at
time `t`. -/
theorem mem_hull_coneCell {s : Finset V} (hs : s.Nonempty) {p : V × ℝ} :
    p ∈ convexHull ℝ (coneCell s : Set (V × ℝ)) ↔
      ∃ x ∈ convexHull ℝ (s : Set V), ∃ t ∈ Icc (0 : ℝ) 1, p = (centre + t • (x - centre), t) := by
  have himg : convexHull ℝ ((fun v => (v, (1 : ℝ))) '' (s : Set V)) =
      convexHull ℝ (s : Set V) ×ˢ ({1} : Set ℝ) := by
    rw [← prod_singleton, convexHull_prod, convexHull_singleton]
  have key : ∀ (x : V) (t : ℝ), (centre + t • (x - centre), t) =
      (1 - t) • ((centre, 0) : V × ℝ) + t • (x, 1) := fun x t =>
    Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst]; module) (by simp)
  rw [coneCell, Finset.coe_insert, Finset.coe_image, convexHull_insert
    ((Finset.coe_nonempty.2 hs).image _), himg]
  constructor
  · intro hp
    simp only [mem_convexJoin, mem_singleton_iff, exists_eq_left, mem_prod] at hp
    obtain ⟨⟨x, u⟩, ⟨hx, hu⟩, a, b, ha, hb, hab, rfl⟩ := hp
    obtain rfl : u = 1 := hu
    refine ⟨x, hx, b, ⟨hb, by linarith⟩, ?_⟩
    rw [key, show 1 - b = a by linarith]
  · rintro ⟨x, hx, t, ht, rfl⟩
    simp only [mem_convexJoin, mem_singleton_iff, exists_eq_left, mem_prod]
    exact ⟨(x, 1), ⟨hx, rfl⟩, 1 - t, t, by linarith [ht.2], ht.1, by ring, (key x t).symm⟩

/-- A point of a side cell lies over the triangle, at a time in `[0, 1]`, with its coordinate `k`
at most `(1 - t)/3`. -/
theorem mem_of_mem_sideCell {k : Fin 3} {p : V × ℝ}
    (hp : p ∈ convexHull ℝ (sideCell k : Set (V × ℝ))) :
    p.1 ∈ Δ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 k ≤ (1 - p.2) / 3 := by
  revert hp p
  refine fun {p} hp => (convexHull_min (t := {p : V × ℝ | p.1 ∈ Δ ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
    p.1 k ≤ (1 - p.2) / 3}) ?_ ?_ hp :)
  · intro q hq
    simp only [sideCell, Finset.coe_insert, Finset.coe_product, Finset.coe_image,
      Finset.coe_singleton, mem_insert_iff, mem_prod, mem_image, mem_singleton_iff] at hq
    obtain rfl | ⟨⟨i, hi, he⟩, ht⟩ := hq
    · exact ⟨centre_mem, ⟨le_rfl, zero_le_one⟩, by simp [centre_apply]⟩
    · obtain ⟨y, t⟩ := q
      obtain rfl : vert i = y := he
      refine ⟨vert_mem i, by rcases ht with h | h <;> simp_all, ?_⟩
      have hki : k ≠ i := by
        rcases hi with rfl | rfl <;> fin_cases k <;> decide
      rw [vert_apply, if_neg hki]
      rcases ht with h | h <;> simp_all
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_Δ hx.1 hy.1 ha hb hab,
      (convex_Icc (0 : ℝ) 1) hx.2.1 hy.2.1 ha hb hab, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hx.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2.2 hb
    simp
    linarith

/-- A point whose least coordinate is the `k`th and at most `(1 - t)/3` lies in the side cell of
`k` at time `t`. -/
theorem mem_sideCell {k : Fin 3} {y : V} {t : ℝ} (hy : y ∈ Δ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ j, y k ≤ y j) (hk : y k ≤ (1 - t) / 3) :
    (y, t) ∈ convexHull ℝ (sideCell k : Set (V × ℝ)) := by
  have hc : ((centre, (0 : ℝ)) : V × ℝ) ∈ convexHull ℝ (sideCell k : Set (V × ℝ)) :=
    subset_convexHull ℝ _ (by simp [sideCell])
  obtain ⟨hy0, hy1⟩ := hy
  rw [Fin.sum_univ_three] at hy1
  set α := 3 * y k with hα
  have hα0 : 0 ≤ α := by linarith [hy0 k]
  have hα1 : α ≤ 1 := by linarith [hmin 0, hmin 1, hmin 2]
  rcases hα1.eq_or_lt with h | h
  · have hy' : y = centre := by
      ext j
      rw [centre_apply]
      have := hmin 0; have := hmin 1; have := hmin 2
      fin_cases k <;> fin_cases j <;> simp at * <;> linarith
    have ht' : t = 0 := le_antisymm (by linarith) ht.1
    rwa [hy', ht']
  set u := t / (1 - α) with hu
  have hpos : (0 : ℝ) < 1 - α := by linarith
  have hu0 : 0 ≤ u := div_nonneg ht.1 hpos.le
  have hu1 : u ≤ 1 := (div_le_one hpos).2 (by linarith)
  set y' : V := (1 - α)⁻¹ • (y - α • centre) with hy'
  have hy'k : y' k = 0 := by simp [hy', centre_apply, hα]; right; ring
  have hy'0 : ∀ j, 0 ≤ y' j := fun j => by
    have := hmin j
    simp only [hy', PiLp.smul_apply, PiLp.sub_apply, centre_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hpos.le) (by linarith)
  have hy'1 : y' 0 + y' 1 + y' 2 = 1 := by
    simp only [hy', PiLp.smul_apply, PiLp.sub_apply, centre_apply, smul_eq_mul]
    field_simp
    linarith
  have hside : (y', u) ∈ convexHull ℝ (sideCell k : Set (V × ℝ)) := by
    refine convexHull_mono (s := ((({k + 1, k + 2} : Finset (Fin 3)).image vert : Set V) ×ˢ
      ({0, 1} : Set ℝ))) (by simp [sideCell]) ?_
    rw [convexHull_prod, convexHull_pair, segment_eq_Icc (zero_le_one (α := ℝ))]
    refine ⟨?_, hu0, hu1⟩
    rw [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair]
    refine ⟨y' (k + 1), y' (k + 2), hy'0 _, hy'0 _, ?_, ?_⟩
    · fin_cases k <;> simp at * <;> linarith
    · ext j
      fin_cases k <;> fin_cases j <;> simp [vert_apply] at * <;> linarith
  have := (convex_convexHull ℝ _) hc hside hα0 hpos.le (by ring)
  convert this using 1
  refine Prod.ext ?_ (by simp [hu]; field_simp)
  simp [hy', smul_smul, mul_inv_cancel₀ hpos.ne']

open scoped Classical in
/-- The cylinder over the triangle is covered by polytopes on which the Alexander isotopy is
affine. -/
theorem exists_cover_cone (hT : T.faces.Finite) (hTΔ : T.space = Δ)
    (hF : ∀ x, (∃ k, x k ≤ 0) → F x = x)
    (hg : ∀ s ∈ T.faces, ∃ g : V →ᵃ[ℝ] V, ∀ x ∈ convexHull ℝ (s : Set V), F x = g x) :
    ∃ S : Finset (Finset (V × ℝ)),
      (⋃ p ∈ S, convexHull ℝ (p : Set (V × ℝ))) = Δ ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ p ∈ S, ∃ g : V × ℝ →ᵃ[ℝ] V, ∀ q ∈ convexHull ℝ (p : Set (V × ℝ)),
        cone F q.2 q.1 = g q := by
  refine ⟨hT.toFinset.image coneCell ∪ Finset.univ.image sideCell, ?_, fun p hp => ?_⟩
  · refine subset_antisymm (iUnion₂_subset fun p hp => ?_) ?_
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      · intro q hq
        obtain ⟨x, hx, t, ht, rfl⟩ :=
          (mem_hull_coneCell (T.nonempty_of_mem_faces (hT.mem_toFinset.1 ha))).1 hq
        exact ⟨convex_Δ.add_smul_sub_mem centre_mem
          (hTΔ ▸ T.convexHull_subset_space (hT.mem_toFinset.1 ha) hx) ht, ht⟩
      · exact fun q hq => ⟨(mem_of_mem_sideCell hq).1, (mem_of_mem_sideCell hq).2.1⟩
    · rintro ⟨y, t⟩ ⟨hy, ht⟩
      by_cases h : ∀ k, (1 - t) / 3 ≤ y k
      · have hy1 : y 0 + y 1 + y 2 = 1 := by rw [← hy.2, Fin.sum_univ_three]
        obtain ⟨x, hx, hxy⟩ : ∃ x ∈ Δ, (y, t) = (centre + t • (x - centre), t) := by
          rcases ht.1.eq_or_lt with h0 | h0
          · refine ⟨centre, centre_mem, ?_⟩
            have hyc : y = centre := by
              ext j
              simp only at h0
              have := h 0; have := h 1; have := h 2
              rw [centre_apply]
              fin_cases j <;> simp <;> linarith
            simp [hyc]
          · refine ⟨enlarge t y, ⟨fun k => ?_, sum_enlarge t hy.2⟩,
              by rw [shrink_enlarge h0.ne']⟩
            rw [enlarge_apply]
            have : t⁻¹ * (-t / 3) ≤ t⁻¹ * (y k - 1 / 3) :=
              mul_le_mul_of_nonneg_left (by linarith [h k]) (inv_nonneg.2 h0.le)
            have : t⁻¹ * (-t / 3) = -(1 / 3) := by field_simp
            linarith
        obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hTΔ.symm ▸ hx)
        exact mem_biUnion (x := coneCell s)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hs)))
          ((mem_hull_coneCell (T.nonempty_of_mem_faces hs)).2 ⟨x, hxs, t, ht, hxy⟩)
      · obtain ⟨k₀, hk₀⟩ := not_forall.1 h
        obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun j => y j) ⟨0, by simp⟩
        exact mem_biUnion (x := sideCell k)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
          (mem_sideCell hy ht (fun j => hk j (Finset.mem_univ j))
            ((hk k₀ (Finset.mem_univ k₀)).trans (not_le.1 hk₀).le))
  · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    · obtain ⟨g, hg⟩ := hg a (hT.mem_toFinset.1 ha)
      let L : V × ℝ →ᵃ[ℝ] V := (g.linear.comp (LinearMap.fst ℝ V ℝ -
          (LinearMap.toSpanSingleton ℝ V centre).comp (LinearMap.id (R := ℝ) (M := ℝ)
            |>.comp ((0 : V × ℝ →ₗ[ℝ] ℝ) - LinearMap.snd ℝ V ℝ))) +
          (LinearMap.toSpanSingleton ℝ V (g 0 - centre)).comp (LinearMap.snd ℝ V ℝ)).toAffineMap +
        AffineMap.const ℝ (V × ℝ) (centre - g.linear centre)
      refine ⟨L, fun q hq => ?_⟩
      obtain ⟨x, hx, t, ht, rfl⟩ :=
        (mem_hull_coneCell (T.nonempty_of_mem_faces (hT.mem_toFinset.1 ha))).1 hq
      have hL : L (centre + t • (x - centre), t) = centre + t • (g x - centre) := by
        rw [g.decomp]
        simp [L]
        module
      rw [hL]
      by_cases h0 : t = 0
      · simp [h0, cone_zero]
      · rw [cone, if_neg h0, enlarge_shrink h0, hg x hx]
    · refine ⟨(LinearMap.fst ℝ V ℝ).toAffineMap, fun q hq => ?_⟩
      obtain ⟨-, ht, hk⟩ := mem_of_mem_sideCell hq
      exact cone_eq_self_of_le hF ht.1 hk

/-- The Alexander isotopy is continuous on the cylinder. -/
theorem continuousOn_cone (hT : T.faces.Finite) (hTΔ : T.space = Δ)
    (hF : ∀ x, (∃ k, x k ≤ 0) → F x = x)
    (hg : ∀ s ∈ T.faces, ∃ g : V →ᵃ[ℝ] V, ∀ x ∈ convexHull ℝ (s : Set V), F x = g x) :
    ContinuousOn (fun q : V × ℝ => cone F q.2 q.1) (Δ ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨S, hS, ha⟩ := exists_cover_cone hT hTΔ hF hg
  rw [← hS, ← Finset.set_biUnion_coe, biUnion_eq_iUnion]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun p => (Finset.finite_toSet _).isClosed_convexHull ℝ) fun p => ?_
  obtain ⟨g, hg⟩ := ha p.1 p.2
  exact g.continuous_of_finiteDimensional.continuousOn.congr fun q hq => hg q hq

/-- The shrunk map is affine on the faces of a subdivision of the triangle. -/
theorem exists_subdivision_cone (hT : T.faces.Finite) (hTΔ : T.space = Δ)
    (hF : ∀ x, (∃ k, x k ≤ 0) → F x = x)
    (hg : ∀ s ∈ T.faces, ∃ g : V →ᵃ[ℝ] V, ∀ x ∈ convexHull ℝ (s : Set V), F x = g x)
    {K : SimplicialComplex ℝ V} (hK : K.faces.Finite) (hKΔ : K.space = Δ) (t : ℝ) :
    ∃ T' : SimplicialComplex ℝ V, T'.faces.Finite ∧ T'.space = K.space ∧
      ∀ s ∈ T'.faces, ∃ g : V →ᵃ[ℝ] V, ∀ x ∈ convexHull ℝ (s : Set V), cone F t x = g x := by
  classical
  by_cases h0 : t = 0
  · exact ⟨K, hK, rfl, fun s _ => ⟨AffineMap.id ℝ V, fun x _ => by simp [h0, cone_zero]⟩⟩
  let coord : Fin 3 → V →ᵃ[ℝ] ℝ := fun k =>
    ((EuclideanSpace.proj k : V →L[ℝ] ℝ).toLinearMap.toAffineMap).comp (enlargeAff t)
  have hcoord : ∀ k y, coord k y = enlarge t y k := fun k y => by
    simp [coord, enlargeAff_apply]
  obtain ⟨T₁, hT₁, hsp₁, href₁, hsign⟩ :=
    exists_subdivision_sign_of_finite K hK (finite_range coord)
  have hin : ∀ s ∈ T₁.faces, convexHull ℝ (s : Set V) ⊆ Δ := fun s hs =>
    hKΔ ▸ hsp₁ ▸ T₁.convexHull_subset_space hs
  let a : Finset V → V →ᵃ[ℝ] V := fun s =>
    if ∀ x ∈ convexHull ℝ (s : Set V), ∀ k, 0 ≤ enlarge t x k then enlargeAff t
    else AffineMap.const ℝ V centre
  have ha : ∀ s ∈ T₁.faces, a s '' convexHull ℝ (s : Set V) ⊆ T.space := by
    rintro s hs _ ⟨x, hx, rfl⟩
    rw [hTΔ]
    by_cases h : ∀ x ∈ convexHull ℝ (s : Set V), ∀ k, 0 ≤ enlarge t x k
    · simp only [a, if_pos h, enlargeAff_apply]
      exact ⟨h x hx, sum_enlarge t (hin s hs hx).2⟩
    · simp only [a, if_neg h, AffineMap.const_apply]
      exact centre_mem
  obtain ⟨T₂, hT₂, hsp₂, href₂, himage⟩ := exists_subdivision_image_subset T₁ hT₁ T hT a ha
  refine ⟨T₂, hT₂, hsp₂.trans hsp₁, fun σ hσ => ?_⟩
  obtain ⟨s, hs, hσs⟩ := href₂ σ hσ
  obtain ⟨u, hu, hau⟩ := himage σ hσ s hs hσs
  by_cases h : ∀ x ∈ convexHull ℝ (s : Set V), ∀ k, 0 ≤ enlarge t x k
  · obtain ⟨g, hg⟩ := hg u hu
    refine ⟨AffineMap.const ℝ V centre +
      t • (g.comp (enlargeAff t) - AffineMap.const ℝ V centre), fun x hx => ?_⟩
    have hxu := hau ⟨x, hx, rfl⟩
    simp only [a, if_pos h, enlargeAff_apply] at hxu
    simp [cone, if_neg h0, enlargeAff_apply, hg _ hxu]
  · push Not at h
    obtain ⟨x₀, hx₀, k, hk⟩ := h
    refine ⟨AffineMap.id ℝ V, fun x hx => cone_eq_self (hF _ ⟨k, ?_⟩)⟩
    rcases hsign s hs (coord k) ⟨k, rfl⟩ with h' | h'
    · exact absurd (hcoord k x₀ ▸ h' x₀ hx₀) (not_le.2 hk)
    · exact hcoord k x ▸ h' x (hσs hx)

end Cover

/-- The least coordinate. -/
def height (x : V) : ℝ := min (x 0) (min (x 1) (x 2))

/-- The height of a point is at most each of its coordinates. -/
theorem height_le (x : V) (k : Fin 3) : height x ≤ x k := by
  fin_cases k <;> simp [height]

/-- The height is continuous. -/
theorem continuous_height : Continuous height :=
  (continuous_apply' 0).min ((continuous_apply' 1).min (continuous_apply' 2))

/-- The direction in which the tent map pushes. -/
def push : V := vert 0 - vert 1

/-- The tent map: on the triangle a quarter of the least coordinate is moved from the second to
the first coordinate. -/
def tent (x : V) : V := x + (max (height x) 0 / 4) • push

/-- The tent map fixes every point with a nonpositive coordinate. -/
theorem tent_eq_self {x : V} (h : ∃ k, x k ≤ 0) : tent x = x := by
  obtain ⟨k, hk⟩ := h
  simp [tent, max_eq_right ((height_le x k).trans hk)]

/-- The tent map adds a quarter of the positive part of the height along the difference of two
vertices. -/
theorem tent_apply (x : V) (k : Fin 3) :
    tent x k = x k + max (height x) 0 / 4 * (vert 0 k - vert 1 k) := by
  simp [tent, push]

/-- The tent map carries the triangle into itself. -/
theorem tent_mapsTo : MapsTo tent Δ Δ := by
  intro x hx
  have hh : 0 ≤ height x := le_min (hx.1 0) (le_min (hx.1 1) (hx.1 2))
  have h1 := height_le x 1
  refine ⟨fun k => ?_, ?_⟩
  · rw [tent_apply, max_eq_left hh]
    have := hx.1 0; have := hx.1 1; have := hx.1 2
    fin_cases k <;> simp [vert_apply] <;> linarith
  · have := hx.2
    simp only [Fin.sum_univ_three, tent_apply, vert_apply] at this ⊢
    simp
    linarith

/-- The tent map moves the centre. -/
theorem tent_centre : tent centre ≠ centre := fun h => by
  have := congrArg (fun x : V => x 0) h
  norm_num [tent_apply, vert_apply, height, centre_apply] at this

/-- The height moves by at most the largest change of a coordinate. -/
theorem abs_height_sub_le {x y : V} {r : ℝ} (h : ∀ k, |x k - y k| ≤ r) :
    |height x - height y| ≤ r := by
  have key : ∀ a b : ℝ, |a| ≤ r → |b| ≤ r → max |a| |b| ≤ r := fun a b ha hb => max_le ha hb
  exact (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (h 0) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (h 1) (h 2))))

/-- The tent map is a bijection of the triangle. -/
theorem bijOn_tent : BijOn tent Δ Δ := by
  refine ⟨tent_mapsTo, fun x hx y hy h => ?_, fun z hz => ?_⟩
  · have hhx : 0 ≤ height x := le_min (hx.1 0) (le_min (hx.1 1) (hx.1 2))
    have hhy : 0 ≤ height y := le_min (hy.1 0) (le_min (hy.1 1) (hy.1 2))
    have hk : ∀ k, x k - y k = (height y - height x) / 4 * (vert 0 k - vert 1 k) := fun k => by
      have := congrArg (fun v : V => v k) h
      simp only [tent_apply, max_eq_left hhx, max_eq_left hhy] at this
      linarith
    have hle : |height x - height y| ≤ |height x - height y| / 4 := by
      refine abs_height_sub_le fun k => ?_
      rw [hk k, abs_sub_comm (height x)]
      have : |vert 0 k - vert 1 k| ≤ 1 := by fin_cases k <;> simp [vert_apply]
      rw [abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      exact mul_le_of_le_one_right (by positivity) this
    have h0 : height x - height y = 0 := abs_eq_zero.1
      (by linarith [abs_nonneg (height x - height y)])
    ext k
    have := hk k
    rw [show height y - height x = 0 by linarith] at this
    linarith
  · let φ : ℝ → ℝ := fun m => height (z - (m / 4) • push) - m
    have hφ : ContinuousOn φ (Icc 0 1) :=
      ((continuous_height.comp (by fun_prop)).sub continuous_id).continuousOn
    have h0 : 0 ≤ φ 0 := by
      simp only [φ, zero_div, zero_smul, sub_zero]
      exact le_min (hz.1 0) (le_min (hz.1 1) (hz.1 2))
    have h1 : φ 1 ≤ 0 := by
      have := height_le (z - ((1 : ℝ) / 4) • push) 2
      have hz2 : z 2 ≤ 1 := by
        have := hz.2; rw [Fin.sum_univ_three] at this; linarith [hz.1 0, hz.1 1]
      have e : (z - ((1 : ℝ) / 4) • push : V) 2 = z 2 := by simp [push, vert_apply]
      rw [e] at this
      show height (z - ((1 : ℝ) / 4) • push) - 1 ≤ 0
      linarith
    obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' zero_le_one hφ ⟨h1, h0⟩
    have hh : height (z - (m / 4) • push) = m := sub_eq_zero.1 hm0
    refine ⟨z - (m / 4) • push, ⟨fun k => ?_, ?_⟩, ?_⟩
    · calc (0 : ℝ) ≤ m := hm.1
        _ = height (z - (m / 4) • push) := hh.symm
        _ ≤ _ := height_le _ k
    · have := hz.2
      simp only [Fin.sum_univ_three] at this ⊢
      simp [push, vert_apply]
      linarith
    · simp [tent, hh, max_eq_left hm.1]

/-- The tent map is affine on the faces of a subdivision. -/
theorem exists_subdivision_tent {K : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    (hKΔ : K.space = Δ) :
    ∃ T : SimplicialComplex ℝ V, T.faces.Finite ∧ T.space = K.space ∧
      ∀ s ∈ T.faces, ∃ g : V →ᵃ[ℝ] V, ∀ x ∈ convexHull ℝ (s : Set V), tent x = g x := by
  classical
  let pr : Fin 3 → V →ₗ[ℝ] ℝ := fun k => (EuclideanSpace.proj k : V →L[ℝ] ℝ).toLinearMap
  let ℓ : Fin 3 × Fin 3 → V →ᵃ[ℝ] ℝ := fun ij => (pr ij.1 - pr ij.2).toAffineMap
  obtain ⟨T, hT, hsp, -, hsign⟩ := exists_subdivision_sign_of_finite K hK (finite_range ℓ)
  refine ⟨T, hT, hsp, fun s hs => ?_⟩
  have hΔs : ∀ x ∈ convexHull ℝ (s : Set V), x ∈ Δ := fun x hx =>
    hKΔ ▸ hsp ▸ T.convexHull_subset_space hs hx
  -- one coordinate is the least one on the whole face
  obtain ⟨m, hm⟩ : ∃ m, ∀ x ∈ convexHull ℝ (s : Set V), ∀ j, x m ≤ x j := by
    have hc : ∀ i j, (∀ x ∈ convexHull ℝ (s : Set V), x i ≤ x j) ∨
        ∀ x ∈ convexHull ℝ (s : Set V), x j ≤ x i := fun i j => by
      rcases hsign s hs (ℓ (i, j)) ⟨_, rfl⟩ with h | h
      · exact Or.inr fun x hx => by have := h x hx; simp [ℓ, pr] at this; linarith
      · exact Or.inl fun x hx => by have := h x hx; simp [ℓ, pr] at this; linarith
    rcases hc 0 1 with h | h <;> rcases hc 0 2 with h' | h' <;> rcases hc 1 2 with h'' | h''
    · exact ⟨0, fun x hx j => by fin_cases j <;> simp <;> linarith [h x hx, h' x hx]⟩
    · exact ⟨0, fun x hx j => by fin_cases j <;> simp <;> linarith [h x hx, h' x hx]⟩
    · exact ⟨2, fun x hx j => by fin_cases j <;> simp <;> linarith [h x hx, h' x hx]⟩
    · exact ⟨2, fun x hx j => by fin_cases j <;> simp <;> linarith [h x hx, h' x hx]⟩
    · exact ⟨1, fun x hx j => by fin_cases j <;> simp <;> linarith [h x hx, h' x hx]⟩
    · exact ⟨1, fun x hx j => by fin_cases j <;> simp <;> linarith [h x hx, h' x hx]⟩
    · exact ⟨1, fun x hx j => by fin_cases j <;> simp <;> linarith [h x hx, h'' x hx]⟩
    · exact ⟨2, fun x hx j => by fin_cases j <;> simp <;> linarith [h' x hx, h'' x hx]⟩
  refine ⟨(LinearMap.id + ((4 : ℝ)⁻¹ • pr m).smulRight push).toAffineMap, fun x hx => ?_⟩
  have hh : height x = x m := le_antisymm (height_le x m)
    (le_min (hm x hx 0) (le_min (hm x hx 1) (hm x hx 2)))
  simp [tent, hh, max_eq_left ((hΔs x hx).1 m), pr]
  module

end TriangleAlexander

end
