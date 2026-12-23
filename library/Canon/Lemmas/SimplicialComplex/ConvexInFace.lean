/-
A convex set on which the barycentric coordinates keep their signs lies in one simplex.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Convex sets on which barycentric coordinates keep their signs

Let `U` be a simplicial complex with finitely many faces in a real vector space `F`, and for
every face `t` of `U` and vertex `v` of `t` let `b t v` be an affine functional on `F` that is
`1` at `v` and `0` at the other vertices of `t`: an affine extension of the barycentric
coordinate of `v` in `t`.

* `Geometry.SimplicialComplex.exists_face_convexHull_superset_of_sign_constant`: a nonempty
  convex subset of the polyhedron of `U` on which each of these functionals is everywhere
  nonnegative or everywhere nonpositive lies in the convex hull of one face of `U`.
* `Geometry.SimplicialComplex.exists_face_convexHull_superset`: the same, with the coordinates
  of each face given by one affine map to the families of weights.

The proof uses no topology. Two points of the set lie in a common face: infinitely many points
of the segment between them share a face, the affine span of that face contains the segment, and
a coordinate that is nonpositive on the set vanishes at an inner point of the segment, hence at
its ends. Then a point of the set whose coordinates have the largest support is taken; the
midpoint of it and any other point of the set has the same support, so the other point lies in
the same face.

This is the last step in composing piecewise linear maps: after a subdivision of the source
along the hyperplanes on which the coordinates of the target change sign, each simplex of the
source is carried into one simplex of the target.
-/

namespace Geometry.SimplicialComplex

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

section Coordinates

variable {s t : Finset F} {c c' : F → F →ᵃ[ℝ] ℝ}

/-- An affine functional sends a combination of points with weights of sum one to the
combination of its values with the same weights. -/
theorem affineMap_apply_sum_smul (g : F →ᵃ[ℝ] ℝ) (t : Finset F) (w : F → ℝ)
    (hw : ∑ u ∈ t, w u = 1) : g (∑ u ∈ t, w u • u) = ∑ u ∈ t, w u * g u := by
  have h := t.map_affineCombination (fun u => u) w hw g
  rw [t.affineCombination_eq_linear_combination _ w hw,
    t.affineCombination_eq_linear_combination _ w hw] at h
  simpa [smul_eq_mul] using h

/-- Coordinate functionals of `t` evaluated on a combination of points of a subset `s` of `t`
with weights of sum one: the functional of a point of `s` returns its weight, the functional of
a point of `t` outside `s` vanishes. -/
theorem coord_apply_sum_smul (hc : ∀ v ∈ t, c v v = 1 ∧ ∀ u ∈ t, u ≠ v → c v u = 0)
    (hst : s ⊆ t) {w : F → ℝ} (hw : ∑ u ∈ s, w u = 1) :
    (∀ v ∈ s, c v (∑ u ∈ s, w u • u) = w v) ∧
      ∀ v ∈ t, v ∉ s → c v (∑ u ∈ s, w u • u) = 0 := by
  refine ⟨fun v hv => ?_, fun v hv hvs => ?_⟩
  · rw [affineMap_apply_sum_smul _ _ _ hw, Finset.sum_eq_single v
      (fun u hu huv => by rw [(hc v (hst hv)).2 u (hst hu) huv, mul_zero])
      (fun h => absurd hv h), (hc v (hst hv)).1, mul_one]
  · rw [affineMap_apply_sum_smul _ _ _ hw]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [(hc v hv).2 u (hst hu) (fun h => hvs (h ▸ hu)), mul_zero]

/-- A point of the convex hull of `t` has nonnegative coordinates of sum one, and is the
combination of the points of `t` with its coordinates as weights. -/
theorem coord_of_mem_convexHull (hc : ∀ v ∈ t, c v v = 1 ∧ ∀ u ∈ t, u ≠ v → c v u = 0)
    {x : F} (hx : x ∈ convexHull ℝ (t : Set F)) :
    (∀ v ∈ t, 0 ≤ c v x) ∧ ∑ v ∈ t, c v x = 1 ∧ ∑ v ∈ t, c v x • v = x := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  have key := (coord_apply_sum_smul hc subset_rfl hw1).1
  refine ⟨fun v hv => (key v hv).symm ▸ hw0 v hv, ?_, ?_⟩
  · rw [Finset.sum_congr rfl key, hw1]
  · exact Finset.sum_congr rfl fun v hv => by rw [key v hv]

/-- On the convex hull of a subset `s` of `t`, the coordinates of `t` at the points outside `s`
vanish. -/
theorem coord_eq_zero_of_notMem (hc : ∀ v ∈ t, c v v = 1 ∧ ∀ u ∈ t, u ≠ v → c v u = 0)
    (hst : s ⊆ t) {x : F} (hx : x ∈ convexHull ℝ (s : Set F)) {v : F} (hv : v ∈ t)
    (hvs : v ∉ s) : c v x = 0 := by
  obtain ⟨w, -, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  exact (coord_apply_sum_smul hc hst hw1).2 v hv hvs

/-- On the convex hull of a subset `s` of `t`, the coordinates of `t` at the points of `s`
agree with the coordinates of `s`. -/
theorem coord_eq_of_subset (hc : ∀ v ∈ t, c v v = 1 ∧ ∀ u ∈ t, u ≠ v → c v u = 0)
    (hc' : ∀ v ∈ s, c' v v = 1 ∧ ∀ u ∈ s, u ≠ v → c' v u = 0)
    (hst : s ⊆ t) {x : F} (hx : x ∈ convexHull ℝ (s : Set F)) {v : F} (hv : v ∈ s) :
    c v x = c' v x := by
  obtain ⟨w, -, hw1, rfl⟩ := Finset.mem_convexHull'.1 hx
  rw [(coord_apply_sum_smul hc hst hw1).1 v hv,
    (coord_apply_sum_smul hc' subset_rfl hw1).1 v hv]

/-- A point of the convex hull of `t` lies in the convex hull of the points of `t` at which its
coordinate does not vanish, and there is such a point. -/
theorem mem_convexHull_filter_coord_ne_zero [DecidableEq F]
    (hc : ∀ v ∈ t, c v v = 1 ∧ ∀ u ∈ t, u ≠ v → c v u = 0)
    {x : F} (hx : x ∈ convexHull ℝ (t : Set F)) :
    (t.filter fun v => c v x ≠ 0).Nonempty ∧
      x ∈ convexHull ℝ ((t.filter fun v => c v x ≠ 0 : Finset F) : Set F) := by
  obtain ⟨h0, h1, hx'⟩ := coord_of_mem_convexHull hc hx
  have hsum : ∑ v ∈ t.filter (fun v => c v x ≠ 0), c v x = 1 := by
    rw [Finset.sum_filter_of_ne fun v _ h => h, h1]
  refine ⟨Finset.nonempty_of_sum_ne_zero (hsum ▸ one_ne_zero), Finset.mem_convexHull'.2
    ⟨fun v => c v x, fun v hv => h0 v (Finset.filter_subset _ _ hv), hsum, ?_⟩⟩
  change ∑ v ∈ t.filter (fun v => c v x ≠ 0), c v x • v = x
  rw [Finset.sum_filter_of_ne (p := fun v => c v x ≠ 0) fun v _ h hv =>
    h (by rw [hv, zero_smul]), hx']

/-- The points at which the coordinates of `t` have sum one and recover the point (the affine
span of `t`) are closed under passing to any point of the line through two of them. -/
theorem coord_lineMap {p q : F} (hp : ∑ v ∈ t, c v p = 1 ∧ ∑ v ∈ t, c v p • v = p)
    (hq : ∑ v ∈ t, c v q = 1 ∧ ∑ v ∈ t, c v q • v = q) (r : ℝ) :
    ∑ v ∈ t, c v (AffineMap.lineMap p q r) = 1 ∧
      ∑ v ∈ t, c v (AffineMap.lineMap p q r) • v = AffineMap.lineMap p q r := by
  have h : ∀ v, c v (AffineMap.lineMap p q r) = (1 - r) * c v p + r * c v q := fun v => by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  simp only [h]
  constructor
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.1, hq.1]
    ring
  · simp only [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hp.2, hq.2,
      AffineMap.lineMap_apply_module]

end Coordinates

variable {U : SimplicialComplex ℝ F} {b : Finset F → F → F →ᵃ[ℝ] ℝ} {C : Set F}

/-- Two points of a convex subset of the polyhedron of a finite complex, on which every
coordinate functional of every face keeps its sign, lie in the convex hull of a common face. -/
theorem exists_face_mem_convexHull_pair_of_sign_constant (hU : U.faces.Finite)
    (hb : ∀ t ∈ U.faces, ∀ v ∈ t, b t v v = 1 ∧ ∀ u ∈ t, u ≠ v → b t v u = 0)
    (hC : Convex ℝ C) (hCU : C ⊆ U.space)
    (hsign : ∀ t ∈ U.faces, ∀ v ∈ t, (∀ x ∈ C, 0 ≤ b t v x) ∨ ∀ x ∈ C, b t v x ≤ 0)
    {x y : F} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ t ∈ U.faces, x ∈ convexHull ℝ (t : Set F) ∧ y ∈ convexHull ℝ (t : Set F) := by
  have hpar : ∀ k : ℕ, ((k : ℝ) + 2)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := fun k =>
    ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_nonneg_of_lt (Nat.cast_nonneg _) one_lt_two)⟩
  have hqC : ∀ k : ℕ, AffineMap.lineMap x y ((k : ℝ) + 2)⁻¹ ∈ C := fun k =>
    hC.lineMap_mem hx hy ⟨(hpar k).1.le, (hpar k).2.le⟩
  choose f hf hqf using fun k => mem_space_iff.1 (hCU (hqC k))
  have : Finite U.faces := hU.to_subtype
  obtain ⟨j, k, hjk, hfjk⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k => (⟨f k, hf k⟩ : U.faces)
  have hfjk' : f j = f k := congrArg Subtype.val hfjk
  have hac : ((j : ℝ) + 2)⁻¹ ≠ ((k : ℝ) + 2)⁻¹ := fun h =>
    hjk (Nat.cast_injective (R := ℝ) (add_right_cancel (inv_injective h)))
  have ha := hqf j
  have hc := hqf k
  rw [← hfjk'] at hc
  have hcoord := hb (f j) (hf j)
  have hline : ∀ r : ℝ, ∑ v ∈ f j, b (f j) v (AffineMap.lineMap x y r) = 1 ∧
      ∑ v ∈ f j, b (f j) v (AffineMap.lineMap x y r) • v = AffineMap.lineMap x y r := by
    intro r
    have hr : AffineMap.lineMap x y r = AffineMap.lineMap (AffineMap.lineMap x y ((j : ℝ) + 2)⁻¹)
        (AffineMap.lineMap x y ((k : ℝ) + 2)⁻¹)
        ((r - ((j : ℝ) + 2)⁻¹) / (((k : ℝ) + 2)⁻¹ - ((j : ℝ) + 2)⁻¹)) := by
      rw [← AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring',
        div_mul_cancel₀ _ (sub_ne_zero.2 hac.symm), sub_add_cancel]
    rw [hr]
    exact coord_lineMap (coord_of_mem_convexHull hcoord ha).2
      (coord_of_mem_convexHull hcoord hc).2 _
  have hsgn : ∀ v ∈ f j, 0 ≤ b (f j) v x ∧ 0 ≤ b (f j) v y := by
    intro v hv
    rcases hsign (f j) (hf j) v hv with h | h
    · exact ⟨h x hx, h y hy⟩
    · have h1 := (coord_of_mem_convexHull hcoord ha).1 v hv
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul,
        smul_eq_mul] at h1
      have ha0 := (hpar j).1
      have ha1 := (hpar j).2
      have hx0 := h x hx
      have hy0 := h y hy
      have h2 : 0 ≤ (1 - ((j : ℝ) + 2)⁻¹) * b (f j) v x := by
        nlinarith [mul_nonneg ha0.le (neg_nonneg.2 hy0)]
      have h3 : 0 ≤ ((j : ℝ) + 2)⁻¹ * b (f j) v y := by
        nlinarith [mul_nonneg (sub_pos.2 ha1).le (neg_nonneg.2 hx0)]
      exact ⟨(mul_nonneg_iff_of_pos_left (sub_pos.2 ha1)).1 h2,
        (mul_nonneg_iff_of_pos_left ha0).1 h3⟩
  have h0 := hline 0
  have h1 := hline 1
  rw [AffineMap.lineMap_apply_zero] at h0
  rw [AffineMap.lineMap_apply_one] at h1
  exact ⟨f j, hf j,
    Finset.mem_convexHull'.2 ⟨fun v => b (f j) v x, fun v hv => (hsgn v hv).1, h0.1, h0.2⟩,
    Finset.mem_convexHull'.2 ⟨fun v => b (f j) v y, fun v hv => (hsgn v hv).2, h1.1, h1.2⟩⟩

/-- A nonempty convex subset of the polyhedron of a finite complex, on which every coordinate
functional of every face is everywhere nonnegative or everywhere nonpositive, lies in the
convex hull of one face. -/
theorem exists_face_convexHull_superset_of_sign_constant (hU : U.faces.Finite)
    (hb : ∀ t ∈ U.faces, ∀ v ∈ t, b t v v = 1 ∧ ∀ u ∈ t, u ≠ v → b t v u = 0)
    (hC : Convex ℝ C) (hne : C.Nonempty) (hCU : C ⊆ U.space)
    (hsign : ∀ t ∈ U.faces, ∀ v ∈ t, (∀ x ∈ C, 0 ≤ b t v x) ∨ ∀ x ∈ C, b t v x ≤ 0) :
    ∃ t ∈ U.faces, C ⊆ convexHull ℝ (t : Set F) := by
  classical
  -- the faces that carry a point of `C` in their relative interior
  let good : Set (Finset F) :=
    {t | t ∈ U.faces ∧ ∃ x ∈ C, x ∈ convexHull ℝ (t : Set F) ∧ ∀ v ∈ t, 0 < b t v x}
  have hgood : ∀ t ∈ U.faces, ∀ x ∈ C, x ∈ convexHull ℝ (t : Set F) →
      (t.filter fun v => b t v x ≠ 0) ∈ good := by
    intro t ht x hxC hxt
    obtain ⟨hne', hmem⟩ := mem_convexHull_filter_coord_ne_zero (hb t ht) hxt
    have hs := U.down_closed ht (Finset.filter_subset _ _) hne'
    refine ⟨hs, x, hxC, hmem, fun v hv => ?_⟩
    rw [← coord_eq_of_subset (hb t ht) (hb _ hs) (Finset.filter_subset _ _) hmem hv]
    exact lt_of_le_of_ne ((coord_of_mem_convexHull (hb t ht) hxt).1 v
      (Finset.filter_subset _ _ hv)) (Ne.symm (Finset.mem_filter.1 hv).2)
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨t₁, ht₁, hx₁t₁⟩ := mem_space_iff.1 (hCU hx₁)
  obtain ⟨t₀, ⟨ht₀, x₀, hx₀C, hx₀t₀, hpos⟩, hmax⟩ := Set.exists_max_image good Finset.card
    (hU.subset fun t ht => ht.1) ⟨_, hgood t₁ ht₁ x₁ hx₁ hx₁t₁⟩
  refine ⟨t₀, ht₀, fun x hx => ?_⟩
  obtain ⟨t, ht, hx₀t, hxt⟩ :=
    exists_face_mem_convexHull_pair_of_sign_constant hU hb hC hCU hsign hx₀C hx
  -- the face of `x₀` is a face of the common face `t`
  have hsub : t₀ ⊆ t := by
    intro v hv
    by_contra hvt
    have hx₀i : x₀ ∈ convexHull ℝ ((t₀ ∩ t : Finset F) : Set F) := by
      rw [Finset.coe_inter]
      exact U.inter_subset_convexHull ht₀ ht ⟨hx₀t₀, hx₀t⟩
    exact (hpos v hv).ne' (coord_eq_zero_of_notMem (hb t₀ ht₀) Finset.inter_subset_left hx₀i hv
      fun h => hvt (Finset.mem_of_mem_inter_right h))
  -- the midpoint of `x₀` and `x` has no more nonzero coordinates than `x₀`
  have hmC : midpoint ℝ x₀ x ∈ C := hC.midpoint_mem hx₀C hx
  have hmt : midpoint ℝ x₀ x ∈ convexHull ℝ (t : Set F) :=
    (convex_convexHull ℝ _).midpoint_mem hx₀t hxt
  have hbm : ∀ v, b t v (midpoint ℝ x₀ x) = (b t v x₀ + b t v x) / 2 := fun v => by
    rw [AffineMap.map_midpoint, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  obtain ⟨hx0, hx1, hxcomb⟩ := coord_of_mem_convexHull (hb t ht) hxt
  have hT : t₀ ⊆ t.filter fun v => b t v (midpoint ℝ x₀ x) ≠ 0 := by
    intro v hv
    refine Finset.mem_filter.2 ⟨hsub hv, ne_of_gt ?_⟩
    have h1 := hpos v hv
    rw [← coord_eq_of_subset (hb t ht) (hb t₀ ht₀) hsub hx₀t₀ hv] at h1
    rw [hbm]
    exact div_pos (add_pos_of_pos_of_nonneg h1 (hx0 v (hsub hv))) zero_lt_two
  have hTeq := Finset.eq_of_subset_of_card_le hT (hmax _ (hgood t ht _ hmC hmt))
  have hzero : ∀ v ∈ t, v ∉ t₀ → b t v x = 0 := by
    intro v hv hv0
    have hm0 : b t v (midpoint ℝ x₀ x) = 0 := by
      by_contra h
      exact hv0 (hTeq ▸ Finset.mem_filter.2 ⟨hv, h⟩)
    rw [hbm, coord_eq_zero_of_notMem (hb t ht) hsub hx₀t₀ hv hv0] at hm0
    linarith
  refine Finset.mem_convexHull'.2 ⟨fun v => b t v x, fun v hv => hx0 v (hsub hv), ?_, ?_⟩
  · rw [← hx1]
    exact Finset.sum_subset hsub fun v hv hv0 => hzero v hv hv0
  · conv_rhs => rw [← hxcomb]
    exact Finset.sum_subset hsub fun v hv hv0 => by
      change b t v x • v = 0
      rw [hzero v hv hv0, zero_smul]

/-- A nonempty convex subset of the polyhedron of a finite complex lies in the convex hull of one
face, when for each face an affine map returns the barycentric coordinates on that face and
each coordinate of each face is everywhere nonnegative or everywhere nonpositive on the set. -/
theorem exists_face_convexHull_superset [DecidableEq F] (S : SimplicialComplex ℝ F)
    (hS : S.faces.Finite) (c : Finset F → F →ᵃ[ℝ] (F →₀ ℝ))
    (hc : ∀ u ∈ S.faces, ∀ w ∈ convexHull ℝ
      ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset (F →₀ ℝ)) : Set (F →₀ ℝ)),
      c u (weightedSum F w) = w)
    {D : Set F} (hD : Convex ℝ D) (hne : D.Nonempty) (hDS : D ⊆ S.space)
    (hsign : ∀ u ∈ S.faces, ∀ k ∈ u, (∀ y ∈ D, 0 ≤ c u y k) ∨ ∀ y ∈ D, c u y k ≤ 0) :
    ∃ u ∈ S.faces, D ⊆ convexHull ℝ (u : Set F) := by
  have hcv : ∀ u ∈ S.faces, ∀ v ∈ u, c u v = Finsupp.single v 1 := by
    intro u hu v hv
    have h := hc u hu (Finsupp.single v 1)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv)))
    rwa [weightedSum_single, one_smul] at h
  refine exists_face_convexHull_superset_of_sign_constant
    (b := fun u v => (Finsupp.lapply v : (F →₀ ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (c u))
    hS (fun u hu v hv => ⟨?_, fun k hk hkv => ?_⟩) hD hne hDS hsign
  · simp [hcv u hu v hv]
  · simp [hcv u hu k hk, hkv]

end Geometry.SimplicialComplex
