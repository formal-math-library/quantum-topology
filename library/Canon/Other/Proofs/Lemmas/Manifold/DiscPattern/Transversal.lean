import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected
import Canon.Other.Proofs.Lemmas.Manifold.PlacedComplex
import Mathlib.Analysis.Convex.Segment

/-!
# Triangles in general position to a placed complex of tetrahedra

A set of triangles in space is generic to a placed complex when no vertex of either lies on a
triangle of the other, no two edges meet and the boundary misses the complex. Then triangles and
edges of the set cross the faces that they meet: none of them lies in the plane of such a face.

## Main definitions

* `Canon.DiscPattern.support`: the points of a set of triangles.
* `Canon.DiscPattern.IsGeneric`: general position to a placed complex.

## Main results

* `Canon.DiscPattern.IsGeneric.mul_neg_of_edge_meets`: an edge crosses the plane of a face it meets.
* `Canon.DiscPattern.IsGeneric.exists_coord_ne_zero`: so does a triangle.
* `Canon.DiscPattern.IsGeneric.eq_of_mem_edge`: an edge of the complex meets a triangle once.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset PLDisc TriangleSurface Module

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T : Finset (Finset E)}

/-- The points of a set of triangles. -/
def support (T : Finset (Finset E)) : Set E :=
  ⋃ t ∈ T, convexHull ℝ (t : Set E)

omit [DecidableEq E] in
theorem mem_support {q : E} : q ∈ support T ↔ ∃ t ∈ T, q ∈ convexHull ℝ (t : Set E) := by
  simp [support]

/-- General position of a set of triangles to a placed complex. -/
structure IsGeneric (K : TetraComplex V) (x : V → E) (T : Finset (Finset E)) : Prop where
  vertex_notMem : ∀ s ∈ K.tets, ∀ a ∈ s, x a ∉ support T
  notMem_triangle : ∀ F ∈ K.triangles, ∀ v ∈ vertices T, v ∉ convexHull ℝ (x '' (F : Set V))
  edge_disjoint : ∀ e ∈ K.edges, ∀ d ∈ edges T,
    Disjoint (convexHull ℝ (x '' (e : Set V))) (convexHull ℝ (d : Set E))
  rim_disjoint : ∀ s ∈ K.tets, ∀ d ∈ boundary T,
    Disjoint (convexHull ℝ (x '' (s : Set V))) (convexHull ℝ (d : Set E))

omit [DecidableEq E] in
/-- An affine function of a combination with sum one is the combination of its values. -/
theorem map_sum_smul {ι : Type*} (ℓ : E →ᴬ[ℝ] ℝ) (t : Finset ι) (y : ι → E) {c : ι → ℝ}
    (hc : ∑ i ∈ t, c i = 1) : ℓ (∑ i ∈ t, c i • y i) = ∑ i ∈ t, c i * ℓ (y i) := by
  have := t.map_affineCombination (k := ℝ) y c hc (ℓ : E →ᵃ[ℝ] ℝ)
  rw [t.affineCombination_eq_linear_combination _ _ hc,
    t.affineCombination_eq_linear_combination _ _ hc] at this
  simpa using this

omit [DecidableEq E] in
/-- Going from a point of a hull to a combination of its vertices outside, one leaves the hull
through the hull of all but one of them. -/
theorem exists_exit {ι : Type*} [DecidableEq ι] {F : Finset ι} {y : ι → E} {z : E}
    (hz : z ∈ convexHull ℝ (y '' (F : Set ι))) {C : ι → ℝ} (hC : ∑ i ∈ F, C i = 1)
    (hout : ∑ i ∈ F, C i • y i ∉ convexHull ℝ (y '' (F : Set ι))) :
    ∃ i ∈ F, ∃ p ∈ segment ℝ z (∑ i ∈ F, C i • y i),
      p ∈ convexHull ℝ (y '' ((F.erase i : Finset ι) : Set ι)) := by
  obtain ⟨W, hW, rfl⟩ := exists_weight_of_mem_convexHull hz
  have hne : (F.filter fun i => C i < 0).Nonempty := by
    by_contra hne
    simp only [not_nonempty_iff_eq_empty, filter_eq_empty_iff, not_lt] at hne
    exact hout ((convex_convexHull ℝ _).sum_mem hne hC
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩)
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ (fun i => W i / (W i - C i)) hne
  obtain ⟨hiF, hi0⟩ := mem_filter.1 hi
  set θ := W i / (W i - C i)
  have hθ0 : 0 ≤ θ := div_nonneg (hW.nonneg i) (by linarith [hW.nonneg i])
  have hθ1 : θ ≤ 1 := (div_le_one (by linarith [hW.nonneg i])).2 (by linarith)
  let D : ι → ℝ := fun j => (1 - θ) * W j + θ * C j
  have hD0 : D i = 0 := by
    have : W i - C i ≠ 0 := by linarith [hW.nonneg i]
    simp only [D, θ]
    field_simp
    ring
  have hDn : ∀ j ∈ F, 0 ≤ D j := fun j hj => by
    rcases lt_or_ge (C j) 0 with hj0 | hj0
    · have hle := (le_div_iff₀ (by linarith [hW.nonneg j])).1 (hmin j (mem_filter.2 ⟨hj, hj0⟩))
      simp only [D]
      linarith
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hθ1) (hW.nonneg j)) (mul_nonneg hθ0 hj0)
  have hD1 : ∑ j ∈ F, D j = 1 := by
    simp only [D, sum_add_distrib, ← mul_sum, hW.sum_eq, hC]; ring
  refine ⟨i, hiF, ∑ j ∈ F, D j • y j, ⟨1 - θ, θ, sub_nonneg.2 hθ1, hθ0, sub_add_cancel 1 θ, ?_⟩,
    ?_⟩
  · simp only [D, add_smul, mul_smul, sum_add_distrib, ← smul_sum]
  · rw [← sum_erase (s := F) (f := fun j => D j • y j) (by rw [hD0, zero_smul])]
    refine (convex_convexHull ℝ _).sum_mem (fun j hj => hDn j (mem_of_mem_erase hj)) ?_
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    rw [sum_erase _ hD0, hD1]

omit [DecidableEq E] in
/-- Independent points among the combinations of no more points span these. -/
theorem exists_combination {ι : Type*} {F : Finset ι} {y : ι → E} {t : Finset E}
    (ht : AffineIndependent ℝ fun v : t => (v : E)) (hc : F.card ≤ t.card)
    (hW : ∀ v ∈ t, ∃ W : ι → ℝ, ∑ i ∈ F, W i = 1 ∧ ∑ i ∈ F, W i • y i = v) {b : ι} (hb : b ∈ F) :
    ∃ C : E → ℝ, ∑ v ∈ t, C v = 1 ∧ ∑ v ∈ t, C v • v = y b := by
  classical
  choose W hW1 hW2 using hW
  let M : t → F → ℝ := fun v i => W v v.2 i
  have h1 : ∀ v : t, ∑ i : F, M v i = 1 := fun v =>
    (sum_coe_sort F (W v v.2)).trans (hW1 v v.2)
  have h2 : ∀ v : t, ∑ i : F, M v i • y i = (v : E) := fun v =>
    (sum_coe_sort F fun i => W v v.2 i • y i).trans (hW2 v v.2)
  -- what a combination of the rows says about the points
  have key : ∀ (g : t → ℝ) (c : F → ℝ), ∑ v, g v • M v = c →
      ∑ v, g v = ∑ i, c i ∧ ∑ v, g v • (v : E) = ∑ i, c i • y i := by
    rintro g _ rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← mul_sum, h1, mul_one]
    · simp only [sum_smul, mul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← smul_sum, h2]
  have hli : LinearIndependent ℝ M := Fintype.linearIndependent_iff.2 fun g hg v => by
    obtain ⟨e1, e2⟩ := key g 0 hg
    simp only [Pi.zero_apply, sum_const_zero, zero_smul] at e1 e2
    exact affineIndependent_iff.1 ht univ g e1 e2 v (mem_univ v)
  have hcard : Fintype.card t = finrank ℝ (F → ℝ) :=
    hli.fintype_card_le_finrank.antisymm (by simpa using hc)
  have : Nonempty t := by
    obtain ⟨v, hv⟩ := card_pos.1 (lt_of_lt_of_le (card_pos.2 ⟨b, hb⟩) hc)
    exact ⟨⟨v, hv⟩⟩
  obtain ⟨g, hg⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
    ((hli.span_eq_top_of_card_eq_finrank hcard).symm ▸
      Submodule.mem_top (x := (Pi.single (⟨b, hb⟩ : F) 1 : F → ℝ)))
  obtain ⟨e1, e2⟩ := key g _ hg
  refine ⟨fun v => if hv : v ∈ t then g ⟨v, hv⟩ else 0, ?_, ?_⟩
  · rw [← sum_coe_sort t]; simpa [Pi.single_apply] using e1
  · rw [← sum_coe_sort t]; simpa [Pi.single_apply, ite_smul] using e2

omit [DecidableEq E] in
/-- An affine function that vanishes at three independent points of a triangle vanishes at its
vertices. -/
theorem eq_zero_of_eq_zero {t t' : Finset E} (ht : AffineIndependent ℝ fun v : t' => (v : E))
    (hc : t.card ≤ t'.card) (hsub : ∀ v ∈ t', v ∈ convexHull ℝ (t : Set E)) {ℓ : E →ᴬ[ℝ] ℝ}
    (h0 : ∀ v ∈ t', ℓ v = 0) {u : E} (hu : u ∈ t) : ℓ u = 0 := by
  classical
  obtain ⟨C, hC, hCu⟩ := exists_combination (y := id) ht hc (fun v hv => by
    obtain ⟨W, hW, hWv⟩ := exists_weight_of_mem_convexHull (x := id) (by simpa using hsub v hv)
    exact ⟨W, hW.sum_eq, hWv⟩) hu
  rw [id] at hCu
  rw [← hCu, map_sum_smul ℓ t' (fun v => v) hC, sum_eq_zero fun v hv => by rw [h0 v hv, mul_zero]]

namespace IsGeneric

variable (hK : K.IsEmbeddedAt x) (h : IsGeneric K x T) {s F : Finset V} {a : V} {t d : Finset E}

include hK h

/-- An edge that meets a face has its ends strictly on opposite sides of the plane of the face. -/
theorem mul_neg_of_edge_meets (hs : s ∈ K.tets) (ha : a ∈ s) {u v : E}
    (hd : ({u, v} : Finset E) ∈ edges T) {z : E} (hzd : z ∈ segment ℝ u v)
    (hzF : z ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V))) :
    hK.coord hs a u * hK.coord hs a v < 0 := by
  have hF : s.erase a ∈ K.triangles :=
    K.mem_triangles.2 ⟨s, hs, erase_subset _ _, by simp [ha, K.card_of_mem s hs]⟩
  obtain ⟨θ₁, θ, h1, hθ, hsum, rfl⟩ := hzd
  have hval : θ₁ * hK.coord hs a u + θ * hK.coord hs a v = 0 := by
    have := ((hK.mem_convexHull_iff hs (erase_subset _ _)).1 hzF).2 a ha (notMem_erase _ _)
    rw [← this]
    exact (Convex.combo_affine_apply (f := (hK.coord hs a : E →ᵃ[ℝ] ℝ)) hsum).symm
  have hmem : ∀ w ∈ ({u, v} : Finset E), w ∉ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)) :=
    fun w hw => h.notMem_triangle _ hF w (edge_subset_vertices hd hw)
  have hpos : 0 < θ₁ ∧ 0 < θ := by
    constructor <;> refine lt_of_le_of_ne (by assumption) fun e => ?_
    · obtain rfl : θ = 1 := by linarith
      exact hmem v (by simp) (by simpa [← e] using hzF)
    · obtain rfl : θ₁ = 1 := by linarith
      exact hmem u (by simp) (by simpa [← e] using hzF)
  by_contra hneg
  rw [not_lt] at hneg
  -- then the edge lies in the plane, and leaves the face through one of its sides
  have hu0 : hK.coord hs a u = 0 := by
    have e : θ₁ * hK.coord hs a u ^ 2 + θ * (hK.coord hs a u * hK.coord hs a v) = 0 := by
      linear_combination hK.coord hs a u * hval
    have := mul_nonneg hpos.2.le hneg
    have := mul_nonneg hpos.1.le (sq_nonneg (hK.coord hs a u))
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 (by linarith : θ₁ * hK.coord hs a u ^ 2 = 0)).resolve_left hpos.1.ne')
  have hsumF : ∑ b ∈ s.erase a, hK.coord hs b u = 1 :=
    (sum_erase (f := fun b => hK.coord hs b u) _ hu0).trans (hK.sum_coord hs u)
  have hpt : ∑ b ∈ s.erase a, hK.coord hs b u • x b = u :=
    (sum_erase _ (by rw [hu0, zero_smul])).trans (hK.sum_coord_smul hs u)
  obtain ⟨b, hb, p, hp, hpb⟩ := exists_exit hzF hsumF (hpt.symm ▸ hmem u (by simp))
  rw [hpt] at hp
  have he : (s.erase a).erase b ∈ K.edges :=
    K.mem_edges.2 ⟨s, hs, (erase_subset _ _).trans (erase_subset _ _),
      by simp [hb, ha, K.card_of_mem s hs]⟩
  refine (h.edge_disjoint _ he _ hd).le_bot ⟨hpb, ?_⟩
  refine (convex_convexHull ℝ _).segment_subset ?_ (subset_convexHull ℝ _ (by simp)) hp
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    h1 hθ hsum

/-- A triangle that meets a face does not lie in its plane. -/
theorem exists_coord_ne_zero (hT : IsEmbedded T id) (hs : s ∈ K.tets) (ha : a ∈ s) (ht : t ∈ T)
    {z : E} (hzt : z ∈ convexHull ℝ (t : Set E))
    (hzF : z ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V))) :
    ∃ v ∈ t, hK.coord hs a v ≠ 0 := by
  by_contra! hplane
  have hcard : (s.erase a).card = 3 := by simp [ha, K.card_of_mem s hs]
  obtain ⟨b, hb⟩ := card_pos.1 (hcard.symm ▸ by norm_num : 0 < (s.erase a).card)
  obtain ⟨C, hC, hCb⟩ := exists_combination (F := s.erase a) (y := x) (hT.affineIndependent t ht)
    (by rw [hcard, hT.card_eq t ht]) (fun v hv => ⟨fun b => hK.coord hs b v,
      (sum_erase (f := fun b => hK.coord hs b v) _ (hplane v hv)).trans (hK.sum_coord hs v),
      (sum_erase _ (by simp [hplane v hv])).trans (hK.sum_coord_smul hs v)⟩) hb
  have hout : x b ∉ convexHull ℝ (t : Set E) := fun hb' =>
    h.vertex_notMem s hs b (mem_of_mem_erase hb) (mem_support.2 ⟨t, ht, hb'⟩)
  obtain ⟨w, hw, p, hp, hpw⟩ := exists_exit (y := id) (by simpa using hzt) hC
    (by simpa [hCb] using hout)
  simp only [id, hCb, coe_erase] at hp hpw
  have hd : t.erase w ∈ edges T :=
    mem_edges_of_subset ht (by simp [hw, hT.card_eq t ht]) (erase_subset _ _)
  obtain ⟨u, v, -, hwd⟩ := card_eq_two.1 (by simp [hw, hT.card_eq t ht] : (t.erase w).card = 2)
  have hpseg : p ∈ segment ℝ u v := by
    rw [← coe_erase, hwd, coe_pair, Set.image_id', convexHull_pair] at hpw
    simpa using hpw
  have hpF := (convex_convexHull ℝ _).segment_subset hzF (subset_convexHull ℝ _ ⟨b, hb, rfl⟩) hp
  have hsub : {u, v} ⊆ t := hwd ▸ erase_subset _ _
  have := h.mul_neg_of_edge_meets hK hs ha (hwd ▸ hd) hpseg hpF
  rw [hplane u (hsub (by simp))] at this
  simp at this

omit hK in
/-- An edge of the complex meets a triangle in one point at most. -/
theorem eq_of_mem_edge (hT : IsEmbedded T id) {e : Finset V} (he : e ∈ K.edges) (ht : t ∈ T)
    {p q : E} (hpt : p ∈ convexHull ℝ (t : Set E)) (hqt : q ∈ convexHull ℝ (t : Set E))
    (hpe : p ∈ convexHull ℝ (x '' (e : Set V))) (hqe : q ∈ convexHull ℝ (x '' (e : Set V))) :
    p = q := by
  by_contra hne
  obtain ⟨s, hs, hes, he2⟩ := K.mem_edges.1 he
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
  simp only [coe_pair, Set.image_pair, convexHull_pair] at hpe hqe
  obtain ⟨α, α', hα0, hα0', hα, rfl⟩ := hpe
  obtain ⟨β, β', -, -, hβ, rfl⟩ := hqe
  have hαβ : α' ≠ β' := fun e => hne (by rw [e, show α = β by linarith])
  -- an end of the edge is a combination of the vertices of the triangle
  obtain ⟨W, hW, hWp⟩ := exists_weight_of_mem_convexHull (x := id) (by simpa using hpt)
  obtain ⟨W', hW', hWq⟩ := exists_weight_of_mem_convexHull (x := id) (by simpa using hqt)
  let r := α' / (α' - β')
  have hC : ∑ v ∈ t, ((1 - r) * W v + r * W' v) = 1 := by
    simp only [sum_add_distrib, ← mul_sum, hW.sum_eq, hW'.sum_eq]; ring
  have hCa : ∑ v ∈ t, ((1 - r) * W v + r * W' v) • v = x a := by
    simp only [id] at hWp hWq
    simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, hWp, hWq]
    have hr : (1 - r) * α' + r * β' = 0 := by
      have : α' - β' ≠ 0 := sub_ne_zero.2 hαβ
      simp only [r]; field_simp; ring
    have hr' : (1 - r) * α + r * β = 1 := by
      rw [eq_sub_of_add_eq hα, eq_sub_of_add_eq hβ]; linarith
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul, hr, hr', one_smul, zero_smul, add_zero]
  have hout : x a ∉ convexHull ℝ (t : Set E) := fun ha' =>
    h.vertex_notMem s hs a (hes (by simp)) (mem_support.2 ⟨t, ht, ha'⟩)
  obtain ⟨w, hw, z, hz, hzw⟩ := exists_exit (y := id) (by simpa using hpt) hC
    (by simpa [hCa] using hout)
  simp only [id, hCa, Set.image_id'] at hz hzw
  refine (h.edge_disjoint _ he _ (mem_edges_of_subset ht (by simp [hw, hT.card_eq t ht])
    (erase_subset _ _))).le_bot ⟨?_, hzw⟩
  simp only [coe_pair, Set.image_pair, convexHull_pair]
  exact (convex_segment _ _).segment_subset ⟨α, α', hα0, hα0', hα, rfl⟩
    (left_mem_segment ℝ _ _) hz

end IsGeneric

end Canon.DiscPattern
