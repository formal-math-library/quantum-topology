import Canon.Other.Proofs.Lemmas.Manifold.PL.LineEdges
import Canon.Other.Proofs.Lemmas.Manifold.PL.StarSection
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCoords

/-!
# The germ of a strip at a vertex of its core

A strip along a polygon has at most four triangles at a vertex `x` with neighbours `p₀`, `p₁`:
two on the edges of the polygon, with the ends `a`, `b'` of two spokes, and two joining these
ends to the end `b` of the spoke at `x`. A complex which is this strip near `x` is moved a little,
the polygon being fixed. If an affine function is zero at `x`, nowhere negative on the polygon and
positive at the three ends, the moved complex meets the side where it is nonpositive in the
polygon only, near `x`. If over a plane through the polygon the height of `a` is negative and
those of `b` and `b'` are positive, the moved complex meets the plane near `x` in the polygon and
one ray, on the side of the segment from `a` to `b`.

## Main definitions

* `Canon.Flyping.IsStripVertex`

## Main results

* `Canon.Flyping.IsStripVertex.eventually_separated`
* `Canon.Flyping.IsStripVertex.eventually_exists_ray`
-/

open Set Filter
open scoped Topology

namespace Canon.Flyping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {P : Set E} {x p₀ p₁ a b v w : E}
  {b' : E} {l y z : E →ᴬ[ℝ] ℝ}

/-- A complex which near `x` is the triangles of a strip, and a union of faces `P` of it which is
the two edges of the core there and contains each face with all vertices on it. The spoke at `x`
ends at `b`; the ends `a`, `b'` may equal it. -/
structure IsStripVertex (K : Geometry.SimplicialComplex ℝ E) (P : Set E) (x p₀ p₁ a b b' : E) :
    Prop where
  finite : K.faces.Finite
  vertex : ({x} : Finset E) ∈ K.faces
  card_le : ∀ r ∈ K.faces, x ∈ r → r.card ≤ 3
  near : ∀ᶠ m in 𝓝 x, m ∈ K.space ↔ m ∈ convexHull ℝ {x, p₀, a} ∨
    m ∈ convexHull ℝ {x, a, b} ∨ m ∈ convexHull ℝ {x, b, b'} ∨ m ∈ convexHull ℝ {x, p₁, b'}
  near_core : ∀ᶠ m in 𝓝 x, m ∈ P ↔ m ∈ segment ℝ x p₀ ∨ m ∈ segment ℝ x p₁
  full : ∀ r ∈ K.faces, (openFace r ∩ P).Nonempty → convexHull ℝ (r : Set E) ⊆ P
  full_vertices : ∀ r ∈ K.faces, (r : Set E) ⊆ P → convexHull ℝ (r : Set E) ⊆ P

namespace IsStripVertex

variable (h : IsStripVertex K P x p₀ p₁ a b b')
include h

/-- The vertex is on the core. -/
theorem mem_core : x ∈ P :=
  h.near_core.self_of_nhds.2 (.inl (left_mem_segment ℝ x p₀))

/-- Read from the other side. -/
theorem reverse : IsStripVertex K P x p₁ p₀ b' b a where
  finite := h.finite
  vertex := h.vertex
  card_le := h.card_le
  near := h.near.mono fun m hm => by
    rw [hm, pair_comm b' b, pair_comm b a]
    tauto
  near_core := h.near_core.mono fun m hm => by rw [hm, or_comm]
  full := h.full
  full_vertices := h.full_vertices

/-- Where an affine function is nonnegative on the core and positive at the spokes, it is
positive at every vertex around `x` except vertices on the core where it vanishes. -/
theorem eq_zero_or_pos (hx : l x = 0) (h₀ : 0 ≤ l p₀) (h₁ : 0 ≤ l p₁) (ha : 0 < l a)
    (hb : 0 < l b) (hb' : 0 < l b') {r : Finset E} (hr : r ∈ K.faces) (hxr : x ∈ r) (hv : v ∈ r) :
    l v = 0 ∧ v ∈ P ∨ 0 < l v := by
  classical
  rcases eq_or_ne x v with rfl | hne
  · exact .inl ⟨hx, h.mem_core⟩
  have hf : ({x, v} : Finset E) ∈ K.faces := K.down_closed hr
    (Finset.insert_subset hxr (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)
  obtain ⟨e, ⟨hnear, hcore⟩, he⟩ :=
    ((eventually_nhdsGT_add_smul (h.near.and h.near_core) (v - x)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hm := add_smul_mem_openFace_pair hne he.1 he.2
  have hle : l (x + e • (v - x)) = e * l v := by
    rw [affine_apply_add_smul, affine_contLinear_sub, hx]
    ring
  have hmem := hnear.1 (openFace_subset_space hf hm)
  rcases eq_or_ne (l v) 0 with h0 | h0
  · rw [h0, mul_zero] at hle
    refine .inl ⟨h0, h.full _ hf ⟨_, hm, hcore.2 ?_⟩ (subset_convexHull ℝ _ (by simp))⟩
    rcases hmem with hmem | hmem | hmem | hmem
    · exact .inl (mem_segment_of_nonpos hx h₀ ha hmem hle.le)
    · rw [eq_of_mem_of_nonpos hx ha hb hmem hle.le]
      exact .inl (left_mem_segment ℝ x p₀)
    · rw [eq_of_mem_of_nonpos hx hb hb' hmem hle.le]
      exact .inl (left_mem_segment ℝ x p₀)
    · exact .inr (mem_segment_of_nonpos hx h₁ hb' hmem hle.le)
  · refine .inr (h0.symm.lt_of_le ?_)
    refine nonneg_of_mul_nonneg_right (hle ▸ ?_) he.1
    rcases hmem with hmem | hmem | hmem | hmem <;>
      obtain ⟨α, β, hα, hβ, -, heq⟩ := exists_coords_of_mem_triangle hmem <;>
      rw [heq, affine_apply_coords l α β hx] <;>
      linarith [mul_nonneg hα ha.le, mul_nonneg hα hb.le, mul_nonneg hβ hb.le,
        mul_nonneg hβ hb'.le, mul_nonneg hβ ha.le, mul_nonneg hα h₀, mul_nonneg hα h₁]

/-- **Separated germ.** Where an affine function is nonnegative on the core and positive at the
spokes, every moved strip, near `x`, meets its nonpositive side in the core only. -/
theorem eventually_separated [DecidableEq E] (hx : l x = 0) (h₀ : 0 ≤ l p₀) (h₁ : 0 ≤ l p₁)
    (ha : 0 < l a) (hb : 0 < l b) (hb' : 0 < l b') :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) → ∀ K' : Geometry.SimplicialComplex ℝ E,
      K'.faces.Finite → ({x} : Finset E) ∈ K'.faces →
      (∀ s ∈ K'.faces, x ∈ s → ∃ r ∈ K.faces, x ∈ r ∧ s = r.image q) →
      ∀ᶠ m in 𝓝 x, m ∈ K'.space → l m ≤ 0 → m ∈ P := by
  have hev : ∀ r ∈ {r ∈ K.faces | x ∈ r}, ∀ v ∈ r, ∀ᶠ q in 𝓝 (id : E → E),
      v ∈ P ∨ 0 < l (q v) := fun r hr v hv => by
    rcases h.eq_zero_or_pos hx h₀ h₁ ha hb hb' hr.1 hr.2 hv with hv | hv
    · exact .of_forall fun q => .inl hv.2
    · exact ((show Continuous fun q : E → E => l (q v) from
        l.continuous.comp (continuous_apply v)).continuousAt.eventually_const_lt
        (show (0 : ℝ) < l ((id : E → E) v) from hv)).mono fun q hq => Or.inr hq
  filter_upwards [(h.finite.sep _).eventually_all.2
    fun r hr => r.eventually_all.2 (hev r hr)] with q hq hP K' hK' hxK' himage
  refine eventually_mem_of_forall_nonneg hK' hxK' (fun s hs hxs v hv => ?_)
    fun s hs hxs h0 => ?_
  · obtain ⟨r, hr, hxr, rfl⟩ := himage s hs hxs
    obtain ⟨v, hvr, rfl⟩ := Finset.mem_image.1 hv
    rcases hq r ⟨hr, hxr⟩ v hvr with hvP | hpos
    · rcases h.eq_zero_or_pos hx h₀ h₁ ha hb hb' hr hxr hvr with h' | h'
      · rw [hP v hvP, h'.1]
      · rw [hP v hvP]; exact h'.le
    · exact hpos.le
  · obtain ⟨r, hr, hxr, rfl⟩ := himage s hs hxs
    have hrP : (r : Set E) ⊆ P := fun v hv => (hq r ⟨hr, hxr⟩ v hv).resolve_right fun hpos =>
      hpos.ne' (h0 _ (Finset.mem_image_of_mem q hv))
    have : r.image q = r := (Finset.image_congr fun v hv => hP v (hrP hv)).trans Finset.image_id
    rw [this]
    exact h.full_vertices r hr hrP

variable (hx : z x = 0) (h₀ : z p₀ = 0) (h₁ : z p₁ = 0) (hyx : y x = 0) (hy₀ : y p₀ = 0)
  (hy₁ : y p₁ = 0) (ha : z a < 0) (hb : 0 < z b) (hb' : 0 < z b')
  (hside : 0 < z b * y a - z a * y b)

omit h in
include hx hb in
/-- The triangle between opposite signs meets the plane in the ray towards the change of sign. -/
theorem exists_eq_add_smul_of_mem_middle {m : E} (hm : m ∈ convexHull ℝ ({x, a, b} : Set E))
    (h₀ : z m = 0) : ∃ e : ℝ, 0 ≤ e ∧ m = x + e • (z b • (a - x) - z a • (b - x)) := by
  obtain ⟨α, β, hα, -, -, rfl⟩ := exists_coords_of_mem_triangle hm
  rw [affine_apply_coords z α β hx] at h₀
  refine ⟨α / z b, div_nonneg hα hb.le, ?_⟩
  have hβ : α / z b * z a = -β := by
    field_simp
    linear_combination h₀
  rw [smul_sub (α / z b), smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne', hβ]
  module

omit h in
include hyx hside in
/-- The ray is on the side of the change of sign. -/
theorem contLinear_ray_pos : 0 < y.contLinear (z b • (a - x) - z a • (b - x)) := by
  rw [map_sub, map_smul, map_smul, affine_contLinear_sub, affine_contLinear_sub, hyx]
  simpa using hside

omit h in
include hx in
/-- The ray is level. -/
theorem contLinear_ray_eq_zero : z.contLinear (z b • (a - x) - z a • (b - x)) = 0 := by
  rw [map_sub, map_smul, map_smul, affine_contLinear_sub, affine_contLinear_sub, hx]
  simp [mul_comm]

include hx h₀ h₁ ha hb hb' in
/-- Near `x` the zeros of the height in the strip are on the core or on the ray. -/
theorem eventually_mem_or_ray : ∀ᶠ m in 𝓝 x, m ∈ K.space → z m = 0 →
    m ∈ P ∨ ∃ e : ℝ, 0 ≤ e ∧ m = x + e • (z b • (a - x) - z a • (b - x)) := by
  filter_upwards [h.near, h.near_core] with m hm hmP hmK h0
  rcases hm.1 hmK with hm | hm | hm | hm
  · exact .inl (hmP.2 (.inl (mem_segment_of_mem_side hx h₀ ha.ne hm h0)))
  · exact .inr (exists_eq_add_smul_of_mem_middle hx hb hm h0)
  · exact .inl (eq_of_mem_of_nonpos hx hb hb' hm h0.le ▸ h.mem_core)
  · exact .inl (hmP.2 (.inr (mem_segment_of_mem_side hx h₁ hb'.ne' hm h0)))

include hyx hy₀ hy₁ ha hb hside in
/-- The ray leaves `x` in the strip and off the core. -/
theorem eventually_ray_mem : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    x + e • (z b • (a - x) - z a • (b - x)) ∈ K.space ∧
      x + e • (z b • (a - x) - z a • (b - x)) ∉ P := by
  have hd : 0 < z b - z a := by linarith
  filter_upwards [eventually_nhdsGT_add_smul (h.near.and h.near_core)
    (z b • (a - x) - z a • (b - x)),
    Ioc_mem_nhdsGT (one_div_pos.2 hd)] with e ⟨hK, hP⟩ he
  refine ⟨hK.2 (.inr (.inl ?_)), fun hmem => ?_⟩
  · have h1 : e * (z b - z a) ≤ 1 := (le_div_iff₀ hd).1 he.2
    convert mem_triangle_of_coords (x := x) (a := a) (b := b) (α := e * z b) (β := -(e * z a))
      (by nlinarith [he.1]) (by nlinarith [he.1]) (by linarith) using 1
    module
  · have h0 : y (x + e • (z b • (a - x) - z a • (b - x))) = 0 := by
      rcases hP.1 hmem with hm | hm
      · exact eq_zero_of_mem_segment hyx hy₀ hm
      · exact eq_zero_of_mem_segment hyx hy₁ hm
    rw [affine_apply_add_smul, hyx, zero_add] at h0
    exact (mul_pos he.1 (contLinear_ray_pos hyx hside)).ne' h0

omit h in
include hx in
/-- A vertex on the ray and a direction above it give a point near the open edge above it. -/
theorem apply_ray_add (e δ : ℝ) (d : E) :
    z (x + e • (z b • (a - x) - z a • (b - x)) + δ • d) = δ * z.contLinear d := by
  rw [affine_apply_add_smul, affine_apply_add_smul, contLinear_ray_eq_zero hx, hx]
  ring

include h₀ h₁ hyx hy₀ hy₁ in
/-- A vertex around `x` on the core is on the lines through its edges. -/
theorem eq_zero_of_mem_core [DecidableEq E] (hx : z x = 0) {r : Finset E} (hr : r ∈ K.faces)
    (hxr : x ∈ r) (hv : v ∈ r) (hvP : v ∈ P) : z v = 0 ∧ y v = 0 := by
  rcases eq_or_ne x v with rfl | hne
  · exact ⟨hx, hyx⟩
  have hf : ({x, v} : Finset E) ∈ K.faces := K.down_closed hr
    (Finset.insert_subset hxr (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)
  obtain ⟨e, hcore, he⟩ := ((eventually_nhdsGT_add_smul h.near_core (v - x)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hm := hcore.1 (h.full_vertices _ hf (by simp [Set.insert_subset_iff, h.mem_core, hvP])
    (openFace_subset_convexHull _ (add_smul_mem_openFace_pair hne he.1 he.2)))
  have key : ∀ l : E →ᴬ[ℝ] ℝ, l x = 0 → l p₀ = 0 → l p₁ = 0 → l v = 0 := fun l hl hl₀ hl₁ => by
    have h0 : l (x + e • (v - x)) = 0 := by
      rcases hm with hm | hm
      exacts [eq_zero_of_mem_segment hl hl₀ hm, eq_zero_of_mem_segment hl hl₁ hm]
    rw [affine_apply_add_smul, affine_contLinear_sub, hl, zero_add, sub_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left he.1.ne'
  exact ⟨key z hx h₀ h₁, key y hyx hy₀ hy₁⟩

include hx h₀ h₁ ha hb hb' in
/-- A vertex around `x` at height zero is on the core or on the ray. -/
theorem mem_or_ray_of_eq_zero [DecidableEq E] {r : Finset E} (hr : r ∈ K.faces) (hxr : x ∈ r)
    (hv : v ∈ r) (h0 : z v = 0) :
    v ∈ P ∨ ∃ c : ℝ, 0 ≤ c ∧ v = x + c • (z b • (a - x) - z a • (b - x)) := by
  rcases eq_or_ne x v with rfl | hne
  · exact .inl h.mem_core
  have hf : ({x, v} : Finset E) ∈ K.faces := K.down_closed hr
    (Finset.insert_subset hxr (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)
  obtain ⟨e, hev, he⟩ := ((eventually_nhdsGT_add_smul (h.eventually_mem_or_ray hx h₀ h₁ ha hb hb')
    (v - x)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hm := add_smul_mem_openFace_pair hne he.1 he.2
  rcases hev (openFace_subset_space hf hm)
      (by rw [affine_apply_add_smul, affine_contLinear_sub, hx, h0]; ring)
    with hP | ⟨c, hc, heq⟩
  · exact .inl (h.full _ hf ⟨_, hm, hP⟩ (subset_convexHull ℝ _ (by simp)))
  · refine .inr ⟨c / e, div_nonneg hc he.1.le, smul_right_injective E he.1.ne' ?_⟩
    show e • v = e • (x + (c / e) • _)
    rw [smul_add, smul_smul, mul_div_cancel₀ _ he.1.ne']
    linear_combination (norm := module) heq

include hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' in
/-- A triangle at `x` with vertices off the core on both sides or at height zero is crossed by
the ray. -/
theorem exists_ray_of_crossed [DecidableEq E] (hvw : ({x, v, w} : Finset E) ∈ K.faces)
    (hvP : v ∉ P) (hwP : w ∉ P) (hv : z v ≤ 0) (hw : 0 ≤ z w) (hlt : z v < z w) :
    ∃ k : ℝ, 0 < k ∧
      z w • (v - x) - z v • (w - x) = k • (z b • (a - x) - z a • (b - x)) := by
  have hxv : x ≠ v := fun e => hvP (e ▸ h.mem_core)
  have hxw : x ≠ w := fun e => hwP (e ▸ h.mem_core)
  rcases hv.eq_or_lt with hv0 | hv0
  · obtain ⟨c, hc, heq⟩ := (h.mem_or_ray_of_eq_zero hx h₀ h₁ ha hb hb' hvw (by simp) (by simp)
      hv0).resolve_left hvP
    have hc' : c ≠ 0 := fun e => hxv (by rw [heq, e, zero_smul, add_zero])
    refine ⟨z w * c, mul_pos (hv0 ▸ hlt) (hc.lt_of_ne hc'.symm), ?_⟩
    rw [hv0, zero_smul, sub_zero, heq, add_sub_cancel_left, smul_smul]
  rcases hw.eq_or_lt with hw0 | hw0
  · obtain ⟨c, hc, heq⟩ := (h.mem_or_ray_of_eq_zero hx h₀ h₁ ha hb hb' hvw (by simp) (by simp)
      hw0.symm).resolve_left hwP
    have hc' : c ≠ 0 := fun e => hxw (by rw [heq, e, zero_smul, add_zero])
    refine ⟨-z v * c, mul_pos (neg_pos.2 hv0) (hc.lt_of_ne hc'.symm), ?_⟩
    rw [← hw0, zero_smul, zero_sub, heq, add_sub_cancel_left, neg_mul, neg_smul, smul_smul]
  have hd : 0 < z w - z v := by linarith
  obtain ⟨e, hev, he⟩ := ((eventually_nhdsGT_add_smul (h.eventually_mem_or_ray hx h₀ h₁ ha hb hb')
    (z w • (v - x) - z v • (w - x))).and (Ioo_mem_nhdsGT (one_div_pos.2 hd))).exists
  have h1 : e * (z w - z v) < 1 := (lt_div_iff₀ hd).1 he.2
  have hm : x + e • (z w • (v - x) - z v • (w - x)) ∈ openFace ({x, v, w} : Finset E) := by
    convert add_smul_mem_openFace_triple hxv hxw (show v ≠ w from fun e => hlt.ne (by rw [e]))
      (α := e * z w) (β := -(e * z v)) (mul_pos he.1 hw0) (by nlinarith [he.1]) (by linarith)
      using 1
    module
  rcases hev (openFace_subset_space hvw hm)
    (by rw [affine_apply_add_smul, map_sub, map_smul, map_smul, affine_contLinear_sub,
          affine_contLinear_sub, hx]
        simp only [smul_eq_mul]; ring) with hP | ⟨c, hc, heq⟩
  · exact absurd (h.eq_zero_of_mem_core h₀ h₁ hyx hy₀ hy₁ hx hvw (by simp) (v := v) (by simp)
      (h.full _ hvw ⟨_, hm, hP⟩ (subset_convexHull ℝ _ (by simp)))).1 hv0.ne
  · refine ⟨c / e, div_pos (hc.lt_of_ne fun hc0 => ?_) he.1, smul_right_injective E he.1.ne' ?_⟩
    · rw [← hc0, zero_smul, add_zero] at heq
      rw [heq] at hm
      have := face_eq_of_mem_openFace hvw h.vertex hm (by rw [openFace_singleton]; rfl)
      have : v ∈ ({x} : Finset E) := this ▸ by simp
      exact hxv (Finset.mem_singleton.1 this).symm
    · show e • _ = e • (c / e) • _
      rw [smul_smul e (c / e), mul_div_cancel₀ _ he.1.ne']
      exact add_left_cancel heq

include hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' hside in
/-- Off `x` the ray has near it only the triangle between opposite signs. -/
theorem eventually_ray_near : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    ∀ᶠ m in 𝓝 (x + e • (z b • (a - x) - z a • (b - x))),
      m ∈ K.space ↔ m ∈ convexHull ℝ {x, a, b} := by
  filter_upwards [eventually_nhdsGT_add_smul h.near.eventually_nhds
    (z b • (a - x) - z a • (b - x)), self_mem_nhdsWithin] with e hev (he : 0 < e)
  set m₀ := x + e • (z b • (a - x) - z a • (b - x)) with hm₀
  have h0 : z m₀ = 0 := by
    rw [hm₀, affine_apply_add_smul, contLinear_ray_eq_zero hx, hx]; ring
  have hy : 0 < y m₀ := by
    rw [hm₀, affine_apply_add_smul, hyx, zero_add]
    exact mul_pos he (contLinear_ray_pos hyx hside)
  have hout : ∀ p q : E, m₀ ∉ convexHull ℝ {x, p, q} → ∀ᶠ m in 𝓝 m₀,
      m ∉ convexHull ℝ {x, p, q} := fun p q hm =>
    ((toFinite ({x, p, q} : Set E)).isClosed_convexHull ℝ).isOpen_compl.eventually_mem hm
  filter_upwards [hev,
    hout p₀ a fun hin => hy.ne' (eq_zero_of_mem_segment hyx hy₀
      (mem_segment_of_mem_side hx h₀ ha.ne hin h0)),
    hout b b' fun hin => hy.ne' (eq_of_mem_of_nonpos hx hb hb' hin h0.le ▸ hyx),
    hout p₁ b' fun hin => hy.ne' (eq_zero_of_mem_segment hyx hy₁
      (mem_segment_of_mem_side hx h₁ hb'.ne' hin h0))] with m hm n₀ n₁ n₂
  rw [hm]
  tauto

omit h in
include hx ha hb in
/-- Above a vertex on a ray that runs in one triangle there is exactly one triangle on the edge
to it. -/
theorem existsUnique_above [DecidableEq E] (hK : K.faces.Finite)
    (hu0 : z b • (a - x) - z a • (b - x) ≠ 0)
    (hnear : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ᶠ m in 𝓝 (x + e • (z b • (a - x) - z a • (b - x))),
      m ∈ K.space ↔ m ∈ convexHull ℝ {x, a, b})
    (hv : ({x, v} : Finset E) ∈ K.faces) {c : ℝ}
    (hc : 0 < c) (hveq : v = x + c • (z b • (a - x) - z a • (b - x))) :
    ∃! w, ({x, v, w} : Finset E) ∈ K.faces ∧ 0 < z w := by
  set u := z b • (a - x) - z a • (b - x) with hu
  have hxv : x ≠ v := fun e => smul_ne_zero hc.ne' hu0 (add_eq_left.1 (hveq.symm.trans e.symm))
  have hzv : z v = 0 := by rw [hveq, affine_apply_add_smul, hu, contLinear_ray_eq_zero hx, hx]; ring
  obtain ⟨e, heV, he⟩ := (hnear.and
    (Ioo_mem_nhdsGT (show 0 < min c (1 / (z b - z a)) from
      lt_min hc (one_div_pos.2 (by linarith))))).exists
  have hec : e < c := he.2.trans_le (min_le_left _ _)
  have he₁ : e * (z b - z a) < 1 :=
    (lt_div_iff₀ (by linarith)).1 (he.2.trans_le (min_le_right _ _))
  have hm : x + e • u ∈ openFace ({x, v} : Finset E) := by
    convert add_smul_mem_openFace_pair hxv (α := e / c) (div_pos he.1 hc)
      ((div_lt_one hc).2 hec) using 1
    rw [hveq, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hc.ne']
  obtain ⟨U, hU, hmU, hstar⟩ := exists_star_nhds hK hv hm
  -- a triangle above
  have hex : ∃ w, ({x, v, w} : Finset E) ∈ K.faces ∧ 0 < z w := by
    obtain ⟨δ, ⟨hδU, hδV⟩, hδ⟩ := (((eventually_nhdsGT_add_smul (hU.mem_nhds hmU) (b - x)).and
      (eventually_nhdsGT_add_smul heV (b - x))).and
      (Ioc_mem_nhdsGT (sub_pos.2 he₁))).exists
    have hK : x + e • u + δ • (b - x) ∈ K.space := by
      refine hδV.2 ?_
      convert mem_triangle_of_coords (x := x) (a := a) (b := b) (α := e * z b)
        (β := δ - e * z a) (mul_nonneg he.1.le hb.le) (by nlinarith [hδ.1, he.1])
        (by linarith [hδ.2]) using 1
      rw [hu]
      module
    obtain ⟨t, ht, hvt, hmt⟩ := hstar _ ⟨hK, hδU⟩
    have hzm : 0 < z (x + e • u + δ • (b - x)) := by
      rw [hu, apply_ray_add hx, affine_contLinear_sub, hx, sub_zero]
      exact mul_pos hδ.1 hb
    obtain ⟨w, hwt, hzw⟩ : ∃ w ∈ t, 0 < z w := by
      obtain ⟨f, hf, hf₁, hfe⟩ := hmt
      rw [← hfe, affine_sum_smul z hf₁] at hzm
      obtain ⟨w, hwt, hw⟩ := Finset.exists_lt_of_sum_lt
        (f := fun _ => (0 : ℝ)) (by simpa using hzm)
      exact ⟨w, hwt, pos_of_mul_pos_right hw (hf w hwt).le⟩
    have hwx : w ≠ x := fun e => by rw [e, hx] at hzw; exact lt_irrefl _ hzw
    have hwv : w ≠ v := fun e => by rw [e, hzv] at hzw; exact lt_irrefl _ hzw
    refine ⟨w, K.down_closed ht ?_ (Finset.insert_nonempty _ _), hzw⟩
    simp [Finset.insert_subset_iff, hvt (Finset.mem_insert_self x _),
      hvt (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)), hwt]
  -- its direction over the ray
  have hdir : ∀ w, ({x, v, w} : Finset E) ∈ K.faces → 0 < z w →
      ∃ A : ℝ, w - x = A • u + (z w / z b) • (b - x) := by
    intro w hw hzw
    obtain ⟨δ, hδV, hδ⟩ := ((eventually_nhdsGT_add_smul heV (w - x)).and
      (Ioo_mem_nhdsGT (show 0 < 1 - e / c from sub_pos.2 ((div_lt_one hc).2 hec)))).exists
    have hδm : x + e • u + δ • (w - x) ∈ openFace ({x, v, w} : Finset E) := by
      convert add_smul_mem_openFace_triple hxv
        (show x ≠ w from fun e => by rw [← e, hx] at hzw; exact lt_irrefl _ hzw)
        (show v ≠ w from fun e => by rw [← e, hzv] at hzw; exact lt_irrefl _ hzw)
        (α := e / c) (β := δ) (div_pos he.1 hc) hδ.1 (by linarith [hδ.2]) using 1
      rw [hveq, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hc.ne']
    obtain ⟨α, β, -, -, -, heq⟩ := exists_coords_of_mem_triangle
      (hδV.1 (openFace_subset_space hw hδm))
    have hz := congrArg z heq
    rw [hu, apply_ray_add hx, affine_contLinear_sub, hx, sub_zero,
      affine_apply_coords z α β hx] at hz
    refine ⟨(α / z b - e) / δ, smul_right_injective E hδ.1.ne' ?_⟩
    show δ • (w - x) = δ • _
    have hs : β = δ * (z w / z b) - α / z b * z a := by
      field_simp
      linear_combination -hz
    have hs' : α = α / z b * z b := (div_mul_cancel₀ _ hb.ne').symm
    rw [smul_add δ, smul_smul, smul_smul, mul_div_cancel₀ _ hδ.1.ne']
    linear_combination (norm := skip) heq
    rw [hu, hs]
    nth_rw 1 [hs']
    module
  obtain ⟨w, hw, hzw⟩ := hex
  refine ⟨w, ⟨hw, hzw⟩, fun w' ⟨hw', hzw'⟩ => ?_⟩
  obtain ⟨A, hA⟩ := hdir w hw hzw
  obtain ⟨A', hA'⟩ := hdir w' hw' hzw'
  set k := z w' / z w with hk
  have hk0 : 0 < k := div_pos hzw' hzw
  have hrel : w' - x = (A' - k * A) • u + k • (w - x) := by
    rw [hA, hA', smul_add, smul_smul, smul_smul, hk, ← mul_div_assoc, div_mul_cancel₀ _ hzw.ne']
    module
  have hne : ∀ {w}, 0 < z w → x ≠ w ∧ v ≠ w := fun hw =>
    ⟨fun e => by rw [← e, hx] at hw; exact lt_irrefl _ hw,
      fun e => by rw [← e, hzv] at hw; exact lt_irrefl _ hw⟩
  have hec' : e / c < 1 := (div_lt_one hc).2 hec
  obtain ⟨δ, hδ0, hδ₁, hδ₂, hδ₃⟩ : ∃ δ : ℝ, 0 < δ ∧ e / c + δ < 1 ∧
      0 < e / c + δ * (A' - k * A) / c ∧ e / c + δ * (A' - k * A) / c + δ * k < 1 := by
    have h₁ : ∀ᶠ δ in 𝓝 (0 : ℝ), e / c + δ < 1 :=
      (show Continuous fun δ : ℝ => e / c + δ by fun_prop).continuousAt.eventually_lt_const
        (by simpa using hec')
    have h₂ : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < e / c + δ * (A' - k * A) / c :=
      (show Continuous fun δ : ℝ => e / c + δ * (A' - k * A) / c by
        fun_prop).continuousAt.eventually_const_lt (by simpa using div_pos he.1 hc)
    have h₃ : ∀ᶠ δ in 𝓝 (0 : ℝ), e / c + δ * (A' - k * A) / c + δ * k < 1 :=
      (show Continuous fun δ : ℝ => e / c + δ * (A' - k * A) / c + δ * k by
        fun_prop).continuousAt.eventually_lt_const (by simpa using hec')
    obtain ⟨δ, hδ, hδ0⟩ := (((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0)).exists
    exact ⟨δ, hδ0, hδ⟩
  have heq : x + (e / c) • (v - x) + δ • (w' - x) =
      x + (e / c + δ * (A' - k * A) / c) • (v - x) + (δ * k) • (w - x) := by
    rw [hrel, hveq, add_sub_cancel_left, smul_smul, smul_smul, add_mul, div_mul_cancel₀ _ hc.ne',
      div_mul_cancel₀ _ hc.ne']
    module
  have := face_eq_of_mem_openFace hw' hw
    (heq ▸ add_smul_mem_openFace_triple hxv (hne hzw').1 (hne hzw').2 (div_pos he.1 hc) hδ0 hδ₁)
    (add_smul_mem_openFace_triple hxv (hne hzw).1 (hne hzw).2 hδ₂ (mul_pos hδ0 hk0) hδ₃)
  have hmem : w' ∈ ({x, v, w} : Finset E) := this ▸ by simp
  simpa [(hne hzw').1.symm, (hne hzw').2.symm] using hmem

include hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' in
/-- A triangle at `x` crossed by the plane holds the start of the ray. -/
theorem eventually_mem_openFace_of_crossed [DecidableEq E]
    (hvw : ({x, v, w} : Finset E) ∈ K.faces) (hvP : v ∉ P) (hwP : w ∉ P) (hv : z v < 0)
    (hw : 0 < z w) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
      x + e • (z b • (a - x) - z a • (b - x)) ∈ openFace ({x, v, w} : Finset E) := by
  obtain ⟨k, hk, hku⟩ := h.exists_ray_of_crossed hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' hvw hvP hwP hv.le
    hw.le
    (hv.trans hw)
  have hd : 0 < z w - z v := by linarith
  filter_upwards [Ioo_mem_nhdsGT (show 0 < k / (z w - z v) from div_pos hk hd)] with e he
  have h1 : e / k * (z w - z v) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hk]
    exact (lt_div_iff₀ hd).1 he.2
  convert add_smul_mem_openFace_triple (show x ≠ v from fun e => hvP (e ▸ h.mem_core))
    (show x ≠ w from fun e => hwP (e ▸ h.mem_core))
    (show v ≠ w from fun e => (hv.trans hw).ne (by rw [e])) (α := e / k * z w)
    (β := -(e / k * z v)) (mul_pos (div_pos he.1 hk) hw) (by nlinarith [div_pos he.1 hk])
    (by linarith) using 1
  rw [show e • (z b • (a - x) - z a • (b - x)) = (e / k) • k • (z b • (a - x) - z a • (b - x)) by
    rw [smul_smul, div_mul_cancel₀ _ hk.ne'], ← hku]
  module

include hx h₀ h₁ ha hb hb' in
/-- A vertex around `x` off the core at height zero holds the start of the ray in its edge. -/
theorem eventually_mem_openFace_of_eq_zero [DecidableEq E] {r : Finset E} (hr : r ∈ K.faces)
    (hxr : x ∈ r) (hv : v ∈ r) (hvP : v ∉ P) (h0 : z v = 0) :
    ({x, v} : Finset E) ∈ K.faces ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ),
      x + e • (z b • (a - x) - z a • (b - x)) ∈ openFace ({x, v} : Finset E) := by
  obtain ⟨c, hc, heq⟩ := (h.mem_or_ray_of_eq_zero hx h₀ h₁ ha hb hb' hr hxr hv h0).resolve_left hvP
  have hxv : x ≠ v := fun e => hvP (e ▸ h.mem_core)
  have hc : 0 < c := hc.lt_of_ne fun e => hxv (by simp [heq, ← e])
  refine ⟨K.down_closed hr (Finset.insert_subset hxr (Finset.singleton_subset_iff.2 hv))
    (Finset.insert_nonempty _ _), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hc] with e he
  convert add_smul_mem_openFace_pair hxv (α := e / c) (div_pos he.1 hc) ((div_lt_one hc).2 he.2)
    using 1
  rw [heq, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hc.ne']

include hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' hside in
/-- **A change of side.** Where the spokes change their side of the plane, every moved strip with
no vertex left on the plane off the core meets the plane near `x` in the core and one ray, on the
side of the segment between the spokes. -/
theorem eventually_exists_ray [DecidableEq E] :
    ∀ᶠ q in 𝓝 (id : E → E), (∀ v ∈ P, q v = v) →
      (∀ r ∈ K.faces, x ∈ r → ∀ v ∈ r, v ∉ P → z (q v) ≠ 0) →
      ∀ K' : Geometry.SimplicialComplex ℝ E, K'.faces.Finite →
      (∀ r ∈ K.faces, x ∈ r → r.image q ∈ K'.faces) →
      (∀ s ∈ K'.faces, x ∈ s → ∃ r ∈ K.faces, x ∈ r ∧ s = r.image q) →
      ∃ u, 0 < y.contLinear u ∧ z.contLinear u = 0 ∧
        (∀ᶠ m in 𝓝 x, m ∈ K'.space → z m = 0 → m ∈ P ∨ ∃ e : ℝ, 0 ≤ e ∧ m = x + e • u) ∧
        ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • u ∈ K'.space := by
  have hsign : ∀ r ∈ {r ∈ K.faces | x ∈ r}, ∀ v ∈ r, ∀ᶠ q in 𝓝 (id : E → E),
      (z v < 0 → z (q v) < 0) ∧ (0 < z v → 0 < z (q v)) := fun r _ v _ => by
    have hc : Continuous fun q : E → E => z (q v) := z.continuous.comp (continuous_apply v)
    rcases lt_trichotomy (z v) 0 with h' | h' | h'
    · exact (hc.continuousAt.eventually_lt_const (show z ((id : E → E) v) < 0 from h')).mono
        fun q hq => ⟨fun _ => hq, fun hp => absurd h' hp.not_gt⟩
    · exact .of_forall fun q => ⟨fun hn => absurd h' hn.ne, fun hp => absurd h' hp.ne'⟩
    · exact (hc.continuousAt.eventually_const_lt (show 0 < z ((id : E → E) v) from h')).mono
        fun q hq => ⟨fun hn => absurd h' hn.not_gt, fun _ => hq⟩
  have hray : ∀ r ∈ {r ∈ K.faces | x ∈ r}, ∀ v ∈ r, ∀ w ∈ r, ∀ᶠ q in 𝓝 (id : E → E),
      r = {x, v, w} → v ∉ P → w ∉ P → z v ≤ 0 → 0 ≤ z w → z v < z w →
        0 < y.contLinear (z (q w) • (q v - x) - z (q v) • (q w - x)) := fun r hr v _ w _ => by
    by_cases hp : r = {x, v, w} ∧ v ∉ P ∧ w ∉ P ∧ z v ≤ 0 ∧ 0 ≤ z w ∧ z v < z w
    · obtain ⟨hrvw, hvP, hwP, hv, hw, hlt⟩ := hp
      obtain ⟨k, hk, hku⟩ := h.exists_ray_of_crossed hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' (hrvw ▸ hr.1)
        hvP hwP hv hw hlt
      have hpos : 0 < y.contLinear (z ((id : E → E) w) • ((id : E → E) v - x) -
          z ((id : E → E) v) • ((id : E → E) w - x)) := by
        rw [id, id, hku, map_smul]
        exact mul_pos hk (contLinear_ray_pos hyx hside)
      refine ((show Continuous fun q : E → E =>
        y.contLinear (z (q w) • (q v - x) - z (q v) • (q w - x)) from
          y.contLinear.continuous.comp ((((z.continuous.comp (continuous_apply w)).smul
            ((continuous_apply v).sub continuous_const))).sub
            (((z.continuous.comp (continuous_apply v)).smul
              ((continuous_apply w).sub continuous_const))))).continuousAt.eventually_const_lt
        hpos).mono fun q hq _ _ _ _ _ _ => hq
    · exact .of_forall fun q h1 h2 h3 h4 h5 h6 => absurd ⟨h1, h2, h3, h4, h5, h6⟩ hp
  filter_upwards [(h.finite.sep _).eventually_all.2 fun r hr => r.eventually_all.2 (hsign r hr),
    (h.finite.sep _).eventually_all.2 fun r hr => r.eventually_all.2 fun v hv =>
      r.eventually_all.2 (hray r hr v hv)] with q hq hqu hP hne K' hK' hto hfrom
  have hqx : q x = x := hP x h.mem_core
  -- the vertices with a sign
  have hoff : ∀ r ∈ K.faces, x ∈ r → ∀ v ∈ r, z (q v) ≠ 0 → v ∉ P := fun r hr hxr v hv hzv hvP =>
    hzv (by rw [hP v hvP, (h.eq_zero_of_mem_core h₀ h₁ hyx hy₀ hy₁ hx hr hxr hv hvP).1])
  have hneg : ∀ r ∈ K.faces, x ∈ r → ∀ v ∈ r, z (q v) < 0 → z v ≤ 0 := fun r hr hxr v hv hzv =>
    not_lt.1 fun h' => hzv.not_gt ((hq r ⟨hr, hxr⟩ v hv).2 h')
  have hpos : ∀ r ∈ K.faces, x ∈ r → ∀ v ∈ r, 0 < z (q v) → 0 ≤ z v := fun r hr hxr v hv hzv =>
    not_lt.1 fun h' => hzv.not_gt ((hq r ⟨hr, hxr⟩ v hv).1 h')
  have hcross : ∀ r ∈ K.faces, x ∈ r → IsCrossed (fun v => z (q v)) r → ∃ v w,
      r = {x, v, w} ∧ z (q v) < 0 ∧ 0 < z (q w) := by
    rintro r hr hxr ⟨⟨w, hw, hzw⟩, v, hv, hzv⟩
    have hxv : x ≠ v := fun e => by simp [← e, hqx, hx] at hzv
    have hxw : x ≠ w := fun e => by simp [← e, hqx, hx] at hzw
    have hvw : v ≠ w := fun e => by subst e; exact lt_asymm hzv hzw
    refine ⟨v, w, (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hxr, hv, hw])
      ?_).symm, hzv, hzw⟩
    rw [Finset.card_insert_of_notMem (by simp [hxv, hxw]), Finset.card_pair hvw]
    exact h.card_le r hr hxr
  -- two faces at the start of the ray are equal
  have hsame : ∀ {r s : Finset E}, r ∈ K.faces → s ∈ K.faces →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • (z b • (a - x) - z a • (b - x)) ∈ openFace r) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • (z b • (a - x) - z a • (b - x)) ∈ openFace s) → r = s :=
    fun hr hs h₁ h₂ => (h₁.and h₂).exists.elim fun e he => face_eq_of_mem_openFace hr hs he.1 he.2
  obtain ⟨v, w, hvw, hv, hw, huniq⟩ : ∃ v w, ({x, v, w} : Finset E) ∈ K.faces ∧ z (q v) < 0 ∧
      0 < z (q w) ∧
      ∀ r ∈ K.faces, x ∈ r → IsCrossed (fun v => z (q v)) r → r = {x, v, w} := by
    by_cases hex : ∃ r ∈ K.faces, x ∈ r ∧ ∃ v ∈ r, v ∉ P ∧ z v = 0
    · -- a vertex on the ray
      obtain ⟨r₀, hr₀, hxr₀, v₀, hv₀, hv₀P, hz₀⟩ := hex
      obtain ⟨hf₀, hstart⟩ := h.eventually_mem_openFace_of_eq_zero hx h₀ h₁ ha hb hb'
        hr₀ hxr₀ hv₀ hv₀P hz₀
      obtain ⟨c, hc, heq⟩ :=
        (h.mem_or_ray_of_eq_zero hx h₀ h₁ ha hb hb' hr₀ hxr₀ hv₀ hz₀).resolve_left hv₀P
      have hc : 0 < c := hc.lt_of_ne fun e => hv₀P (by simpa [heq, ← e] using h.mem_core)
      have honly : ∀ r ∈ K.faces, x ∈ r → ∀ v ∈ r, v ∉ P → z v = 0 → v = v₀ :=
        fun r hr hxr v hv hvP hzv => by
          obtain ⟨hf, hst⟩ := h.eventually_mem_openFace_of_eq_zero hx h₀ h₁ ha hb hb'
            hr hxr hv hvP hzv
          have hmem : v ∈ ({x, v₀} : Finset E) := hsame hf hf₀ hst hstart ▸ by simp
          simpa [show v ≠ x from fun e => hvP (e ▸ h.mem_core)] using hmem
      have hhas : ∀ r ∈ K.faces, x ∈ r → ∀ v w, r = {x, v, w} → z (q v) < 0 → 0 < z (q w) →
          v = v₀ ∧ 0 < z w ∨ w = v₀ ∧ z v < 0 := by
        intro r hr hxr v w hrvw hzv hzw
        have hvr : v ∈ r := by simp [hrvw]
        have hwr : w ∈ r := by simp [hrvw]
        have hvP := hoff r hr hxr v hvr hzv.ne
        have hwP := hoff r hr hxr w hwr hzw.ne'
        rcases (hneg r hr hxr v hvr hzv).eq_or_lt with hv' | hv'
        · obtain rfl := honly r hr hxr v hvr hvP hv'
          refine .inl ⟨rfl, (hpos r hr hxr w hwr hzw).lt_of_ne fun hw' => ?_⟩
          rw [honly r hr hxr w hwr hwP hw'.symm] at hzw
          exact lt_asymm hzv hzw
        · rcases (hpos r hr hxr w hwr hzw).eq_or_lt with hw' | hw'
          · exact .inr ⟨honly r hr hxr w hwr hwP hw'.symm, hv'⟩
          · have := hsame (hrvw ▸ hr) hf₀ (h.eventually_mem_openFace_of_crossed hx h₀ h₁ hyx hy₀
              hy₁ ha hb hb' (hrvw ▸ hr) hvP hwP hv' hw') hstart
            have hmem : v ∈ ({x, v₀} : Finset E) := this ▸ by simp
            rcases Finset.mem_insert.1 hmem with rfl | hmem
            · exact absurd h.mem_core hvP
            · exact absurd (Finset.mem_singleton.1 hmem ▸ hz₀) hv'.ne
      have hu0 : z b • (a - x) - z a • (b - x) ≠ 0 := fun e => by
        simpa [e] using (contLinear_ray_pos (z := z) hyx hside)
      have hnear := h.eventually_ray_near hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' hside
      rcases lt_or_gt_of_ne (hne r₀ hr₀ hxr₀ v₀ hv₀ hv₀P) with hs | hs
      · obtain ⟨w, ⟨hw, hzw⟩, huw⟩ := existsUnique_above hx ha hb h.finite hu0 hnear hf₀ hc heq
        refine ⟨v₀, w, hw, hs, (hq _ ⟨hw, by simp⟩ w (by simp)).2 hzw, fun r hr hxr hcr => ?_⟩
        obtain ⟨v', w', hrvw, hzv', hzw'⟩ := hcross r hr hxr hcr
        rcases hhas r hr hxr v' w' hrvw hzv' hzw' with ⟨rfl, hw'⟩ | ⟨rfl, -⟩
        · rw [hrvw, huw w' ⟨hrvw ▸ hr, hw'⟩]
        · exact absurd hzw' hs.not_gt
      · have hflip : (-z) a • (b - x) - (-z) b • (a - x) = z b • (a - x) - z a • (b - x) := by
          simp only [ContinuousAffineMap.neg_apply]; module
        obtain ⟨w, ⟨hw, hzw⟩, huw⟩ := existsUnique_above (z := -z) (a := b) (b := a)
          (by simp [hx]) (by simpa using hb) (by simpa using ha) h.finite (by rwa [hflip])
          (by rw [hflip, Set.pair_comm b a]; exact hnear) hf₀ hc (by rwa [hflip])
        rw [ContinuousAffineMap.neg_apply, neg_pos] at hzw
        refine ⟨w, v₀, Finset.pair_comm v₀ w ▸ hw, (hq _ ⟨hw, by simp⟩ w (by simp)).1 hzw, hs,
          fun r hr hxr hcr => ?_⟩
        obtain ⟨v', w', hrvw, hzv', hzw'⟩ := hcross r hr hxr hcr
        rcases hhas r hr hxr v' w' hrvw hzv' hzw' with ⟨rfl, -⟩ | ⟨rfl, hv'⟩
        · exact absurd hzv' hs.not_gt
        · rw [hrvw, huw v' ⟨Finset.pair_comm v' w' ▸ hrvw ▸ hr, by simpa using hv'⟩]
    · push Not at hex
      obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds h.finite h.vertex
        (show x ∈ openFace ({x} : Finset E) by rw [openFace_singleton]; rfl)
      obtain ⟨e, ⟨hmK, hmP⟩, hmU⟩ := ((h.eventually_ray_mem hyx hy₀ hy₁ ha hb hside).and
        (eventually_nhdsGT_add_smul (hU.mem_nhds hxU) (z b • (a - x) - z a • (b - x)))).exists
      obtain ⟨t, ht, hxt, hmt⟩ := hstar _ ⟨hmK, hmU⟩
      have hxt : x ∈ t := hxt (Finset.mem_singleton_self x)
      have hm0 : z (x + e • (z b • (a - x) - z a • (b - x))) = 0 := by
        rw [affine_apply_add_smul, contLinear_ray_eq_zero hx, hx]; ring
      have hct : IsCrossed z t := by
        by_contra hct
        rw [IsCrossed, not_and_or] at hct
        push Not at hct
        exact hmP (h.full_vertices t ht (fun v hv => not_not.1 fun hvP => hex t ht hxt v hv hvP
          (forall_eq_zero_of_mem_openFace hmt hm0 hct.symm v hv))
          (openFace_subset_convexHull t hmt))
      obtain ⟨⟨w, hw, hzw⟩, v, hv, hzv⟩ := hct
      have hzw' := (hq t ⟨ht, hxt⟩ w hw).2 hzw
      have hzv' := (hq t ⟨ht, hxt⟩ v hv).1 hzv
      obtain ⟨v', w', htvw, hv', hw'⟩ := hcross t ht hxt ⟨⟨w, hw, hzw'⟩, v, hv, hzv'⟩
      have strict : ∀ r ∈ K.faces, x ∈ r → ∀ v w, r = {x, v, w} → z (q v) < 0 → 0 < z (q w) →
          ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • (z b • (a - x) - z a • (b - x)) ∈ openFace r := by
        intro r hr hxr v w hrvw hzv hzw
        have hvr : v ∈ r := by simp [hrvw]
        have hwr : w ∈ r := by simp [hrvw]
        have hvP := hoff r hr hxr v hvr hzv.ne
        have hwP := hoff r hr hxr w hwr hzw.ne'
        exact hrvw ▸ h.eventually_mem_openFace_of_crossed hx h₀ h₁ hyx hy₀ hy₁ ha hb hb' (hrvw ▸ hr)
          hvP hwP ((hneg r hr hxr v hvr hzv).lt_of_ne (hex r hr hxr v hvr hvP))
          ((hpos r hr hxr w hwr hzw).lt_of_ne (hex r hr hxr w hwr hwP).symm)
      refine ⟨v', w', htvw ▸ ht, hv', hw', fun r hr hxr hcr => ?_⟩
      obtain ⟨v'', w'', hrvw, hv'', hw''⟩ := hcross r hr hxr hcr
      exact htvw ▸ hsame hr ht (strict r hr hxr v'' w'' hrvw hv'' hw'')
        (strict t ht hxt v' w' htvw hv' hw')
  have hxvw : x ∈ ({x, v, w} : Finset E) := by simp
  have himage : ({x, v, w} : Finset E).image q = {x, q v, q w} := by simp [hqx]
  have hvP := hoff _ hvw hxvw v (by simp) hv.ne
  have hwP := hoff _ hvw hxvw w (by simp) hw.ne'
  have hle := hneg _ hvw hxvw v (by simp) hv
  have hge := hpos _ hvw hxvw w (by simp) hw
  have hlt : z v < z w := (hle.trans hge).lt_of_ne fun he => by
    obtain ⟨hf, hst⟩ := h.eventually_mem_openFace_of_eq_zero hx h₀ h₁ ha hb hb' hvw hxvw
      (v := v) (by simp) hvP (le_antisymm hle (he ▸ hge))
    obtain ⟨hf', hst'⟩ := h.eventually_mem_openFace_of_eq_zero hx h₀ h₁ ha hb hb' hvw hxvw
      (v := w) (by simp) hwP (le_antisymm (he ▸ hle) hge)
    have hmem : v ∈ ({x, w} : Finset E) := hsame hf hf' hst hst' ▸ by simp
    rcases Finset.mem_insert.1 hmem with rfl | hmem
    · exact hvP h.mem_core
    · exact lt_asymm (Finset.mem_singleton.1 hmem ▸ hv) hw
  have hdir : z.contLinear (z (q w) • (q v - x) - z (q v) • (q w - x)) = 0 := by
    rw [map_sub, map_smul, map_smul, affine_contLinear_sub, affine_contLinear_sub, hx]
    simp [mul_comm]
  refine ⟨z (q w) • (q v - x) - z (q v) • (q w - x),
    hqu _ ⟨hvw, hxvw⟩ v (by simp) w (by simp) rfl hvP hwP hle hge hlt, hdir,
    eventually_mem_or_ray_of_crossed hK' hx (himage ▸ hto _ hvw hxvw) hv hw
      (fun s hs hxs hcs => ?_) fun s hs hxs h0 => ?_⟩
  · obtain ⟨r, hr, hxr, rfl⟩ := hfrom s hs hxs
    obtain ⟨⟨_, hqw, hzw'⟩, _, hqv, hzv'⟩ := hcs
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hqw
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hqv
    rw [huniq r hr hxr ⟨⟨w', hw', hzw'⟩, v', hv', hzv'⟩, himage]
  · obtain ⟨r, hr, hxr, rfl⟩ := hfrom s hs hxs
    have hrP : (r : Set E) ⊆ P := fun v hv => not_not.1 fun hvP =>
      hne r hr hxr v hv hvP (h0 _ (Finset.mem_image_of_mem q hv))
    have : r.image q = r := (Finset.image_congr fun v hv => hP v (hrP hv)).trans Finset.image_id
    rw [this]
    exact h.full_vertices r hr hrP

end IsStripVertex

end Canon.Flyping
