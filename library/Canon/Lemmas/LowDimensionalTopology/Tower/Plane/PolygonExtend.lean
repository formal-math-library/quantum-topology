/-
The edgewise linear map between two polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Polygon

/-!
# The edgewise linear map of two simple polygons

Two simple polygons with the same number of vertices are related by the edgewise linear map, which
is continuous on the first polygon and has one affine piece on each edge.

## Main results

* `LowDimensionalTopology.Tower.Plane.exists_param`: **the edgewise linear map**.
-/

open Set Jordan

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

variable {m : ℕ} {v w : ℕ → ℂ}

/-- A point of an edge lies on the same half open edge of every polygon of that period. -/
theorem exists_edgeAt_normal (hm : 0 < m) (l : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ a < m, ∃ t ∈ Ico (0 : ℝ) 1, ∀ u : ℕ → ℂ, IsSimple m u → edgeAt u l s = edgeAt u a t := by
  rcases hs.2.lt_or_eq with h | h
  · refine ⟨l % m, Nat.mod_lt _ hm, s, ⟨hs.1, h⟩, fun u hu => ?_⟩
    simp only [edgeAt, hu.apply_mod, hu.apply_congr (Nat.mod_add_mod l m 1)]
  · refine ⟨(l + 1) % m, Nat.mod_lt _ hm, 0, ⟨le_rfl, one_pos⟩, fun u hu => ?_⟩
    simp [edgeAt, h, hu.apply_mod]

/-- The points of a segment are the points at parameters of the edge. -/
theorem exists_edgeAt_of_mem {x : ℂ} {l : ℕ} (h : x ∈ segment ℝ (v l) (v (l + 1))) :
    ∃ s ∈ Icc (0 : ℝ) 1, edgeAt v l s = x := by
  rw [segment_eq_image] at h
  exact h

/-- The point at a parameter of an edge lies on the edge. -/
theorem edgeAt_mem_segment (l : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeAt v l s ∈ segment ℝ (v l) (v (l + 1)) := by
  rw [segment_eq_image]
  exact ⟨s, hs, rfl⟩

/-- **The edgewise linear map** between two polygons. -/
theorem exists_param (hv : IsSimple m v) (hw : IsSimple m w) :
    ∃ P : ℂ → ℂ, ContinuousOn P (chain v 0 m) ∧ HasPiecesOn m P (chain v 0 m) ∧
      MapsTo P (chain v 0 m) (chain w 0 m) ∧
        ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, P (edgeAt v l s) = edgeAt w l s := by
  classical
  have hm : 0 < m := by have := hv.three_le; omega
  let P : ℂ → ℂ := fun z =>
    if h : ∃ p : ℕ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 ∧ edgeAt v p.1 p.2 = z then
      edgeAt w h.choose.1 h.choose.2
    else 0
  have hP : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, P (edgeAt v l s) = edgeAt w l s := by
    intro l s hs
    have h : ∃ p : ℕ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 ∧ edgeAt v p.1 p.2 = edgeAt v l s :=
      ⟨(l, s), hs, rfl⟩
    obtain ⟨hp, heq⟩ := h.choose_spec
    obtain ⟨a, ha, t, ht, hu⟩ := exists_edgeAt_normal hm h.choose.1 hp
    obtain ⟨a', ha', t', ht', hu'⟩ := exists_edgeAt_normal hm l hs
    rw [hu v hv, hu' v hv] at heq
    obtain ⟨rfl, rfl⟩ := hv.eq_of_edgeAt a ha a' ha' t ht t' ht' heq
    simp only [P, dif_pos h]
    rw [hu w hw, hu' w hw]
  let A : ℕ → ℂ →ᵃ[ℝ] ℂ := fun l =>
    (LinearMap.mulRight ℝ ((w (l + 1) - w l) / (v (l + 1) - v l))).toAffineMap +
      AffineMap.const ℝ ℂ (w l - v l * ((w (l + 1) - w l) / (v (l + 1) - v l)))
  have hA : ∀ l, EqOn P (A l) (segment ℝ (v l) (v (l + 1))) := by
    intro l x hx
    obtain ⟨s, hs, rfl⟩ := exists_edgeAt_of_mem hx
    have hne : v (l + 1) - v l ≠ 0 := sub_ne_zero.2 (hv.apply_ne_succ l).symm
    rw [hP l s hs]
    simp only [A, edgeAt, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.mulRight_apply, AffineMap.coe_const, Function.const_apply, Complex.real_smul]
    push_cast
    field_simp
    ring
  refine ⟨P, ?_, ⟨fun i => A i, fun x hx => ?_⟩, fun x hx => ?_, hP⟩
  · rw [show chain v 0 m = ⋃ l : Fin m, segment ℝ (v l) (v (l + 1)) from Set.ext fun x =>
      ⟨fun hx => by
        obtain ⟨l, -, hl, hx⟩ := mem_chain.1 hx
        exact mem_iUnion.2 ⟨⟨l, hl⟩, hx⟩,
      fun hx => by
        obtain ⟨l, hx⟩ := mem_iUnion.1 hx
        exact mem_chain.2 ⟨l, Nat.zero_le _, l.isLt, hx⟩⟩]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun l => ?_) fun l =>
      (A l).continuous_of_finiteDimensional.continuousOn.congr (hA l)
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  · obtain ⟨l, -, hl, hx⟩ := mem_chain.1 hx
    exact ⟨⟨l, hl⟩, hA l hx⟩
  · obtain ⟨l, -, hl, hxl⟩ := mem_chain.1 hx
    obtain ⟨s, hs, rfl⟩ := exists_edgeAt_of_mem hxl
    rw [hP l s hs]
    exact mem_chain.2 ⟨l, Nat.zero_le _, hl, edgeAt_mem_segment l hs⟩

end LowDimensionalTopology.Tower.Plane
