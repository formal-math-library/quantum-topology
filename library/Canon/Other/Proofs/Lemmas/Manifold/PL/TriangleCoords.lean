import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# Coordinates at a corner of a triangle

The points of a triangle are a corner plus combinations of its two sides there, affine functions
are linear in these coordinates, and positive coordinates give the open triangle.
-/

open Set Filter
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x a b v w : E} {l : E →ᴬ[ℝ] ℝ}

/-- An affine function at a point pushed off another. -/
theorem affine_apply_add_smul (l : E →ᴬ[ℝ] ℝ) (x d : E) (e : ℝ) :
    l (x + e • d) = l x + e * l.contLinear d := by
  have h := l.map_vadd x (e • d)
  simp only [vadd_eq_add, map_smul, smul_eq_mul] at h
  rw [add_comm x, h, add_comm]

/-- The linear part of an affine function on a difference. -/
theorem affine_contLinear_sub (l : E →ᴬ[ℝ] ℝ) (v w : E) : l.contLinear (v - w) = l v - l w :=
  l.contLinear_map_vsub v w

/-- The points of a triangle in coordinates at one of its corners. -/
theorem exists_coords_of_mem_triangle {m : E} (hm : m ∈ convexHull ℝ ({x, a, b} : Set E)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ m = x + α • (a - x) + β • (b - x) := by
  refine (convexHull_min (t := {m | ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧
    m = x + α • (a - x) + β • (b - x)}) ?_ ?_) hm
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  · rintro _ ⟨α, β, hα, hβ, h₁, rfl⟩ _ ⟨α', β', hα', hβ', h₁', rfl⟩ c d hc hd hcd
    refine ⟨c * α + d * α', c * β + d * β', by positivity, by positivity, by nlinarith, ?_⟩
    obtain rfl : d = 1 - c := by linarith
    module

/-- A point with such coordinates is in the triangle. -/
theorem mem_triangle_of_coords {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β ≤ 1) :
    x + α • (a - x) + β • (b - x) ∈ convexHull ℝ ({x, a, b} : Set E) := by
  have hmem := (convex_convexHull ℝ ({x, a, b} : Set E))
  rcases (add_nonneg hα hβ).eq_or_lt with h₀ | h₀
  · obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 := ⟨by linarith, by linarith⟩
    simpa using subset_convexHull ℝ ({x, a, b} : Set E) (mem_insert x _)
  · have hab : (α / (α + β)) • a + (β / (α + β)) • b ∈ convexHull ℝ ({x, a, b} : Set E) :=
      hmem (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (div_nonneg hα h₀.le) (div_nonneg hβ h₀.le) (by rw [← add_div, div_self h₀.ne'])
    have := hmem (subset_convexHull ℝ _ (mem_insert x _)) hab (sub_nonneg.2 h) h₀.le
      (sub_add_cancel 1 _)
    convert this using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h₀.ne', mul_div_cancel₀ _ h₀.ne']
    module

/-- An affine function in these coordinates. -/
theorem affine_apply_coords (l : E →ᴬ[ℝ] ℝ) (α β : ℝ) (hx : l x = 0) :
    l (x + α • (a - x) + β • (b - x)) = α * l a + β * l b := by
  rw [affine_apply_add_smul, affine_apply_add_smul, affine_contLinear_sub, affine_contLinear_sub,
    hx]
  ring

/-- A triangle on an edge of the core meets a level set through the edge in the edge. -/
theorem mem_segment_of_mem_side {p m : E} (hx : l x = 0) (hp : l p = 0) (ha : l a ≠ 0)
    (hm : m ∈ convexHull ℝ ({x, p, a} : Set E)) (h₀ : l m = 0) : m ∈ segment ℝ x p := by
  obtain ⟨α, β, hα, -, hαβ, rfl⟩ := exists_coords_of_mem_triangle hm
  rw [affine_apply_coords l α β hx, hp, mul_zero, zero_add] at h₀
  obtain rfl := (mul_eq_zero.1 h₀).resolve_right ha
  rw [segment_eq_image']
  exact ⟨α, ⟨hα, by linarith⟩, by simp⟩

/-- A triangle which is nonnegative at an edge and positive off it is nonpositive only on the
edge. -/
theorem mem_segment_of_nonpos {p m : E} (hx : l x = 0) (hp : 0 ≤ l p) (ha : 0 < l a)
    (hm : m ∈ convexHull ℝ ({x, p, a} : Set E)) (h₀ : l m ≤ 0) : m ∈ segment ℝ x p := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := exists_coords_of_mem_triangle hm
  rw [affine_apply_coords l α β hx] at h₀
  obtain rfl : β = 0 := le_antisymm (not_lt.1 fun h => by
    nlinarith [mul_pos h ha, mul_nonneg hα hp]) hβ
  rw [segment_eq_image']
  exact ⟨α, ⟨hα, by linarith⟩, by simp⟩

/-- Where an affine function is positive at two corners and zero at the third, it is nonpositive
on the triangle at that corner only. -/
theorem eq_of_mem_of_nonpos {m : E} (hx : l x = 0) (ha : 0 < l a) (hb : 0 < l b)
    (hm : m ∈ convexHull ℝ ({x, a, b} : Set E)) (h : l m ≤ 0) : m = x := by
  obtain ⟨α, β, hα, hβ, -, rfl⟩ := exists_coords_of_mem_triangle hm
  rw [affine_apply_coords l α β hx] at h
  obtain rfl : α = 0 := le_antisymm
    (not_lt.1 fun h' => by nlinarith [mul_pos h' ha, mul_nonneg hβ hb.le]) hα
  obtain rfl : β = 0 := le_antisymm (not_lt.1 fun h' => by nlinarith [mul_pos h' hb]) hβ
  simp

/-- An affine function vanishing at the ends of a segment vanishes on it. -/
theorem eq_zero_of_mem_segment {p m : E} (hx : l x = 0) (hp : l p = 0)
    (hm : m ∈ segment ℝ x p) : l m = 0 := by
  rw [segment_eq_image'] at hm
  obtain ⟨e, -, rfl⟩ := hm
  rw [affine_apply_add_smul, affine_contLinear_sub, hx, hp]
  ring

/-- Weights positive at two vertices give an open face of a triangle. -/
theorem add_smul_mem_openFace_triple [DecidableEq E] {α β : ℝ} (hxv : x ≠ v) (hxw : x ≠ w)
    (hvw : v ≠ w) (hα : 0 < α) (hβ : 0 < β) (h : α + β < 1) :
    x + α • (v - x) + β • (w - x) ∈ openFace ({x, v, w} : Finset E) := by
  refine ⟨fun u => if u = x then 1 - α - β else if u = v then α else β, fun u hu => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · rw [Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw]
    simp [hxv.symm, hxw.symm, hvw.symm]
  · rw [Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw]
    simp [hxv.symm, hxw.symm, hvw.symm]
    module

/-- A point strictly inside an edge is in its open face. -/
theorem add_smul_mem_openFace_pair [DecidableEq E] {α : ℝ} (hxv : x ≠ v) (hα : 0 < α)
    (h : α < 1) : x + α • (v - x) ∈ openFace ({x, v} : Finset E) := by
  refine ⟨fun u => if u = x then 1 - α else α, fun u hu => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> linarith
  · rw [Finset.sum_pair hxv]
    simp [hxv.symm]
  · rw [Finset.sum_pair hxv]
    simp [hxv.symm]
    module

/-- Points approaching a vertex along a direction are eventually where points near it are. -/
theorem eventually_nhdsGT_add_smul {p : E → Prop} (h : ∀ᶠ m in 𝓝 x, p m) (d : E) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), p (x + e • d) :=
  (((show Continuous fun e : ℝ => x + e • d by fun_prop).tendsto' 0 x (by simp)).eventually
    h).filter_mono nhdsWithin_le_nhds

end Canon
