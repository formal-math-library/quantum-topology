import Canon.Other.Proofs.Lemmas.Manifold.PL.CrossedFaces

/-!
# A plane through a vertex of a complex

Near a vertex a complex meets a half space in which none of the vertices around it lies in the
faces on the bounding plane, and it meets a plane through the vertex, which crosses one of the
faces around it only, in the faces on the plane and one ray.

## Main results

* `Canon.eventually_mem_of_forall_nonneg`: one side.
* `Canon.eventually_mem_or_ray_of_crossed`: one crossed face.
-/

open Set
open scoped Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} {P : Set E} {t : Finset E} {x y v w : E}
  {l : E →ᴬ[ℝ] ℝ}

/-- An affine function which is one-signed at the vertices of a face and vanishes at a point of
the open face vanishes at all the vertices. -/
theorem forall_eq_zero_of_mem_openFace (hy : y ∈ openFace t) (h₀ : l y = 0)
    (hsign : (∀ v ∈ t, 0 ≤ l v) ∨ ∀ v ∈ t, l v ≤ 0) : ∀ v ∈ t, l v = 0 := by
  obtain ⟨a, ha, ha₁, rfl⟩ := hy
  rw [affine_sum_smul l ha₁] at h₀
  simp only [smul_eq_mul] at h₀
  intro v hv
  refine (mul_eq_zero.1 ?_).resolve_left (ha v hv).ne'
  rcases hsign with h | h
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun u hu => mul_nonneg (ha u hu).le (h u hu)).1 h₀ v hv
  · exact (Finset.sum_eq_zero_iff_of_nonpos fun u hu =>
      mul_nonpos_of_nonneg_of_nonpos (ha u hu).le (h u hu)).1 h₀ v hv

/-- Near a vertex around which an affine function is nowhere negative, a complex has the function
nonpositive in the faces on which it vanishes only. -/
theorem eventually_mem_of_forall_nonneg (hK : K.faces.Finite) (hx : ({x} : Finset E) ∈ K.faces)
    (hl : ∀ r ∈ K.faces, x ∈ r → ∀ v ∈ r, 0 ≤ l v)
    (hzero : ∀ r ∈ K.faces, x ∈ r → (∀ v ∈ r, l v = 0) → convexHull ℝ (r : Set E) ⊆ P) :
    ∀ᶠ y in 𝓝 x, y ∈ K.space → l y ≤ 0 → y ∈ P := by
  obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK hx
    (show x ∈ openFace ({x} : Finset E) by rw [openFace_singleton]; rfl)
  filter_upwards [hU.mem_nhds hxU] with y hyU hy hly
  obtain ⟨r, hr, hxr, hyr⟩ := hstar y ⟨hy, hyU⟩
  have hxr' : x ∈ r := hxr (Finset.mem_singleton_self x)
  have hly' : 0 ≤ l y := by
    obtain ⟨a, ha, ha₁, rfl⟩ := hyr
    rw [affine_sum_smul l ha₁]
    exact Finset.sum_nonneg fun v hv => mul_nonneg (ha v hv).le (hl r hr hxr' v hv)
  exact hzero r hr hxr' (forall_eq_zero_of_mem_openFace hyr (le_antisymm hly hly')
    (.inl (hl r hr hxr'))) (openFace_subset_convexHull r hyr)

/-- Near a vertex around which a plane crosses one face only, a triangle with a vertex on each
side, a complex meets the plane in the faces on it and the ray into that triangle. -/
theorem eventually_mem_or_ray_of_crossed [DecidableEq E] (hK : K.faces.Finite)
    (hlx : l x = 0) (hvw : ({x, v, w} : Finset E) ∈ K.faces) (hv : l v < 0) (hw : 0 < l w)
    (huniq : ∀ r ∈ K.faces, x ∈ r → IsCrossed l r → r = {x, v, w})
    (hzero : ∀ r ∈ K.faces, x ∈ r → (∀ v ∈ r, l v = 0) → convexHull ℝ (r : Set E) ⊆ P) :
    (∀ᶠ y in 𝓝 x, y ∈ K.space → l y = 0 →
        y ∈ P ∨ ∃ e : ℝ, 0 ≤ e ∧ y = x + e • (l w • (v - x) - l v • (w - x))) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ), x + e • (l w • (v - x) - l v • (w - x)) ∈ K.space := by
  have hx : ({x} : Finset E) ∈ K.faces :=
    K.down_closed hvw (by simp) (Finset.singleton_nonempty x)
  have hxv : x ≠ v := fun h => by rw [← h, hlx] at hv; exact lt_irrefl _ hv
  have hxw : x ≠ w := fun h => by rw [← h, hlx] at hw; exact lt_irrefl _ hw
  have hne : v ≠ w := fun h => by rw [h] at hv; exact lt_asymm hv hw
  have hsum : ∀ f : E → E, ∑ u ∈ ({x, v, w} : Finset E), f u = f x + (f v + f w) := fun f => by
    rw [Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hne]
  have hsum' : ∀ f : E → ℝ, ∑ u ∈ ({x, v, w} : Finset E), f u = f x + (f v + f w) := fun f => by
    rw [Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hne]
  refine ⟨?_, ?_⟩
  · obtain ⟨U, hU, hxU, hstar⟩ := exists_star_nhds hK hx
      (show x ∈ openFace ({x} : Finset E) by rw [openFace_singleton]; rfl)
    filter_upwards [hU.mem_nhds hxU] with y hyU hy h₀
    obtain ⟨r, hr, hxr, hyr⟩ := hstar y ⟨hy, hyU⟩
    have hxr' : x ∈ r := hxr (Finset.mem_singleton_self x)
    by_cases hc : IsCrossed l r
    · obtain rfl := huniq r hr hxr' hc
      obtain ⟨a, ha, ha₁, rfl⟩ := hyr
      rw [affine_sum_smul l ha₁, hsum', hlx, smul_zero, zero_add] at h₀
      rw [hsum'] at ha₁
      simp only [smul_eq_mul] at h₀
      refine .inr ⟨a v / l w, div_nonneg (ha v (by simp)).le hw.le, ?_⟩
      have hav : a v / l w * l v = -a w := by
        field_simp
        linear_combination h₀
      have hax : a x = 1 - a v - a w := by linarith
      rw [hsum, smul_sub (a v / l w), smul_smul, smul_smul, div_mul_cancel₀ _ hw.ne', hav, hax]
      module
    · rw [IsCrossed, not_and_or] at hc
      push Not at hc
      exact .inl (hzero r hr hxr' (forall_eq_zero_of_mem_openFace hyr h₀ hc.symm)
        (openFace_subset_convexHull r hyr))
  · filter_upwards [Ioc_mem_nhdsGT (show 0 < 1 / (l w - l v) by
      exact one_div_pos.2 (by linarith))] with e he
    have hd : 0 < l w - l v := by linarith
    have he₁ : e * (l w - l v) ≤ 1 := (le_div_iff₀ hd).1 he.2
    refine K.convexHull_subset_space hvw (Finset.mem_convexHull'.2
      ⟨fun u => if u = x then 1 - e * (l w - l v) else if u = v then e * l w else -(e * l v),
        fun u _ => ?_, ?_, ?_⟩)
    · dsimp only
      split_ifs <;> nlinarith [he.1]
    · rw [hsum']
      simp [hxv.symm, hxw.symm, hne.symm]
      ring
    · rw [hsum]
      simp [hxv.symm, hxw.symm, hne.symm]
      module

end Canon
