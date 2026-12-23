import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

namespace AffineSimplexVertices

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vertex `x` of an affinely independent finite set `u` does not lie in the convex hull of
the other vertices.
See more: none printed.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
theorem notMem_convexHull_erase [DecidableEq E] {u : Finset E}
    (hu : AffineIndependent ℝ ((↑) : u → E)) {x : E} (hx : x ∈ u) :
    x ∉ convexHull ℝ ((u.erase x : Finset E) : Set E) := by
  intro h
  have hi := hu.convexHull_inter (t₁ := {x}) (t₂ := u.erase x) (singleton_subset_iff.2 hx)
    (erase_subset x u)
  have he : (({x} : Finset E) : Set E) ∩ ((u.erase x : Finset E) : Set E) = ∅ := by
    ext y
    simp only [coe_singleton, coe_erase, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy _ hne
    exact hne hy
  rw [he, convexHull_empty] at hi
  have hmem : x ∈ convexHull ℝ (({x} : Finset E) : Set E) ∩
      convexHull ℝ ((u.erase x : Finset E) : Set E) :=
    ⟨subset_convexHull ℝ _ (by simp), h⟩
  rw [← hi] at hmem
  exact hmem

/-- Every vertex of an affinely independent finite set `u` is an extreme point of the simplex
`convexHull ℝ u`.
See more: none printed; helper.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
theorem mem_extremePoints_convexHull {u : Finset E}
    (hu : AffineIndependent ℝ ((↑) : u → E)) {x : E} (hx : x ∈ u) :
    x ∈ (convexHull ℝ (u : Set E)).extremePoints ℝ := by
  classical
  have hxt := notMem_convexHull_erase hu hx
  have hu' : (u : Set E) = insert x ((u.erase x : Finset E) : Set E) := by
    rw [coe_erase, Set.insert_sdiff_singleton,Set.insert_eq_of_mem (mem_coe.2 hx)]
  rcases ((u.erase x : Finset E) : Set E).eq_empty_or_nonempty with ht | ht
  · rw [hu', ht]
    simp [extremePoints_singleton]
  rw [hu', convexHull_insert ht, mem_extremePoints_iff_left]
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := ht
    exact mem_convexJoin.2 ⟨x, rfl, w, subset_convexHull ℝ _ hw, left_mem_segment ℝ x w⟩
  intro y hy z hz hxyz
  obtain ⟨a, ha, y', hy', a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := mem_convexJoin.1 hy
  obtain ⟨a', ha', z', hz', a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ := mem_convexJoin.1 hz
  rw [Set.mem_singleton_iff] at ha ha'
  subst a a'
  obtain ⟨p, q, hp, hq, hpq, hx_eq⟩ := hxyz
  by_cases hc : p * b₁ + q * b₂ = 0
  · have h1 : p * b₁ = 0 := by nlinarith [mul_nonneg hp.le hb₁, mul_nonneg hq.le hb₂]
    have hb : b₁ = 0 := (mul_eq_zero.1 h1).resolve_left hp.ne'
    have ha : a₁ = 1 := by linarith
    rw [ha, hb, one_smul, zero_smul, add_zero]
  exfalso
  apply hxt
  have key : (p * b₁ + q * b₂) • x = (p * b₁) • y' + (q * b₂) • z' := by
    obtain rfl : a₁ = 1 - b₁ := by linarith
    obtain rfl : a₂ = 1 - b₂ := by linarith
    obtain rfl : p = 1 - q := by linarith
    linear_combination (norm := module) (-1 : ℝ) • hx_eq
  have hcpos : 0 < p * b₁ + q * b₂ :=
    lt_of_le_of_ne (add_nonneg (mul_nonneg hp.le hb₁) (mul_nonneg hq.le hb₂)) (Ne.symm hc)
  have hxe : x =((p * b₁) / (p * b₁ + q * b₂)) • y' + ((q * b₂) / (p * b₁ + q * b₂)) • z' := by
    have h2 : x = (p * b₁ + q * b₂)⁻¹ • ((p * b₁ + q * b₂) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    conv_lhs => rw [h2, key]
    rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hm := convex_convexHull ℝ ((u.erase x : Finset E) : Set E) hy' hz'
    (div_nonneg (mul_nonneg hp.le hb₁) hcpos.le) (div_nonneg (mul_nonneg hq.le hb₂) hcpos.le)
    (by rw [← add_div, div_self hc])
  rwa [← hxe] at hm

/-- A simplex determines its vertex set: if the convex hull of an affinely independent finite
set `u` equals the convex hull of a finite set `u'`, then `u ⊆ u'`.
See more: none printed.
Catalogue: none; auxiliary to qt-def-simplicial-complex-2. -/
theorem subset_of_convexHull_eq {u u' : Finset E} (hu : AffineIndependent ℝ ((↑) : u → E))
    (h : convexHull ℝ (u : Set E) = convexHull ℝ (u' : Set E)) : u ⊆ u' := by
  intro x hx
  have hx' := mem_extremePoints_convexHull hu hx
  rw [h] at hx'
  exact mem_coe.1 (extremePoints_convexHull_subset hx')

end AffineSimplexVertices
