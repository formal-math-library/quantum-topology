/-
A slab of a tetrahedron between two levels as hulls of four points.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

/-!
# Slabs of a tetrahedron

Let a linear function be below `a` at the corners in `G` and above `b` at the others.  The slab
between the levels `a` and `b` is spanned by the points of these levels on the edges from `G` to
the other corners, and so it is the union of the hulls of four of them at a time.

## Main results

* `LowDimensionalTopology.Tower.convexHull_slabCorners`: the points that span the slab.
* `LowDimensionalTopology.Tower.exists_hulls_slab`: the hulls of four points.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The point of level `l` on the edge between the corners `g` and `c`. -/
def slabPoint (w : Fin 4 → ℝ) (g c : Fin 4) (l : ℝ) : Fin 4 → ℝ :=
  ((w c - l) / (w c - w g)) • Pi.single g 1 + ((l - w g) / (w c - w g)) • Pi.single c 1

variable {G : Finset (Fin 4)} {w : Fin 4 → ℝ} {a b : ℝ}

/-- The points of the two levels on the edges out of `G`. -/
def slabCorners (G : Finset (Fin 4)) (w : Fin 4 → ℝ) (a b : ℝ) : Finset (Fin 4 → ℝ) :=
  open Classical in
  (G ×ˢ Gᶜ ×ˢ ({a, b} : Finset ℝ)).image fun q => slabPoint w q.1 q.2.1 q.2.2

variable (hG : ∀ i ∈ G, w i < a) (hc : ∀ i ∉ G, b < w i) (hab : a ≤ b)
include hG hc hab

/-- An edge point lies on its edge, at its level. -/
theorem slabPoint_mem_slab {g c : Fin 4} (hg : g ∈ G) (hc' : c ∉ G) {l : ℝ} (hl : l ∈ Icc a b) :
    slabPoint w g c l ∈ stdSimplex ℝ (Fin 4) ∧ ∑ i, slabPoint w g c l i * w i = l := by
  have h1 := hG g hg
  have h2 := hc c hc'
  have hd : 0 < w c - w g := by linarith
  refine ⟨(convex_stdSimplex ℝ (Fin 4)) (single_mem_stdSimplex ℝ g) (single_mem_stdSimplex ℝ c)
    (div_nonneg (by linarith [hl.2]) hd.le) (div_nonneg (by linarith [hl.1]) hd.le)
    (by field_simp; ring), ?_⟩
  simp only [slabPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  field_simp
  ring

/-- **The slab is spanned by the points of the two levels on its edges.** -/
theorem convexHull_slabCorners :
    convexHull ℝ (slabCorners G w a b : Set (Fin 4 → ℝ)) =
      {y | y ∈ stdSimplex ℝ (Fin 4) ∧ ∑ i, y i * w i ∈ Icc a b} := by
  classical
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · intro z hz
    simp only [slabCorners, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at hz
    obtain ⟨⟨g, c, l⟩, ⟨hg, hc', hl⟩, rfl⟩ := hz
    have hl' : l ∈ Icc a b := by
      rcases hl with rfl | rfl
      exacts [left_mem_Icc.2 hab, right_mem_Icc.2 hab]
    obtain ⟨hs, he⟩ := slabPoint_mem_slab hG hc hab hg hc' hl'
    exact ⟨hs, he.symm ▸ hl'⟩
  · let f : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ i, (LinearMap.proj i).smulRight (w i)
    have hf : ∀ y, f y = ∑ i, y i * w i := fun y => by simp [f]
    have h := (convex_stdSimplex ℝ (Fin 4)).inter ((convex_Icc a b).linear_preimage f)
    simp only [inter_def, mem_preimage, hf] at h
    exact h
  rintro y ⟨hy, hyl⟩
  set l := ∑ i, y i * w i
  -- the point of each edge at the level of the point is between its two corners
  have hedge : ∀ g ∈ G, ∀ c ∉ G,
      slabPoint w g c l ∈ convexHull ℝ (slabCorners G w a b : Set (Fin 4 → ℝ)) := by
    intro g hg c hc'
    obtain ⟨s, r, hs, hr, hsr, he⟩ := (segment_eq_Icc hab).symm.subset hyl
    have hmem : ∀ u : ℝ, u = a ∨ u = b →
        slabPoint w g c u ∈ convexHull ℝ (slabCorners G w a b : Set (Fin 4 → ℝ)) := fun u hu =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(g, c, u), by
        simp [hg, hc', hu], rfl⟩))
    rw [show slabPoint w g c l = s • slabPoint w g c a + r • slabPoint w g c b by
      funext i
      simp only [smul_eq_mul] at he
      simp only [slabPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← he, show r = 1 - s by linarith]
      ring]
    exact convex_convexHull ℝ _ (hmem a (.inl rfl)) (hmem b (.inr rfl)) hs hr hsr
  set S := ∑ g ∈ G, y g * (l - w g) with hS
  have hT : ∑ c ∈ Gᶜ, y c * (w c - l) = S := by
    have h : ∑ i, y i * (w i - l) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy.2, one_mul]
      exact sub_self l
    rw [← Finset.sum_add_sum_compl G] at h
    have h' : ∑ g ∈ G, y g * (w g - l) = -S := by
      rw [hS, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    linarith
  have hpos : ∀ g ∈ G, 0 < l - w g := fun g hg => by linarith [hG g hg, hyl.1]
  have hneg : ∀ c ∈ Gᶜ, 0 < w c - l := fun c hc' => by
    linarith [hc c (Finset.mem_compl.1 hc'), hyl.2]
  have hS0 : 0 < S := by
    refine (Finset.sum_nonneg fun g hg => mul_nonneg (hy.1 g) (hpos g hg).le).lt_of_ne fun h => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      fun g hg => mul_nonneg (hy.1 g) (hpos g hg).le).1 h.symm
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      fun c hc' => mul_nonneg (hy.1 c) (hneg c hc').le).1 (hT.trans h.symm)
    refine one_ne_zero (α := ℝ) (hy.2.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    by_cases hi : i ∈ G
    · exact (mul_eq_zero.1 (h1 i hi)).resolve_right (hpos i hi).ne'
    · exact (mul_eq_zero.1 (h2 i (Finset.mem_compl.2 hi))).resolve_right
        (hneg i (Finset.mem_compl.2 hi)).ne'
  let μ : Fin 4 × Fin 4 → ℝ := fun q => y q.1 * y q.2 * (w q.2 - w q.1) / S
  have hsum : ∑ q ∈ G ×ˢ Gᶜ, μ q • slabPoint w q.1 q.2 l = y := by
    have hterm : ∀ q ∈ G ×ˢ Gᶜ, μ q • slabPoint w q.1 q.2 l =
        (y q.2 * (w q.2 - l) / S) • y q.1 • Pi.single q.1 1 +
          (y q.1 * (l - w q.1) / S) • y q.2 • Pi.single q.2 1 := fun q hq => by
      obtain ⟨hg, hc'⟩ := Finset.mem_product.1 hq
      have hd : w q.2 - w q.1 ≠ 0 := by linarith [hpos _ hg, hneg _ hc']
      simp only [μ, slabPoint, smul_add, smul_smul]
      congr 2 <;> field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      Finset.sum_product, Finset.sum_product_right]
    simp only [← Finset.sum_smul, ← Finset.sum_div, hT, ← hS, div_self hS0.ne', one_smul,
      Finset.sum_add_sum_compl]
    conv_rhs => rw [pi_eq_sum_univ' y]
  have hone : ∑ q ∈ G ×ˢ Gᶜ, μ q = 1 := by
    have h := congrArg (fun z : Fin 4 → ℝ => ∑ i, z i) hsum
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Finset.sum_comm, hy.2] at h
    rw [← h]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hg, hc'⟩ := Finset.mem_product.1 hq
    rw [← Finset.mul_sum, (slabPoint_mem_slab hG hc hab hg (Finset.mem_compl.1 hc') hyl).1.2,
      mul_one]
  rw [← hsum]
  refine (convex_convexHull ℝ _).sum_mem (fun q hq => ?_) hone fun q hq =>
    hedge _ (Finset.mem_product.1 hq).1 _ (Finset.mem_compl.1 (Finset.mem_product.1 hq).2)
  obtain ⟨hg, hc'⟩ := Finset.mem_product.1 hq
  exact div_nonneg (mul_nonneg (mul_nonneg (hy.1 _) (hy.1 _))
    (by linarith [hpos _ hg, hneg _ hc'])) hS0.le

/-- **A slab is a union of boundedly many hulls of four points.** -/
theorem exists_hulls_slab :
    ∃ F : Finset (Finset (Fin 4 → ℝ)), F.card ≤ 2 ^ 32 ∧ (∀ C ∈ F, C.card ≤ 4) ∧
      ⋃ C ∈ F, convexHull ℝ (C : Set (Fin 4 → ℝ)) =
        {y | y ∈ stdSimplex ℝ (Fin 4) ∧ ∑ i, y i * w i ∈ Icc a b} := by
  classical
  refine ⟨{C ∈ (slabCorners G w a b).powerset | C.card ≤ 4}, ?_,
    fun C hC => (Finset.mem_filter.1 hC).2, ?_⟩
  · refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powerset]
    refine Nat.pow_le_pow_right two_pos (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_product]
    exact (Nat.mul_le_mul G.card_le_univ (Nat.mul_le_mul (Gᶜ).card_le_univ Finset.card_le_two))
  have hslab := convexHull_slabCorners hG hc hab
  rw [← hslab]
  refine Subset.antisymm (iUnion₂_subset fun C hC => convexHull_mono
    (Finset.coe_subset.2 (Finset.mem_powerset.1 (Finset.mem_filter.1 hC).1))) fun y hy => ?_
  rw [convexHull_eq_union] at hy
  simp only [mem_iUnion] at hy ⊢
  obtain ⟨C, hC, hind, hyC⟩ := hy
  refine ⟨C, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.coe_subset.1 hC), ?_⟩, hyC⟩
  -- affinely independent points of coordinate sum one are linearly independent
  have hlin : LinearIndependent ℝ ((↑) : C → Fin 4 → ℝ) :=
    Fintype.linearIndependent_iff.2 fun g hg i => by
      have h0 : ∑ v : C, g v = 0 := by
        have h := congrArg (fun z : Fin 4 → ℝ => ∑ i, z i) hg
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Finset.sum_const_zero] at h
        rw [Finset.sum_comm] at h
        rw [← h]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.mul_sum, (hslab.subset (subset_convexHull ℝ _ (hC v.2))).1.2, mul_one]
      exact (affineIndependent_iff.1 hind) Finset.univ g h0 hg i (Finset.mem_univ i)
  simpa using hlin.fintype_card_le_finrank

end LowDimensionalTopology.Tower
