/-
Points of convex hulls lie between two of the points.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Klein
import Canon.Lemmas.LowDimensionalTopology.Lerf.HullCosets
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.HalfSpace
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Join

/-!
# Convex hulls in hyperbolic space

A point of the closed convex hull of a set `A` of points of hyperbolic 3-space, read in Klein
coordinates, has a bounded Gromov product with two points of `A`; hence a hull of orbit points of
a quasiconvex subgroup stays near the orbit.

## Main results

* `LowDimensionalTopology.exists_product_le_of_mem_closure_convexHull`
* `LowDimensionalTopology.exists_near_orbit_of_product_le`
-/

open Metric.FourPoint Set Filter Topology Hyperbolic UpperHalfSpace
open scoped RealInnerProductSpace

namespace LowDimensionalTopology

/-- The four-point condition of hyperbolic 3-space in Gromov products. -/
theorem min_product_le_halfSpace (x a b c : UpperHalfSpace) :
    min (product x a b) (product x b c) ≤ product x a c + 3 := by
  refine (min_product_le dist_add_dist_le_max x a b c).trans (le_of_eq ?_)
  ring

/-- If `x` lies between `a` and `y`, and `y` makes a product at most `c` with `u` and `v`, then `x`
makes a bounded product with two of `a`, `u`, `v`. -/
theorem product_le_of_between_of_product_le {x y a u v : UpperHalfSpace} {c : ℝ}
    (hxy : dist a x + dist x y = dist a y) (hc : product y u v ≤ c) :
    product x a u ≤ 3 ∨ product x u v ≤ 3 + c := by
  have h0 : product x a y = 0 := by
    simp only [product]
    linarith [dist_comm a x]
  rcases min_le_iff.1 (min_product_le_halfSpace x a u y) with h | h
  · exact Or.inl (by linarith)
  · refine Or.inr ((product_le_product_add x y u v).trans ?_)
    rw [product_comm x y u]
    linarith

/-- A point of the convex hull of finitely many Klein coordinates makes a product with two of
the points that is bounded in terms of their number. -/
theorem exists_product_le_of_mem_convexHull_finset (A : Set UpperHalfSpace)
    (t : Finset (EuclideanSpace ℝ (Fin 3))) :
    (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆ klein '' A → ∀ x : UpperHalfSpace,
      klein x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) →
      ∃ a ∈ A, ∃ b ∈ A, klein a ∈ t ∧ klein b ∈ t ∧ product x a b ≤ t.card * 3 := by
  classical
  induction t using Finset.induction with
  | empty => intro _ x hx; simp at hx
  | @insert v t hv ih =>
    intro hsub x hx
    rw [Finset.coe_insert, insert_subset_iff] at hsub
    obtain ⟨⟨a, ha, rfl⟩, hsub⟩ := hsub
    rw [Finset.coe_insert] at hx
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.coe_empty, insert_empty_eq, convexHull_singleton,
        mem_singleton_iff] at hx
      obtain rfl := klein_injective hx
      refine ⟨x, ha, x, ha, by simp, by simp, ?_⟩
      simp [product]
    rw [convexHull_insert (Finset.coe_nonempty.2 hne), convexJoin_singleton_left,
      mem_iUnion₂] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    have hw1 : ‖w‖ < 1 := by
      have hball : convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.ball 0 1 :=
        convexHull_min (hsub.trans fun _ ⟨p, _, hp⟩ => hp ▸ by
          rw [mem_ball_zero_iff]; exact norm_klein_lt_one p) (convex_ball 0 1)
      simpa using hball hw
    obtain ⟨y, rfl⟩ := exists_klein_eq hw1
    obtain ⟨u, hu, hbet⟩ := exists_between_of_mem_segment hxw
    obtain rfl := klein_injective hu
    obtain ⟨p, hp, q, hq, hpt, hqt, hpq⟩ := ih hsub y hw
    rw [Finset.card_insert_of_notMem hv, Nat.cast_succ, add_mul, one_mul]
    have hpos : (0 : ℝ) ≤ t.card * 3 := by positivity
    rcases product_le_of_between_of_product_le hbet hpq with h | h
    · exact ⟨a, ha, p, hp, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hpt,
        by linarith⟩
    · exact ⟨p, hp, q, hq, Finset.mem_insert_of_mem hpt, Finset.mem_insert_of_mem hqt,
        by linarith⟩

/-- A point of the convex hull of a set of Klein coordinates makes a bounded product with two
of the points. -/
theorem exists_product_le_of_mem_convexHull {A : Set UpperHalfSpace} {x : UpperHalfSpace}
    (hx : klein x ∈ convexHull ℝ (klein '' A)) :
    ∃ a ∈ A, ∃ b ∈ A, product x a b ≤ 12 := by
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨t, hsub, hind, hx⟩ := hx
  obtain ⟨a, ha, b, hb, -, -, h⟩ := exists_product_le_of_mem_convexHull_finset A t hsub x hx
  refine ⟨a, ha, b, hb, h.trans ?_⟩
  have hcard := hind.card_le_finrank_succ
  have hsub' := Submodule.finrank_le (vectorSpan ℝ
    (range (Subtype.val : t → (EuclideanSpace ℝ (Fin 3)))))
  rw [finrank_euclideanSpace_fin] at hsub'
  rw [Fintype.card_coe] at hcard
  have : (t.card : ℝ) ≤ 4 := by exact_mod_cast (show t.card ≤ 4 by omega)
  linarith

/-- Points with nearby Klein coordinates are near. -/
theorem eventually_dist_lt_of_klein (x : UpperHalfSpace) :
    ∀ᶠ v in 𝓝 (klein x), ∀ y, klein y = v → dist x y < 2 := by
  have hA : 0 < 1 - ‖klein x‖ ^ 2 := by
    nlinarith [norm_klein_lt_one x, norm_nonneg (klein x)]
  have hc : ContinuousAt (fun v : (EuclideanSpace ℝ (Fin 3)) => (1 - ⟪klein x, v⟫) ^ 2 /
      ((1 - ‖klein x‖ ^ 2) * (1 - ‖v‖ ^ 2))) (klein x) :=
    ((continuous_const.sub (continuous_const.inner continuous_id)).pow 2).continuousAt.div
      (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))).continuousAt
      (mul_ne_zero hA.ne' hA.ne')
  have h1 : (1 - ⟪klein x, klein x⟫) ^ 2 /
      ((1 - ‖klein x‖ ^ 2) * (1 - ‖klein x‖ ^ 2)) < 4 := by
    rw [real_inner_self_eq_norm_sq, ← pow_two, div_self (pow_ne_zero _ hA.ne')]
    norm_num
  filter_upwards [hc.eventually (gt_mem_nhds h1)] with v hv y hy
  subst hy
  have hX := toHyperboloid_zero_pos x
  have hY := toHyperboloid_zero_pos y
  rw [inner_klein, norm_klein_sq, norm_klein_sq] at hv
  have e : (1 - (1 - Real.cosh (dist x y) / (toHyperboloid x 0 * toHyperboloid y 0))) ^ 2 /
      ((1 - (1 - 1 / toHyperboloid x 0 ^ 2)) * (1 - (1 - 1 / toHyperboloid y 0 ^ 2))) =
      Real.cosh (dist x y) ^ 2 := by
    field_simp
    ring
  rw [e] at hv
  by_contra hle
  rw [not_lt] at hle
  have h2 : Real.cosh 2 ≤ Real.cosh (dist x y) :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_pos (by norm_num : (0:ℝ) < 2)])
  have h3 : 2 ≤ Real.cosh 2 := by
    rw [Real.cosh_eq]
    have e1 := Real.add_one_le_exp (1 : ℝ)
    have e2 := Real.exp_pos (-2 : ℝ)
    have e3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  nlinarith

/-- A point of the closed convex hull of a set of Klein coordinates makes a bounded product with
two of the points. -/
theorem exists_product_le_of_mem_closure_convexHull {A : Set UpperHalfSpace} {x : UpperHalfSpace}
    (hx : klein x ∈ closure (convexHull ℝ (klein '' A))) :
    ∃ a ∈ A, ∃ b ∈ A, product x a b ≤ 14 := by
  obtain ⟨v, hv, hvA⟩ := (mem_closure_iff_frequently.1 hx).and_eventually
    (eventually_dist_lt_of_klein x) |>.exists
  have hball : convexHull ℝ (klein '' A) ⊆ Metric.ball 0 1 :=
    convexHull_min (fun _ ⟨p, _, hp⟩ => hp ▸ by
      rw [mem_ball_zero_iff]; exact norm_klein_lt_one p) (convex_ball 0 1)
  obtain ⟨y, rfl⟩ := exists_klein_eq (v := v) (by simpa using hball hv)
  obtain ⟨a, ha, b, hb, h⟩ := exists_product_le_of_mem_convexHull hv
  exact ⟨a, ha, b, hb, (product_le_product_add_dist x y a b).trans (by linarith [hvA y rfl])⟩

/-- If segments between orbit points of `B` stay within `R` of the orbit, a point with product at
most `c` with two translates by `B` of points within `d` of `o` is near the orbit. -/
theorem exists_near_orbit_of_product_le {G X : Type*} [Group G] [PseudoMetricSpace X]
    {φ : G →* (X ≃ᵢ X)} {o : X} {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {B : Subgroup G} {R : ℝ}
    (hR : ∀ a ∈ B, ∀ b ∈ B, ∀ f : ℝ → X, f 0 = φ a o →
      f (dist (φ a o) (φ b o)) = φ b o →
      (∀ s ∈ Icc 0 (dist (φ a o) (φ b o)), ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)),
        dist (f s) (f t) = |s - t|) →
      ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)), ∃ h ∈ B, dist (f t) (φ h o) ≤ R)
    {a b : G} (ha : a ∈ B) (hb : b ∈ B) {v w x : X} {c d : ℝ} (hv : dist v o ≤ d)
    (hw : dist w o ≤ d) (hx : product x (φ a v) (φ b w) ≤ c) :
    ∃ h ∈ B, dist x (φ h o) ≤ c + 2 * d + δ + R := by
  obtain ⟨f, hf0, hf1, hf⟩ := hseg (φ a o) (φ b o)
  obtain ⟨t, ht, htd⟩ := exists_dist_le_product hδ x (φ a o) (φ b o) hf0 hf1 hf
  obtain ⟨h, hh, hhd⟩ := hR a ha b hb f hf0 hf1 hf t ht
  refine ⟨h, hh, ?_⟩
  have e1 := (φ a).dist_eq v o
  have e2 := (φ b).dist_eq w o
  have hp : product x (φ a o) (φ b o) ≤ product x (φ a v) (φ b w) + 2 * d := by
    simp only [product]
    linarith [dist_triangle x (φ a v) (φ a o), dist_triangle x (φ b w) (φ b o),
      dist_triangle4 (φ a v) (φ a o) (φ b o) (φ b w), dist_comm (φ b o) (φ b w)]
  linarith [dist_triangle x (f t) (φ h o)]

end LowDimensionalTopology
