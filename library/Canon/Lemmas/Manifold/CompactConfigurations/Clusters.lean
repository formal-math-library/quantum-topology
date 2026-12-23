/-
Clusters of colliding points along an ultrafilter.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Screens
import Canon.Lemmas.Manifold.CompactConfigurations.Scales
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Clusters of colliding points

Let configurations of `m` points of three-space run along an ultrafilter, in which some of the
points collide.  A cluster is a set of colliding points whose distances are small against their
distances to the other points.  The clusters are a nested family, and within a cluster the distances
of any two points that lie in no smaller cluster are of the same order.

## Main definitions

* `Manifold.IsCluster 𝓕 x y S`: the points of the set `S` are a cluster.

## Main results

* `Manifold.IsCluster.nested`: clusters are nested or disjoint.
* `Manifold.IsCluster.isBigO`: the distances in a cluster.
-/

open Set Filter Asymptotics Jacobi.PointClusters
open scoped Topology

noncomputable section

namespace Manifold

variable {α X : Type*} {m : ℕ}

/-- Along an ultrafilter any two real functions are comparable. -/
theorem isLittleO_of_not_isBigO {𝓕 : Ultrafilter α} {f g : α → ℝ} (h : ¬f =O[𝓕] g) :
    g =o[𝓕] f := by
  refine isLittleO_iff.2 fun c hc => ?_
  by_contra h1
  refine h (IsBigO.of_bound c⁻¹ ?_)
  filter_upwards [Ultrafilter.eventually_not.2 h1] with w hw
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact (not_le.1 hw).le

/-- The set `S` is a **cluster** of the points `y`, of which `i` and `k` collide when `x i = x k`:
it consists of at least two colliding points, whose distances are small against the distances to the
other points that collide with them. -/
structure IsCluster (𝓕 : Ultrafilter α) (x : Fin m → X) (y : α → Fin m → E3)
    (S : Finset (Fin m)) : Prop where
  /-- A cluster has at least two points. -/
  two_le_card : 2 ≤ S.card
  /-- Its points collide. -/
  eq : ∀ i ∈ S, ∀ k ∈ S, x i = x k
  /-- Its distances are small against the distances to other colliding points. -/
  isLittleO : ∀ a ∈ S, ∀ b ∈ S, ∀ k ∈ S, ∀ l ∉ S, x l = x k →
    (fun w => dist (y w a) (y w b)) =o[𝓕] fun w => dist (y w k) (y w l)

variable {𝓕 : Ultrafilter α} {x : Fin m → X} {y : α → Fin m → E3} {S T : Finset (Fin m)}

/-- All points that collide with a given point are a cluster. -/
theorem isCluster_fibre [DecidableEq X] {i k : Fin m} (hik : i ≠ k) (h : x i = x k) :
    IsCluster 𝓕 x y (Finset.univ.filter fun l => x l = x k) :=
  ⟨Finset.one_lt_card.2 ⟨i, by simpa using h, k, by simp, hik⟩, fun a ha b hb =>
    (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm, fun a _ b _ c hc l hl hlc =>
      absurd (Finset.mem_filter.2 ⟨Finset.mem_univ l, hlc.trans (Finset.mem_filter.1 hc).2⟩) hl⟩

namespace IsCluster

/-- Clusters are nested or disjoint. -/
theorem nested (hne : ∀ i k, i ≠ k → x i = x k → ∀ᶠ w in 𝓕, y w i ≠ y w k)
    (hS : IsCluster 𝓕 x y S) (hT : IsCluster 𝓕 x y T) : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, haS, haT⟩ := Finset.not_subset.1 h1
  obtain ⟨b, hbT, hbS⟩ := Finset.not_subset.1 h2
  obtain ⟨k, hkS, hkT⟩ := Finset.not_disjoint_iff.1 h3
  have h4 := (hS.isLittleO k hkS a haS k hkS b hbS (hT.eq b hbT k hkT)).trans
    (hT.isLittleO k hkT b hbT k hkT a haT (hS.eq a haS k hkS))
  exact isLittleO_irrefl (((hne k a (fun e => haT (e ▸ hkT)) (hS.eq k hkS a haS)).mono
    fun w hw => dist_ne_zero.2 hw).frequently) h4

/-- **The distances in a cluster** are at most of the order of the distance of any two points that
lie in no smaller cluster. -/
theorem isBigO (hS : IsCluster 𝓕 x y S) {i k a b : Fin m} (hi : i ∈ S) (hk : k ∈ S) (hik : i ≠ k)
    (h : ∀ T, IsCluster 𝓕 x y T → i ∈ T → k ∈ T → S ⊆ T) (ha : a ∈ S) (hb : b ∈ S) :
    (fun w => dist (y w a) (y w b)) =O[𝓕] fun w => dist (y w i) (y w k) := by
  classical
  set B := S.filter fun l =>
    (fun w => dist (y w i) (y w l)) =O[𝓕] fun w => dist (y w i) (y w k) with hB
  have hpair : ∀ a ∈ B, ∀ b ∈ B,
      (fun w => dist (y w a) (y w b)) =O[𝓕] fun w => dist (y w i) (y w k) := fun a ha b hb => by
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_))
      ((Finset.mem_filter.1 ha).2.add (Finset.mem_filter.1 hb).2)
    rw [one_mul, Real.norm_of_nonneg dist_nonneg,
      Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact dist_triangle_left _ _ _
  have hiB : i ∈ B := Finset.mem_filter.2 ⟨hi, IsBigO.of_bound 1 (by simp)⟩
  have hkB : k ∈ B := Finset.mem_filter.2 ⟨hk, isBigO_refl _ _⟩
  have hBc : IsCluster 𝓕 x y B := by
    refine ⟨Finset.one_lt_card.2 ⟨i, hiB, k, hkB, hik⟩, fun a ha b hb =>
      hS.eq a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1,
      fun a ha b hb c hc l hl hlc => ?_⟩
    by_cases hlS : l ∈ S
    · have h1 : (fun w => dist (y w i) (y w k)) =o[𝓕] fun w => dist (y w i) (y w l) :=
        isLittleO_of_not_isBigO fun e => hl (Finset.mem_filter.2 ⟨hlS, e⟩)
      refine ((hpair a ha b hb).trans_isLittleO h1).trans_isBigO
        (((Finset.mem_filter.1 hc).2.trans_isLittleO h1).right_isBigO_sub.trans
          (IsBigO.of_bound 1 (Eventually.of_forall fun w => ?_)))
      rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_eq_abs, dist_comm (y w i) (y w l),
        dist_comm (y w i) (y w c), dist_comm (y w c) (y w l)]
      exact abs_dist_sub_le _ _ _
    · exact hS.isLittleO a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 c
        (Finset.mem_filter.1 hc).1 l hlS hlc
  have hSB := h B hBc hiB hkB
  exact hpair a (hSB ha) b (hSB hb)

end IsCluster

end Manifold

end
