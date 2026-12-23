/-
The cone term of a tube only depends on the nearby part of the set.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Nearest

/-!
# Locality of the cone term

Two closed sets that agree in a ball have the same distance, nearest points and cone term at the
points whose distance to them is less than the radius of the ball.

## Main results

* `Manifold.ConeTube.coneTerm_congr`: the cone terms agree.
* `Manifold.ConeTube.IsTubePoint.congr`: tube points are carried over.
-/

open Metric Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S T : Set E} {x y : E} {r ε : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The distances agree if that to one of the sets is less than the radius of the ball. -/
theorem infDist_congr_of_inter_ball (heq : S ∩ ball x r = T ∩ ball x r) (hne : T.Nonempty)
    (h : infDist x T < r) : infDist x S = infDist x T := by
  obtain ⟨t, ht, hxt⟩ := (infDist_lt_iff hne).1 h
  have htS : t ∈ S := (heq.superset ⟨ht, by rwa [mem_ball, dist_comm]⟩).1
  refine le_antisymm ((le_infDist hne).2 fun z hz => ?_) ((le_infDist ⟨t, htS⟩).2 fun z hz => ?_)
  · by_cases hzr : dist x z < r
    · exact infDist_le_dist_of_mem (heq.superset ⟨hz, by rwa [mem_ball, dist_comm]⟩).1
    · exact ((infDist_le_dist_of_mem htS).trans hxt.le).trans (not_lt.1 hzr)
  · by_cases hzr : dist x z < r
    · exact infDist_le_dist_of_mem (heq.subset ⟨hz, by rwa [mem_ball, dist_comm]⟩).1
    · exact h.le.trans (not_lt.1 hzr)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The points at the distance of the sets are the same. -/
theorem dist_eq_iff_of_inter_ball (heq : S ∩ ball x r = T ∩ ball x r) (hne : T.Nonempty)
    (h : infDist x T < r) (y : E) :
    y ∈ S ∧ dist x y = infDist x S ↔ y ∈ T ∧ dist x y = infDist x T := by
  rw [infDist_congr_of_inter_ball heq hne h]
  refine and_congr_left fun hy => ?_
  have hb : y ∈ ball x r := by rw [mem_ball, dist_comm, hy]; exact h
  exact ⟨fun hS => (heq.subset ⟨hS, hb⟩).1, fun hT => (heq.superset ⟨hT, hb⟩).1⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The nearest points agree. -/
theorem nearest_congr_of_inter_ball (heq : S ∩ ball x r = T ∩ ball x r) (hne : T.Nonempty)
    (h : infDist x T < r) : nearest S x = nearest T x := by
  unfold nearest
  congr 1
  exact funext fun y => propext (dist_eq_iff_of_inter_ball heq hne h y)

/-- Where the two sets are both three quarters of the radius away, or have the same distance and
the same nearest point, the cone terms agree. -/
theorem coneTerm_congr (hT : IsClosed T) (heq : S ∩ ball x r = T ∩ ball x r) (hε : 0 < ε)
    (hεr : ε ≤ r) : coneTerm S ε x = coneTerm T ε x := by
  by_cases hnear : T.Nonempty ∧ infDist x T < r
  · obtain ⟨hne, h⟩ := hnear
    have hN := nearest_spec hT hne x
    have hb : nearest T x ∈ ball x r := by rw [mem_ball, dist_comm, hN.2]; exact h
    rw [coneTerm, coneTerm, infDist_congr_of_inter_ball heq hne h,
      nearest_congr_of_inter_ball heq hne h, normalProj_congr (S := S) (T := T)]
    filter_upwards [isOpen_ball.mem_nhds hb] with u hu
    exact ⟨fun hS => (heq.subset ⟨hS, hu⟩).1, fun hT' => (heq.superset ⟨hT', hu⟩).1⟩
  · have hfar : ∀ z ∈ T, r ≤ dist x z := fun z hz => not_lt.1 fun hlt =>
      hnear ⟨⟨z, hz⟩, (infDist_le_dist_of_mem hz).trans_lt hlt⟩
    have zero : ∀ U : Set E, (∀ z ∈ U, r ≤ dist x z) → coneTerm U ε x = 0 := fun U hU => by
      rcases U.eq_empty_or_nonempty with rfl | hne
      · ext v w
        simp [coneTerm]
      · exact coneTerm_eq_zero hε (by linarith [(le_infDist hne).2 hU])
    rw [zero T hfar, zero S fun z hz => not_lt.1 fun hlt => (hfar z
      (heq.subset ⟨hz, by rwa [mem_ball, dist_comm]⟩).1).not_gt hlt]

omit [FiniteDimensional ℝ E] in
/-- A tube point of one set near it is a tube point of the other, at the same distance. -/
theorem IsTubePoint.congr (h : IsTubePoint T x) (heq : S ∩ ball x r = T ∩ ball x r)
    (hne : T.Nonempty) (hx : infDist x T < r / 2) :
    infDist x S = infDist x T ∧ IsTubePoint S x := by
  have hr : 0 < r := by linarith [infDist_nonneg (x := x) (s := T)]
  have hxr : infDist x T < r := by linarith
  have hd := dist_eq_iff_of_inter_ball heq hne hxr
  refine ⟨infDist_congr_of_inter_ball heq hne hxr, fun y hy y' hy' e e' =>
    h.1 y ((hd y).1 ⟨hy, e⟩).1 y' ((hd y').1 ⟨hy', e'⟩).1 ((hd y).1 ⟨hy, e⟩).2
      ((hd y').1 ⟨hy', e'⟩).2, h.2.congr_of_eventuallyEq ?_⟩
  have h1 : ∀ᶠ u in 𝓝 x, infDist u T < r / 2 :=
    (continuous_infDist_pt T).continuousAt.eventually_lt continuousAt_const hx
  filter_upwards [h1, ball_mem_nhds x (half_pos hr)] with u hu hux
  refine nearest_congr_of_inter_ball (r := r / 2) ?_ hne hu
  have hsub : ball u (r / 2) ⊆ ball x r := ball_subset_ball' (by rw [mem_ball] at hux; linarith)
  ext z
  exact ⟨fun hz => ⟨(heq.subset ⟨hz.1, hsub hz.2⟩).1, hz.2⟩,
    fun hz => ⟨(heq.superset ⟨hz.1, hsub hz.2⟩).1, hz.2⟩⟩

end Manifold.ConeTube
