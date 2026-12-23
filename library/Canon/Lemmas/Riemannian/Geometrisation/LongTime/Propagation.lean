/-
Propagation of a property over a ball by doubling small balls.
-/
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound

/-!
# Propagation by small steps

Paths of almost minimal length give intermediate points, so a set that contains the double of
every ball of radius `r` it contains, near `x`, contains a large ball about `x` once it contains
the ball of radius `2 r`.

* `Riemannian.exists_mem_ball_mem_ball`: intermediate points.
* `Riemannian.ball_subset_of_forall_double`: propagation.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [RegularSpace M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- A point at distance less than `a + b` from `x` is at distance less than `b` from one at
distance less than `a`. -/
theorem exists_mem_ball_mem_ball {x y : M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : y ∈ Riemannian.ball g x (a + b)) :
    ∃ z ∈ Riemannian.ball g x a, y ∈ Riemannian.ball g z b := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  change Manifold.riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal (a + b) at hy
  set D := (Manifold.riemannianEDist 𝓘(ℝ, E) x y).toReal
  have hD : D < a + b := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hy
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  set e := min (min a b / 3) ((a + b - D) / 4)
  have he : 0 < e := lt_min (div_pos (lt_min ha hb) three_pos) (by linarith)
  have he1 : e ≤ min a b / 3 := min_le_left _ _
  have he2 : e ≤ (a + b - D) / 4 := min_le_right _ _
  obtain ⟨z, hz, hzy⟩ := exists_riemannianEDist_le_of_le_add (p := x) (y := y) (R := a - e)
    (δ := b - 2 * e) (η := e) (by linarith [min_le_left a b]) (by linarith [min_le_right a b]) he
    (by
      rw [← ENNReal.ofReal_toReal hy.ne_top]
      exact ENNReal.ofReal_le_ofReal (by linarith))
  exact ⟨z, hz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ha).2 (by linarith)),
    hzy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **Propagation.** If every ball of radius `r` about a point of the ball of radius `A` that lies
in `Q` has its double in `Q`, and the ball of radius `2 r` about `x` lies in `Q`, then so does
the ball of radius `A`. -/
theorem ball_subset_of_forall_double {Q : Set M} {x : M} {r A : ℝ} (hr : 0 < r)
    (hstep : ∀ z ∈ Riemannian.ball g x A,
      Riemannian.ball g z r ⊆ Q → Riemannian.ball g z (2 * r) ⊆ Q)
    (h0 : Riemannian.ball g x (2 * r) ⊆ Q) : Riemannian.ball g x A ⊆ Q := by
  have key : ∀ n : ℕ, Riemannian.ball g x A ∩ Riemannian.ball g x ((n + 2) * r) ⊆ Q := by
    intro n
    induction n with
    | zero => simpa using inter_subset_right.trans h0
    | succ n ih =>
      intro y hy
      rcases le_or_gt A ((n + 2) * r) with hA | hA
      · exact ih ⟨hy.1, Riemannian.ball_subset_ball g x hA hy.1⟩
      have hy2 : y ∈ Riemannian.ball g x ((n + 1) * r + 2 * r) := by
        refine Riemannian.ball_subset_ball g x (le_of_eq ?_) hy.2
        push_cast
        ring
      obtain ⟨z, hz, hzy⟩ :=
        exists_mem_ball_mem_ball g (by positivity) (by linarith : 0 < 2 * r) hy2
      refine hstep z (Riemannian.ball_subset_ball g x (by nlinarith) hz) (fun p hp => ?_) hzy
      have hp' : p ∈ Riemannian.ball g x ((n + 2) * r) :=
        Riemannian.ball_subset_ball g x (le_of_eq (by ring))
          (ball_subset_ball_add g hz (by positivity) hr.le hp)
      exact ih ⟨Riemannian.ball_subset_ball g x hA.le hp', hp'⟩
  intro y hy
  obtain ⟨n, hn⟩ := exists_nat_ge (A / r)
  refine key n ⟨hy, Riemannian.ball_subset_ball g x ?_ hy⟩
  have := (div_le_iff₀ hr).1 hn
  nlinarith

end Riemannian
