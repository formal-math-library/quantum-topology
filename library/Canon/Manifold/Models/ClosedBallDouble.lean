/-
The sphere as the double of the closed ball.
-/
import Canon.Manifold.Models.ClosedBall

/-!
# The sphere is the double of the closed ball

The unit sphere of `ℝ^(n+1)` is the union of two closed hemispheres, each a copy of the closed unit
ball of `ℝ^n` under `x ↦ (± √(1 - ‖x‖²), x)`, and the two copies meet exactly along the boundary
sphere of the ball.  So the two hemisphere maps exhibit the sphere as the double of the ball, for
the smooth structure of `Manifold.ClosedBall`:

* `Manifold.ClosedBall.isClosedEmbedding_hemisphere`: each hemisphere map is a closed embedding;
* `Manifold.ClosedBall.range_hemisphere_union`: the two hemispheres cover the sphere;
* `Manifold.ClosedBall.hemisphere_eq_iff`: they meet exactly along the boundary sphere.

This file does not import the predicate `Manifold.IsDouble`, so that the tests of that predicate
can use it; the test `Manifold.IsDoubleSanity.isDouble_ball_sphere` assembles the three facts.
-/

open scoped Manifold
open Set Metric

noncomputable section

namespace Manifold

namespace ClosedBall

variable {n : ℕ}

/-- The point `(a, v)` of `ℝ^(n+1)` with first coordinate `a` and remaining coordinates `v`. -/
def cons (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons a v.ofLp)

@[simp] theorem cons_apply_zero (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) : cons a v 0 = a := rfl

@[simp] theorem cons_apply_succ (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    cons a v i.succ = v i := rfl

theorem norm_cons_sq (a : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖cons a v‖ ^ 2 = a ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp

theorem cons_injective2 {a b : ℝ} {v w : EuclideanSpace ℝ (Fin n)} (h : cons a v = cons b w) :
    a = b ∧ v = w := by
  refine ⟨by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h, ?_⟩
  ext i
  simpa using congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y i.succ) h

theorem continuous_cons {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {v : X → EuclideanSpace ℝ (Fin n)} (ha : Continuous a) (hv : Continuous v) :
    Continuous fun x => cons (a x) (v x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ha
  · exact (PiLp.continuous_apply 2 _ j).comp hv

theorem one_sub_norm_sq_nonneg (x : ClosedBall n) : 0 ≤ 1 - ‖x.val‖ ^ 2 := by
  nlinarith [norm_nonneg x.val, norm_val_le x]

/-- The closed hemisphere of the unit sphere of `ℝ^(n+1)` over the closed unit ball of `ℝ^n`:
`x ↦ (ε √(1 - ‖x‖²), x)`, with first coordinate nonnegative for `ε = 1` and nonpositive for
`ε = -1`. -/
def hemisphere (ε : ℤˣ) (x : ClosedBall n) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨cons (((ε : ℤ) : ℝ) * √(1 - ‖x.val‖ ^ 2)) x.val, by
    have hε : (((ε : ℤ) : ℝ)) ^ 2 = 1 := by
      have h2 : ((ε : ℤ)) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, Int.units_sq ε]; rfl
      exact_mod_cast h2
    have h : ‖cons (((ε : ℤ) : ℝ) * √(1 - ‖x.val‖ ^ 2)) x.val‖ ^ 2 = 1 := by
      rw [norm_cons_sq, mul_pow, hε, Real.sq_sqrt (one_sub_norm_sq_nonneg x)]
      ring
    rw [mem_sphere_iff_norm, sub_zero]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h⟩

theorem hemisphere_apply_zero (ε : ℤˣ) (x : ClosedBall n) :
    (hemisphere ε x : EuclideanSpace ℝ (Fin (n + 1))) 0 = ((ε : ℤ) : ℝ) * √(1 - ‖x.val‖ ^ 2) :=
  rfl

theorem hemisphere_apply_succ (ε : ℤˣ) (x : ClosedBall n) (i : Fin n) :
    (hemisphere ε x : EuclideanSpace ℝ (Fin (n + 1))) i.succ = x.val i :=
  rfl

theorem continuous_hemisphere (ε : ℤˣ) : Continuous (hemisphere (n := n) ε) := by
  refine Continuous.subtype_mk (continuous_cons ?_ continuous_val) _
  exact continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.comp continuous_val).pow 2)))

/-- Two hemisphere points agree exactly when the parameters agree and either the signs agree or
the parameter lies on the boundary sphere of the ball. -/
theorem hemisphere_eq_iff {ε ε' : ℤˣ} {x y : ClosedBall n} :
    hemisphere ε x = hemisphere ε' y ↔ x = y ∧ (ε = ε' ∨ ‖x.val‖ = 1) := by
  constructor
  · intro h
    obtain ⟨h0, hv⟩ := cons_injective2 (congrArg Subtype.val h)
    have hxy : x = y := ext hv
    subst hxy
    refine ⟨rfl, ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
    · exact Or.inl rfl
    · right
      have hs : √(1 - ‖x.val‖ ^ 2) = 0 := by
        have : √(1 - ‖x.val‖ ^ 2) = -√(1 - ‖x.val‖ ^ 2) := by simpa using h0
        linarith
      have h1 : 1 - ‖x.val‖ ^ 2 = 0 := (Real.sqrt_eq_zero (one_sub_norm_sq_nonneg x)).mp hs
      nlinarith [norm_nonneg x.val, norm_val_le x]
    · right
      have hs : √(1 - ‖x.val‖ ^ 2) = 0 := by
        have : -√(1 - ‖x.val‖ ^ 2) = √(1 - ‖x.val‖ ^ 2) := by simpa using h0
        linarith
      have h1 : 1 - ‖x.val‖ ^ 2 = 0 := (Real.sqrt_eq_zero (one_sub_norm_sq_nonneg x)).mp hs
      nlinarith [norm_nonneg x.val, norm_val_le x]
    · exact Or.inl rfl
  · rintro ⟨rfl, rfl | hx⟩
    · rfl
    · refine Subtype.ext ?_
      change cons _ _ = cons _ _
      have : √(1 - ‖x.val‖ ^ 2) = 0 := by rw [hx]; simp
      rw [this, mul_zero, mul_zero]

theorem hemisphere_injective (ε : ℤˣ) : Function.Injective (hemisphere (n := n) ε) :=
  fun _ _ h => (hemisphere_eq_iff.mp h).1

theorem isClosedEmbedding_hemisphere (ε : ℤˣ) :
    Topology.IsClosedEmbedding (hemisphere (n := n) ε) :=
  (continuous_hemisphere ε).isClosedEmbedding (hemisphere_injective ε)

/-- Every point of the sphere lies on the hemisphere with nonnegative or on the one with
nonpositive first coordinate. -/
theorem range_hemisphere_union :
    range (hemisphere (n := n) 1) ∪ range (hemisphere (n := n) (-1)) = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin (n + 1)), w = y := ⟨_, rfl⟩
  have hy : ‖w‖ = 1 := hw ▸ mem_sphere_zero_iff_norm.mp y.2
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.tail w.ofLp)
  have hcons : cons (w 0) v = y := by
    rw [← hw]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have hsq : (w 0) ^ 2 + ‖v‖ ^ 2 = 1 := by
    rw [← norm_cons_sq, hcons, ← hw, hy, one_pow]
  have hv : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v, sq_nonneg (w 0)]
  have habs : √(1 - ‖v‖ ^ 2) = |w 0| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  rcases le_total 0 (w 0) with h0 | h0
  · left
    refine ⟨mk v hv, Subtype.ext ?_⟩
    change cons (((1 : ℤˣ) : ℤ) * √(1 - ‖v‖ ^ 2)) v = y
    rw [habs, abs_of_nonneg h0]
    simp [hcons]
  · right
    refine ⟨mk v hv, Subtype.ext ?_⟩
    change cons ((((-1 : ℤˣ) : ℤ) : ℝ) * √(1 - ‖v‖ ^ 2)) v = y
    rw [habs, abs_of_nonpos h0]
    simpa using hcons

end ClosedBall

end Manifold
