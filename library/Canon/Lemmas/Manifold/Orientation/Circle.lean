/-
Orientations of the unit circle and the exponential map.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.CircleVelocity

/-!
# Orientations of the circle and the map `t ↦ exp (i t)`

The curve `Circle.exp : ℝ → Circle` is a surjective local diffeomorphism, so an orientation of
the circle is known once one knows whether `Circle.exp` preserves or reverses it, the real line
carrying the orientation in which the vector `1` is positive.  This file proves:

* `Manifold.Orientation.preservesAt_circleExp_of_pos`,
  `Manifold.Orientation.preservesAt_neg_circleExp_of_neg`: if the orientation of the circle at
  `exp (i s)` is that of the vector `c • (velocity of exp at time s)`, then `Circle.exp`
  preserves orientation at `s` when `c > 0` and reverses it when `c < 0`;
* `Manifold.Orientation.preservesAt_real_of_deriv_pos`,
  `Manifold.Orientation.preservesAt_neg_real_of_deriv_neg`: a function of a real variable
  preserves or reverses the orientation of the line according to the sign of its derivative;
* `Manifold.Orientation.preservesAt_circle_of_lift_pos`,
  `Manifold.Orientation.preservesAt_neg_circle_of_lift_neg`: a self-map `f` of the circle with
  `f (exp (i t)) = exp (i g(t))` preserves or reverses orientation at `exp (i s)` according to
  the sign of `g'(s)`;
* `Manifold.Orientation.eq_of_preserves_circleExp`: an orientation of the circle is determined
  by the fact that `Circle.exp` preserves it.
-/

open Set Function Module
open scoped Manifold

noncomputable section

namespace Manifold

/-- In a line with basis vector `b 0`, the determinant of the vector `a • b 0` is `a`. -/
theorem basis_det_fin_one {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 1) ℝ V)
    (a : ℝ) (v : Fin 1 → V) (hv : v 0 = a • b 0) : b.det v = a := by
  have h : v = fun i => (fun _ : Fin 1 => a) i • b i := by
    funext i
    rw [Subsingleton.elim i 0]
    exact hv
  rw [h, AlternatingMap.map_smul_univ, Basis.det_self]
  simp

variable {l : Orientation 𝓘(ℝ, ℝ) ℝ} {o : Orientation (𝓡 1) Circle} {s c : ℝ}

/-- The determinant, in a basis `b` of the tangent line of the circle at `exp (i s)` whose vector
is `c` times the velocity of `t ↦ exp (i t)`, of the image of the vector `1` under the
differential of `t ↦ exp (i t)` at `s`. -/
theorem basis_det_mfderiv_circleExp (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (Circle.exp s)))
    (hb : (b 0 : EuclideanSpace ℝ (Fin 1)) = c • circleExpVelocity s) (hc : c ≠ 0) :
    (b.det fun i => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (Basis.singleton (Fin 1) ℝ i)) = c⁻¹ := by
  refine basis_det_fin_one b c⁻¹ _ ?_
  have h1 : (Basis.singleton (Fin 1) ℝ (0 : Fin 1) : ℝ) = 1 := Basis.singleton_apply _ _ _
  have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (Basis.singleton (Fin 1) ℝ (0 : Fin 1)) :
      EuclideanSpace ℝ (Fin 1)) = circleExpVelocity s :=
    congrArg (fun t : ℝ => (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s t : EuclideanSpace ℝ (Fin 1))) h1
  have h3 : circleExpVelocity s = c⁻¹ • (c • circleExpVelocity s) := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h4 : (c⁻¹ • (c • circleExpVelocity s) : EuclideanSpace ℝ (Fin 1)) =
      c⁻¹ • (b 0 : EuclideanSpace ℝ (Fin 1)) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) => c⁻¹ • v) hb.symm
  exact h2.trans (h3.trans h4)

/-- If the orientation of the circle at `exp (i s)` is that of a positive multiple of the
velocity of `t ↦ exp (i t)`, then `t ↦ exp (i t)` preserves orientation at `s`, the real line
carrying the orientation of the vector `1`. -/
theorem Orientation.preservesAt_circleExp_of_pos
    (hl : l.toFun s =
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (Circle.exp s)))
    (ho : o.toFun (Circle.exp s) = (b.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation)
    (hb : (b 0 : EuclideanSpace ℝ (Fin 1)) = c • circleExpVelocity s) (hc : 0 < c) :
    l.PreservesAt o Circle.exp s := by
  refine Orientation.preservesAt_of_basis_det_pos (finrank_self ℝ) finrank_euclideanSpace_fin
    (Basis.singleton (Fin 1) ℝ) b hl ho ?_
  exact (inv_pos.2 hc).trans_eq (basis_det_mfderiv_circleExp b hb hc.ne').symm

/-- If the orientation of the circle at `exp (i s)` is that of a negative multiple of the
velocity of `t ↦ exp (i t)`, then `t ↦ exp (i t)` reverses orientation at `s`. -/
theorem Orientation.preservesAt_neg_circleExp_of_neg
    (hl : l.toFun s =
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (b : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) (Circle.exp s)))
    (ho : o.toFun (Circle.exp s) = (b.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation)
    (hb : (b 0 : EuclideanSpace ℝ (Fin 1)) = c • circleExpVelocity s) (hc : c < 0) :
    l.PreservesAt (-o) Circle.exp s := by
  refine Orientation.preservesAt_neg_of_basis_det_neg (finrank_self ℝ) finrank_euclideanSpace_fin
    (Basis.singleton (Fin 1) ℝ) b hl ho ?_
  exact (basis_det_mfderiv_circleExp b hb hc.ne).trans_lt (inv_lt_zero.2 hc)

variable {l' : Orientation 𝓘(ℝ, ℝ) ℝ} {w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))}
  {g : ℝ → ℝ}

/-- A function of a real variable with positive derivative at `s` preserves at `s` the
orientation of the real line. -/
theorem Orientation.preservesAt_real_of_deriv_pos (hl : l.toFun s = w) (hl' : l'.toFun (g s) = w)
    (hg : 0 < deriv g s) : l.PreservesAt l' g s := by
  refine Orientation.preservesAt_of_det_mfderiv_pos hl hl' mfderiv_eq_fderiv ?_
  rw [LinearMap.det_ring]
  exact hg

/-- A function of a real variable with negative derivative at `s` reverses at `s` the
orientation of the real line. -/
theorem Orientation.preservesAt_neg_real_of_deriv_neg (hl : l.toFun s = w)
    (hl' : l'.toFun (g s) = w) (hg : deriv g s < 0) : l.PreservesAt (-l') g s := by
  refine Orientation.preservesAt_neg_of_det_mfderiv_neg hl hl' mfderiv_eq_fderiv ?_
  rw [LinearMap.det_ring]
  exact hg

variable {o' : Orientation (𝓡 1) Circle} {f : Circle → Circle}

/-- Let `t ↦ exp (i t)` preserve orientation from the real line, oriented by the constant
orientation `w`, to the circle with either of the orientations `o` and `o'`.  A self-map `f` of
the circle with `f (exp (i t)) = exp (i g(t))`, where `g'(s) > 0`, preserves orientation from
`o` to `o'` at `exp (i s)`. -/
theorem Orientation.preservesAt_circle_of_lift_pos (hl : ∀ t, l.toFun t = w)
    (ho : l.Preserves o Circle.exp) (ho' : l.Preserves o' Circle.exp)
    (hfg : ∀ t, f (Circle.exp t) = Circle.exp (g t)) (hg : 0 < deriv g s)
    (hf : MDifferentiableAt (𝓡 1) (𝓡 1) f (Circle.exp s)) :
    o.PreservesAt o' f (Circle.exp s) :=
  Orientation.PreservesAt.of_semiconj
    (Orientation.preservesAt_real_of_deriv_pos (hl s) (hl (g s)) hg) (ho s) (ho' (g s)) hfg
    (differentiableAt_of_deriv_ne_zero hg.ne').mdifferentiableAt (mdifferentiableAt_circleExp s)
    (mdifferentiableAt_circleExp (g s)) hf

/-- As `Manifold.Orientation.preservesAt_circle_of_lift_pos`, for `g'(s) < 0`: then `f`
reverses orientation at `exp (i s)`. -/
theorem Orientation.preservesAt_neg_circle_of_lift_neg (hl : ∀ t, l.toFun t = w)
    (ho : l.Preserves o Circle.exp) (ho' : l.Preserves o' Circle.exp)
    (hfg : ∀ t, f (Circle.exp t) = Circle.exp (g t)) (hg : deriv g s < 0)
    (hf : MDifferentiableAt (𝓡 1) (𝓡 1) f (Circle.exp s)) :
    o.PreservesAt (-o') f (Circle.exp s) :=
  Orientation.PreservesAt.of_semiconj
    (Orientation.preservesAt_neg_real_of_deriv_neg (hl s) (hl (g s)) hg)
    (ho s) (ho' (g s)).neg_neg hfg
    (differentiableAt_of_deriv_ne_zero hg.ne).mdifferentiableAt (mdifferentiableAt_circleExp s)
    (mdifferentiableAt_circleExp (g s)) hf

/-- An orientation of the circle is determined by the fact that `t ↦ exp (i t)` preserves
orientation from the real line to it. -/
theorem Orientation.eq_of_preserves_circleExp (ho : l.Preserves o Circle.exp)
    (ho' : l.Preserves o' Circle.exp) : o = o' :=
  Orientation.eq_of_preserves_of_surjective Circle.exp_surjective ho ho'

end Manifold
