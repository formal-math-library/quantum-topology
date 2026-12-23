/-
The components of a tangle in a box as a system of curves in a thickened plane.
-/
import Canon.Models.Published5.CurveSystem
import Canon.Tangle.Framed

/-!
# Tangles in a box as systems of curves

A tangle in a box of the library is drawn on the plane `y = 0`, seen along the axis of the
coordinate `y`.  With the plane of the coordinates `(x, z)` as surface and `-y` as height it is a
system of curves in a thickened plane.
-/

open Set Skein
open scoped ContDiff

noncomputable section

namespace Published5

variable {a c : ℕ}

/-- The coordinates `((x, z), -y)` of the point `(x, y, z)`: the point of the plane of projection
and the height above it, towards a viewer who sees the `x`-axis to the right and the `z`-axis
upwards. -/
def sideView : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := ((p.1, p.2.2), -p.2.1)
      invFun q := (q.1.1, -q.2, q.1.2)
      map_add' p q := by
        ext <;> simp [add_comm]
      map_smul' r p := by
        ext <;> simp
      left_inv p := by simp
      right_inv q := by simp }

/-- The value of the change of coordinates. -/
theorem sideView_apply (p : ℝ × ℝ × ℝ) : sideView p = ((p.1, p.2.2), -p.2.1) :=
  rfl

/-- The components of a tangle in a box, in the coordinates `((x, z), -y)`. -/
def boxSystem (T : TangleB a c) : Fin c ⊕ Fin a → ℝ → (ℝ × ℝ) × ℝ :=
  Sum.elim (fun j t => sideView (T.circle j t)) fun i t => sideView (T.arc i t)

/-- The framing of a framed tangle in a box along its components, in the coordinates
`((x, z), -y)`. -/
def boxFraming (T : FramedTangleB a c) : Fin c ⊕ Fin a → ℝ → (ℝ × ℝ) × ℝ :=
  Sum.elim (fun j t => sideView (T.circleFrame j t)) fun i t => sideView (T.arcFrame i t)

/-- The velocity of a component in the new coordinates. -/
theorem deriv_sideView {f : ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun t => sideView (f t)) t = sideView (deriv f t) :=
  (sideView.hasFDerivAt.comp_hasDerivAt t
    (hf.differentiable (by simp) t).hasDerivAt).deriv

/-- The components of a tangle in a box are a system of curves. -/
theorem isCurveSystem_boxSystem (T : TangleB a c) : IsCurveSystem (boxSystem T) where
  contDiff := by
    rintro (j | i)
    · exact sideView.contDiff.comp ((T.circle_contDiff j).of_le (by norm_cast))
    · exact sideView.contDiff.comp ((T.arc_contDiff i).of_le (by norm_cast))
  periodic j t := congrArg sideView (T.circle_periodic j t)
  velocity_ne_zero := by
    rintro (j | i) t ht h0
    · exact T.circle_deriv_ne_zero j t (sideView.map_eq_zero_iff.1
        ((deriv_sideView (T.circle_contDiff j) t).symm.trans h0))
    · exact T.arc_deriv_ne_zero i t ht (sideView.map_eq_zero_iff.1
        ((deriv_sideView (T.arc_contDiff i) t).symm.trans h0))
  injective := by
    rintro (j | i) (j' | i') t ht t' ht' h0
    · obtain ⟨rfl, rfl⟩ := T.circle_injective j j' t ht t' ht' (sideView.injective h0)
      exact ⟨rfl, rfl⟩
    · exact absurd (sideView.injective h0).symm (T.arc_ne_circle i' j t' ht' t)
    · exact absurd (sideView.injective h0) (T.arc_ne_circle i j' t ht t')
    · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' (sideView.injective h0)
      exact ⟨rfl, rfl⟩

/-- The set of points of the system is the carrier of the tangle in the new coordinates. -/
theorem curveSet_boxSystem (T : TangleB a c) :
    curveSet (boxSystem T) = sideView '' T.carrier := by
  ext q
  constructor
  · intro hq
    obtain ⟨j | i, t, ht, rfl⟩ := mem_iUnion.1 hq
    · exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩), rfl⟩
    · exact ⟨_, Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩), rfl⟩
  · rintro ⟨p, hp | hp, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨Sum.inr i, t, ht, rfl⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact mem_iUnion.2 ⟨Sum.inl j, _, (isCurveSystem_boxSystem T).exists_eq j t⟩

/-- The framing of a framed tangle in a box depends continuously on the parameter. -/
theorem continuous_boxFraming (T : FramedTangleB a c) (κ : Fin c ⊕ Fin a) :
    Continuous (boxFraming T κ) := by
  rcases κ with j | i
  · exact sideView.continuous.comp (T.circleFrame_contDiff j).continuous
  · exact sideView.continuous.comp (T.arcFrame_contDiff i).continuous

/-- The framing of a closed component of a framed tangle in a box is periodic. -/
theorem periodic_boxFraming (T : FramedTangleB a c) (j : Fin c) :
    Function.Periodic (boxFraming T (Sum.inl j)) 1 := fun t =>
  congrArg sideView (T.circleFrame_periodic j t)

/-- The framing of a framed tangle in a box is nowhere a multiple of the velocity. -/
theorem boxFraming_ne (T : FramedTangleB a c) (κ : Fin c ⊕ Fin a) (t : ℝ)
    (ht : t ∈ coreDomain c a κ) (r : ℝ) :
    boxFraming T κ t ≠ r • deriv (boxSystem T.toTangleB κ) t := by
  rcases κ with j | i
  · intro h0
    refine T.circleFrame_not_tangent j t r (sideView.injective ?_)
    rw [map_smul, ← deriv_sideView (T.circle_contDiff j)]
    exact h0
  · intro h0
    refine T.arcFrame_not_tangent i t ht r (sideView.injective ?_)
    rw [map_smul, ← deriv_sideView (T.arc_contDiff i)]
    exact h0

end Published5
