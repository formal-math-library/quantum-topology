/-
Arcs that join the two boundary circles of the annulus.
-/
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.Annulus

/-!
# Arcs in the annulus

The arcs of the annulus `Circle × [0, 1]` that climb from the point `(1, 0)` to the point `(1, 1)`
and pass at the height `s` through the point of angle `b s`, as links of one pattern.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.ProperLink

/-- The annulus as the product of the circle and the interval. -/
abbrev Annulus : Type := Circle × Set.Icc (0 : ℝ) 1

/-- The pattern of an arc of the annulus from the point `(1, 0)` to the point `(1, 1)`. -/
def annulusEnds : Fin 1 × Bool → Annulus := fun e => (1, if e.2 then (1 : unitInterval) else 0)

/-- The arc in the annulus that passes at the height `s` through the point of angle `b s`, where
the angles `b 0` and `b 1` are multiples of `2π`. -/
def angleArc (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : Circle.exp (b 0) = 1)
    (h1 : Circle.exp (b 1) = 1) : Clasper.Link ((𝓡 1).prod (𝓡∂ 1)) Annulus annulusEnds 0 :=
  { Clasper.Link.ofGraph (J := 𝓡 1) (fun (_ : Fin 1) (s : Set.Icc (0 : ℝ) 1) => Circle.exp (b s))
      (fun _ => contMDiff_circleExp.comp (hb.contMDiff.comp contMDiff_subtypeVal_Icc))
      (fun _ _ _ _ => Subsingleton.elim _ _) with
    arc_zero' := fun _ => Prod.ext h0 rfl
    arc_one' := fun _ => Prod.ext h1 rfl }

/-- The points of the arc of given angles. -/
theorem angleArc_arc (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (h0 : Circle.exp (b 0) = 1)
    (h1 : Circle.exp (b 1) = 1) (s : Set.Icc (0 : ℝ) 1) :
    (angleArc b hb h0 h1).arc 0 s = (Circle.exp (b s), s) := rfl

/-- The arc of the annulus that turns `n` times around while it climbs from `(1, 0)` to
`(1, 1)`. -/
def turnArc (n : ℤ) : Clasper.Link ((𝓡 1).prod (𝓡∂ 1)) Annulus annulusEnds 0 :=
  angleArc (fun s => 2 * Real.pi * n * s) (contDiff_const.mul contDiff_id) (by simp)
    (by
      rw [mul_one, mul_comm]
      exact Circle.exp_int_mul_two_pi n)

/-- The points of the arc that turns `n` times around. -/
theorem turnArc_arc (n : ℤ) (s : Set.Icc (0 : ℝ) 1) :
    (turnArc n).arc 0 s = (Circle.exp (2 * Real.pi * n * s), s) := rfl

end Published3.ProperLink
