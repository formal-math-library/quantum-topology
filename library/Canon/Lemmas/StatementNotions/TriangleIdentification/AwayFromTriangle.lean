/-
The identification of chains in the third Reidemeister move is an identification away from the
triangle.
-/
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.StatementNotions.TriangleIdentification

/-!
# The identification of chains away from the triangle

The maps of Khovanov homology along transverse moves use a linear map of integral chains that is an
identification away from a triangle, `KhovanovB.IsTriangleIdentification`.  The identification of
chains by the planar isotopies of the smoothed diagrams is one, and on the chains over the
smoothings that matter every such map agrees with it.

## Main results

* `StatementNotions.isTriangleIdentification_triangleIdentification`: the identification of chains is
  an identification away from the triangle;
* `StatementNotions.triangleIdentification_eq_of_isTriangleIdentification`: it is the only one, on
  the chains over the smoothings that matter.
-/

open Diagram KhovanovB

namespace StatementNotions

variable {D D' : PD} {a b c : D.Crossing} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}
  {a' b' c' : D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} (hx : x.1 = b)
  (hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a) (hxo : D.isOver x = true)
  (hyo : D.isOver y = false) (hzo : D.isOver z = false) (ha' : a' = e b) (hb' : b' = e a)
  (hc' : c' = e c) (hmove : D.IsOmega3At D' x y z e r Ψ)

/-- The identification of chains by the planar isotopies of the smoothed diagrams is an
identification away from the triangle. -/
theorem isTriangleIdentification_triangleIdentification :
    IsTriangleIdentification D D' a b c x y z e Ψ
      (triangleIdentification ℤ hx hyz hxo hyo hzo ha' hb' hc' hmove) := by
  intro S hS
  obtain ⟨S', hS', -⟩ := existsUnique_isCarriedTo hx hyz hxo hyo hzo ha' hb' hc' hmove hS
  exact ⟨S', triangleIdentification_single_eq hx hyz hxo hyo hzo ha' hb' hc' hmove ℤ hS',
    ((isCarriedTo_iff (ne_of_isOmega3At hx hyz hmove) ha' hb' hc' S S').1 hS').2⟩

/-- Every identification away from the triangle agrees with the identification of chains on the
chains over the smoothings with the 1-smoothing at `c`, or `1`, `0` at `a`, `b`. -/
theorem triangleIdentification_eq_of_isTriangleIdentification
    {J : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ)}
    (hJ : IsTriangleIdentification D D' a b c x y z e Ψ J) {v : EnhancedState D → ℤ}
    (hv : ∀ S, v S ≠ 0 → S.state c = true ∨ S.state a = true ∧ S.state b = false) :
    triangleIdentification ℤ hx hyz hxo hyo hzo ha' hb' hc' hmove v = J v :=
  triangleIdentification_apply_eq hx hyz hxo hyo hzo ha' hb' hc' hmove
    (fun S hS => (hJ S hS).imp fun S' h => ⟨h.1,
      (isCarriedTo_iff (ne_of_isOmega3At hx hyz hmove) ha' hb' hc' S S').2 ⟨hS, h.2⟩⟩) hv

end StatementNotions
