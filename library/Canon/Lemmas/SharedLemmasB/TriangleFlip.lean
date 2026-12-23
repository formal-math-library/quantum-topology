import Canon.Diagram.TriangleMove
import Canon.Lemmas.KhovanovR3.Flip

/-!
# Moving a strand across a triangle: the two definitions agree

The third Reidemeister move at a named triangle of a diagram code is defined twice: as
`Diagram.PD.IsOmega3At`, with a bijection of the crossings, a turn of each crossing and a map of the
ends of the arcs, and as `KhovanovR3.IsFlipVia`, with a bijection of the crossings and one of the
darts.  The second says nothing of the three darts being the corners of a triangle, of the layers of
its strands and of the components without crossings.  With these conditions added the two agree.

## Main results

* `SharedLemmasB.TriangleFlip.isOmega3At_iff`: the two definitions agree, the turns of the crossings
  and the map of the ends of the arcs being read off the bijection of the darts.
* `SharedLemmasB.TriangleFlip.exists_isFlipVia_iff`: at a triangle whose strands lie in three layers,
  a diagram is the flipped diagram in one sense exactly when it is so in the other.
-/

open Diagram KhovanovR3

namespace SharedLemmasB.TriangleFlip

variable {D D' : PD} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing}

/-- The bijection of the darts that covers a bijection of the crossings and turns each crossing. -/
def dartEquiv (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4) : D.Dart ≃ D'.Dart where
  toFun d := (e d.1, d.2 + r d.1)
  invFun d := (e.symm d.1, d.2 - r (e.symm d.1))
  left_inv d := by simp
  right_inv d := by simp

/-- **The third Reidemeister move at a triangle is the flip of that triangle.** -/
theorem isOmega3At_iff {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart} :
    D.IsOmega3At D' x y z e r Ψ ↔
      IsTriangle D x y z ∧ ¬(D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z) ∧
        D'.loops = D.loops ∧ ∃ Φ : D.Dart ≃ D'.Dart, IsFlipVia D D' x y z e Φ ∧
          (∀ d, Φ d = (e d.1, d.2 + r d.1)) ∧ ∀ u, Ψ u = Φ (D.trianglePerm x y z u) := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, hl, ho, hΨ, he, hn⟩
    have ht : IsTriangle D x y z := ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    refine ⟨ht, hl, hn, dartEquiv e r, ⟨fun _ => rfl, fun d => ?_, fun d => ?_, ho⟩,
      fun _ => rfl, hΨ⟩
    · exact Prod.ext rfl (add_right_comm _ _ _)
    · have h := he (D.trianglePerm x y z d)
      rw [hΨ, hΨ, trianglePerm_trianglePerm ht] at h
      exact h
  · rintro ⟨ht, hl, hn, Φ, hF, hΦ, hΨ⟩
    refine ⟨ht.ne_ab, ht.ne_bc, ht.ne_ac, ht.edge_a, ht.edge_b, ht.edge_c, hl, fun u => ?_,
      fun u => ?_, fun u => ?_, hn⟩
    · rw [← hΦ]
      exact hF.isOver u
    · rw [hΨ, hΦ]
    · rw [hΨ, hΨ, hF.edge, flipEdge, trianglePerm_trianglePerm ht]

/-- At a triangle whose strands lie in three layers, a diagram with the same number of components
without crossings is the flipped diagram in one sense exactly when it is so in the other. -/
theorem exists_isFlipVia_iff (ht : IsTriangle D x y z)
    (hl : ¬(D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z)) (hn : D'.loops = D.loops) :
    (∃ Φ, IsFlipVia D D' x y z e Φ) ↔ ∃ r Ψ, D.IsOmega3At D' x y z e r Ψ := by
  constructor
  · rintro ⟨Φ, hF⟩
    refine ⟨fun k => (Φ (k, 0)).2, fun u => Φ (D.trianglePerm x y z u),
      isOmega3At_iff.2 ⟨ht, hl, hn, Φ, hF, fun d => ?_, fun _ => rfl⟩⟩
    have h := hF.add (d.1, 0) d.2
    rw [zero_add] at h
    exact h.symm.trans (Prod.ext (hF.fst _) (add_comm _ _))
  · rintro ⟨r, Ψ, h⟩
    obtain ⟨-, -, -, Φ, hF, -⟩ := isOmega3At_iff.1 h
    exact ⟨Φ, hF⟩

end SharedLemmasB.TriangleFlip
