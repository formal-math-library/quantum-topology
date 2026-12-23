/-
The torus with one puncture, glued from two triangles.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# The torus with one puncture

Two triangles whose sides `0`, `1`, `2` are glued in pairs, as an ideal triangulation of the
glued space punctured at the images of the corners.
-/

namespace Surface.PuncturedIdealTriangulation.RepresentationSanity

/-- The side pattern of the torus with one puncture. -/
def torusPattern : Fin 2 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 1, 2]]

/-- The torus with one puncture, triangulated by two triangles. -/
noncomputable def torus :
    PuncturedIdealTriangulation (ClosedRealization torusPattern)
      (Set.range fun c : Fin 2 × Fin 3 =>
        ClosedRealization.mk torusPattern c.1 (triangleCorner c.2)) (Fin 2) (Fin 3) :=
  ofSide torusPattern (by decide) (by unfold SideLeTwo; decide)

/-- All corners of the torus go to one point. -/
theorem mk_torus_corner (f : Fin 2) (k : Fin 3) :
    ClosedRealization.mk torusPattern f (triangleCorner k) =
      ClosedRealization.mk torusPattern 0 (triangleCorner 0) := by
  have key : ∀ (g : Fin 2) (l : Fin 3),
      ClosedRealization.mk torusPattern g (triangleCorner l) =
        ClosedRealization.mk torusPattern (g + 1) (triangleCorner (l + 1)) := by
    intro g l
    refine Quot.sound ⟨l, l, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h' : g = g + 1 := (Prod.mk.inj h).1
      clear h
      revert g
      decide
    · fin_cases g <;> rfl
    all_goals fin_cases l <;> simp [triangleCorner]
  have h0 := key 0 0
  have h1 := key 1 1
  have h2 := key 0 2
  have h3 := key 1 0
  have h4 := key 0 1
  have h5 := key 1 2
  simp only [show (1 : Fin 2) + 1 = 0 from rfl, show (0 : Fin 2) + 1 = 1 from rfl,
    show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2 h3 h4 h5
  fin_cases f <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact h4.trans h5
  · exact h2.trans (h3.trans (h4.trans h5))
  · exact h3.trans (h4.trans h5)
  · exact h0.symm
  · exact h5

end Surface.PuncturedIdealTriangulation.RepresentationSanity
