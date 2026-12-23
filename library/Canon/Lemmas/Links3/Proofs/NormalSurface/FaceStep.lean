import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Canon.Surface.EmbeddedSphereGraph

/-!
# The rims of the regions of a cell

The boundary of a cell of a `NormalSurfaces.Knottedness.PatternedComplex` is a sphere with a
trivalent graph, given by its darts. When the graph is drawn in the round sphere, with the darts at
a vertex taken clockwise, the permutation `PatternedComplex.next`, which runs along the rims of the
regions, is the official face-tracing permutation `Surface.EmbeddedSphereGraph.faceStep`. Every
trivalent graph in the sphere bounds such a cell.

## Main definitions and results

* `next_eq_faceStep`: the two permutations agree.
* `ball`, `ball_next`: the ball bounded by a trivalent graph in the sphere.
-/

namespace Published3.Links.FaceStep

open NormalSurfaces.Knottedness Surface

variable {V D : Type*} (G : EmbeddedSphereGraph V D)

/-- **Rims are traced alike.** If `e` places the darts of a graph in the sphere in a patterned
complex, with the same flip and with the clockwise rotation, the next dart along the rim of a region
is the next dart in the boundary of a face. -/
theorem next_eq_faceStep {C : PatternedComplex} {e : D → Fin C.size}
    (hflip : ∀ d, C.flip (e d) = e (G.flip d)) (hrot : ∀ d, C.rot (e (G.rotation d)) = e d)
    (d : D) : C.next (e d) = e (G.faceStep d) := by
  have h := hrot (G.rotation.symm (G.flip d))
  rw [Equiv.apply_symm_apply] at h
  rw [PatternedComplex.next_apply, hflip, h]
  rfl

/-- The ball bounded by a sphere with a trivalent graph, whose darts are numbered. All regions lie
in the boundary of the complex. -/
def ball {n : ℕ} (G : EmbeddedSphereGraph V (Fin n))
    (h₃ : ∀ d, G.rotation (G.rotation (G.rotation d)) = d) (h₁ : ∀ d, G.rotation d ≠ d) :
    PatternedComplex where
  size := n
  rot := G.rotation.symm
  flip := G.flip
  kind _ := .lake
  glue := 1
  mark _ := false
  rot_rot_rot d := by simp only [Equiv.symm_apply_eq, h₃]
  rot_ne d h := h₁ d ((Equiv.symm_apply_eq _).1 h).symm
  flip_flip := G.flip_flip
  flip_ne := G.flip_ne
  kind_next _ := rfl
  glue_glue _ := rfl
  glue_ne_iff _ := by simp
  kind_glue _ := rfl
  next_glue_next _ h := by cases h
  glue_not_sameCycle _ h := by cases h
  mark_flip _ := rfl
  mark_glue _ := rfl
  kind_ne_cap_of_mark _ h := by cases h

/-- The rims of the regions of the ball bounded by a graph in the sphere are the boundaries of the
faces of the graph. -/
theorem ball_next {n : ℕ} (G : EmbeddedSphereGraph V (Fin n))
    (h₃ : ∀ d, G.rotation (G.rotation (G.rotation d)) = d) (h₁ : ∀ d, G.rotation d ≠ d) :
    (ball G h₃ h₁).next = G.faceStep :=
  rfl

end Published3.Links.FaceStep
