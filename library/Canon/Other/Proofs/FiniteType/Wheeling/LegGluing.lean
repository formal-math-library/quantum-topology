import Canon.Other.Proofs.FiniteType.JacobiDiagram
import Canon.Other.Proofs.FiniteType.Wheeling.InvolutionGluing
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Sigma.Basic

/-!
# Glueing all legs of an open diagram to legs of another diagram

Given an open diagram `W` and an injection `s` of its legs into the legs of a diagram `D`, each
leg of `W` is glued to its image; the two edges meeting at a glued pair become one edge.

## Main definitions

* `Canon.FiniteType.JacobiDiagram.glueLegs`: the glued diagram.
* `Canon.FiniteType.JacobiDiagram.IsGluingWithLegs`: glueing creates neither a component without
  legs nor a circle without vertices.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {X : Skeleton} {C C' : Type*} (W : JacobiDiagram (Skeleton.circles 0) C')
  (D : JacobiDiagram X C) (s : Fin W.numLegs ↪ Fin D.numLegs)

set_option synthInstance.maxSize 512 in
instance instDecidableEqSumEnds : DecidableEq (W.Ends ⊕ D.Ends) :=
  inferInstanceAs (DecidableEq (W.Ends ⊕ D.Ends))

/-- The edges of two diagrams, as one involution of all their ends. -/
def arcs : Equiv.Perm (W.Ends ⊕ D.Ends) :=
  Function.Involutive.toPerm (Sum.map W.mate D.mate) fun a ↦ by rcases a with a | a <;> simp

theorem arcs_apply (a : W.Ends ⊕ D.Ends) : arcs W D a = Sum.map W.mate D.mate a := rfl

theorem arcs_involutive : Function.Involutive (arcs W D) :=
  fun a ↦ by rcases a with a | a <;> simp [arcs_apply]

theorem arcs_ne (a : W.Ends ⊕ D.Ends) : arcs W D a ≠ a := by
  rcases a with a | a <;> simp only [arcs_apply, Sum.map_inl, Sum.map_inr, ne_eq,
    Sum.inl.injEq, Sum.inr.injEq]
  · exact W.mate_ne a
  · exact D.mate_ne a

/-- The map exchanging each leg of `W` with its image under `s`. -/
def gluingMap : W.Ends ⊕ D.Ends → W.Ends ⊕ D.Ends
  | .inl (.inr (.inr j)) => .inr (legEnd (s j))
  | .inr (.inr (.inr b)) =>
    if h : b ∈ Set.range s then .inl (legEnd (s.invOfMemRange ⟨b, h⟩)) else .inr (legEnd b)
  | a => a

theorem gluingMap_involutive : Function.Involutive (gluingMap W D s) := by
  rintro ((⟨w, i⟩ | p | j) | (⟨w, i⟩ | p | b))
  all_goals try rfl
  · simp only [gluingMap, Set.mem_range_self, dite_true]
    simp
  · by_cases h : b ∈ Set.range s
    · simp only [gluingMap, h, dite_true]
      simp
    · simp [gluingMap, h]

/-- The glueing of the legs of `W` to their images, as an involution of the ends. -/
def gluing : Equiv.Perm (W.Ends ⊕ D.Ends) :=
  (gluingMap_involutive W D s).toPerm _

theorem gluing_apply (a : W.Ends ⊕ D.Ends) : gluing W D s a = gluingMap W D s a := rfl

theorem gluing_involutive : Function.Involutive (gluing W D s) := gluingMap_involutive W D s

/-- The legs of `D` that are left free. -/
def freeLegs : Finset (Fin D.numLegs) :=
  Finset.univ.filter fun b ↦ b ∉ Set.range s

/-- The ends of the glued diagram as the ends that are not glued: the internal vertices of `W`
come first, then those of `D`; the vertices on the skeleton are those of `D`, and the legs are the
free legs of `D` in their order. -/
def freeEnds : End (W.numVertices + D.numVertices) D.numPoints (freeLegs W D s).card ≃
    {a : W.Ends ⊕ D.Ends // gluing W D s a = a} where
  toFun
    | .inl (w, i) => Fin.addCases (fun w ↦ ⟨.inl (vertexEnd w i), rfl⟩)
        (fun w ↦ ⟨.inr (vertexEnd w i), rfl⟩) w
    | .inr (.inl p) => ⟨.inr (.inr (.inl p)), rfl⟩
    | .inr (.inr j) => ⟨.inr (legEnd ((freeLegs W D s).orderIsoOfFin rfl j).1), by
        have h := (Finset.mem_filter.1 ((freeLegs W D s).orderIsoOfFin rfl j).2).2
        simp only [gluing_apply, gluingMap, h, dite_false]⟩
  invFun
    | ⟨.inl (.inl (w, i)), _⟩ => vertexEnd (w.castAdd _) i
    | ⟨.inl (.inr (.inl p)), _⟩ => p.1.elim (fun x ↦ x.elim0) (fun x ↦ x.elim0)
    | ⟨.inl (.inr (.inr j)), h⟩ => absurd h (by simp [gluing_apply, gluingMap])
    | ⟨.inr (.inl (w, i)), _⟩ => vertexEnd (w.natAdd _) i
    | ⟨.inr (.inr (.inl p)), _⟩ => .inr (.inl p)
    | ⟨.inr (.inr (.inr b)), h⟩ =>
      legEnd (((freeLegs W D s).orderIsoOfFin rfl).symm ⟨b, Finset.mem_filter.2
        ⟨Finset.mem_univ b, fun hb ↦ by
          simp [gluing_apply, gluingMap, Set.mem_range.1 hb] at h⟩⟩)
  left_inv := by
    rintro (⟨w, i⟩ | p | j)
    · refine Fin.addCases (fun w ↦ ?_) (fun w ↦ ?_) w <;> simp
    · rfl
    · exact congrArg legEnd (OrderIso.symm_apply_apply _ j)
  right_inv := by
    rintro ⟨(⟨w, i⟩ | p | j) | (⟨w, i⟩ | p | b), h⟩
    · simp
    · exact p.1.elim (fun x ↦ x.elim0) (fun x ↦ x.elim0)
    · simp [gluing_apply, gluingMap] at h
    · simp
    · rfl
    · simp

/-- The diagram obtained by glueing each leg of the open diagram `W` to its image under `s`: its
internal vertices are those of both, with their cyclic orders, and every chain of edges through
glued pairs is one edge. A closed chain, with no vertex, is forgotten; `IsGluingWithLegs` says
when there is none. -/
def glueLegs : JacobiDiagram X C where
  numVertices := W.numVertices + D.numVertices
  numPoints := D.numPoints
  numLegs := (freeLegs W D s).card
  colour j := D.colour ((freeLegs W D s).orderIsoOfFin rfl j).1
  mate a := (freeEnds W D s).symm
    (glueArcs (arcs_involutive W D) (gluing_involutive W D s) (freeEnds W D s a))
  mate_involutive a := by
    simp only [Equiv.apply_symm_apply]
    exact (congrArg (freeEnds W D s).symm
      (glueEnd_involutive (arcs_involutive W D) (gluing_involutive W D s) _)).trans
      ((freeEnds W D s).symm_apply_apply a)
  mate_ne a h := glueArcs_apply_ne (arcs_involutive W D) (gluing_involutive W D s)
    (arcs_ne W D) _ (by simpa using congrArg (freeEnds W D s) h)

/-- Glueing by `s` keeps a leg, or a vertex on the skeleton, in every component: the glued diagram
has no closed component and no glued pair lies on a circle without vertices. -/
def IsGluingWithLegs : Prop :=
  (∀ a, gluing W D s a ≠ a → ∃ b, gluing W D s b = b ∧
    Relation.ReflTransGen (fun p q ↦ q = arcs W D p ∨ q = gluing W D s p) b a) ∧
  (glueLegs W D s).HasNoClosedComponent

end Canon.FiniteType.JacobiDiagram
