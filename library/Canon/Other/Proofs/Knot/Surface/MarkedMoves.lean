import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Knot.Surface.MarkedDiagram

/-!
# Reidemeister moves on marked diagrams

A move changes a marked diagram inside an embedded disc only. The local pictures are described by
the crossings of the arcs in the disc and their marked corners; the coordinates of the disc serve
to say which of two branches is above the other, a notion that is meaningful in a disc.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]

variable (I) in
/-- A window: a smooth embedding of the plane into the interior of the surface with injective
differentials. -/
def IsSurfaceWindow (φ : ℝ × ℝ → F) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ ∧ Function.Injective φ ∧
    ∀ z, I.IsInteriorPoint (φ z) ∧ Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z)

/-- The velocity of a curve in the coordinates of a window. -/
def windowVelocity (φ : ℝ × ℝ → F) (γ : ℝ → F) (t : ℝ) : ℝ × ℝ :=
  deriv (fun u => Function.invFun φ (γ u)) t

namespace MarkedDiagram

variable (D : MarkedDiagram I F) {k : ℕ}

/-- The part of the diagram in the unit disc of a window consists exactly of the given disjoint
arcs: each runs in the open disc and ends on its boundary, away from the crossings. -/
def MeetsWindowIn (φ : ℝ × ℝ → F) (arc : Fin k → DiagramArc D.numComponents) : Prop :=
  IsSurfaceWindow I φ ∧
  (∀ p, D.curve p.1 p.2 ∈ φ '' roundDisc 0 1 ↔ ∃ a, (arc a).Contains p) ∧
  (∀ a b p, (arc a).Contains p → (arc b).Contains p → a = b) ∧
  ∀ a, (∀ t ∈ Set.Ioo (arc a).start (arc a).finish,
      D.curve (arc a).component t ∈ φ '' openRoundDisc 0 1) ∧
    ∀ t ∈ ({(arc a).start, (arc a).finish} : Set ℝ),
      D.curve (arc a).component t ∉ φ '' openRoundDisc 0 1 ∧
        ∀ q, D.curve (arc a).component t = D.curve q.1 q.2 → SameParam ((arc a).component, t) q

/-- Two diagrams are related by a change inside a window: outside the open arcs they have the
same parametrised curves and the same marked corners. -/
def IsLocalChange (D D' : MarkedDiagram I F) (φ : ℝ × ℝ → F)
    (e : Fin D.numComponents ≃ Fin D'.numComponents)
    (arc : Fin k → DiagramArc D.numComponents) : Prop :=
  D.MeetsWindowIn φ arc ∧ D'.MeetsWindowIn φ (fun a => (arc a).map e) ∧
    (∀ p : Fin D.numComponents × ℝ, (∀ a, ¬(arc a).ContainsInterior p) →
      D'.curve (e p.1) p.2 = D.curve p.1 p.2) ∧
    ∀ p q : Fin D.numComponents × ℝ, (∀ a, ¬(arc a).ContainsInterior p) →
      (∀ a, ¬(arc a).ContainsInterior q) →
        (D'.IsMarked (e p.1, p.2) (e q.1, q.2) ↔ D.IsMarked p q)

/-- The self-crossings of an arc, each as its pair of increasing parameters. -/
def selfCrossings (α : DiagramArc D.numComponents) : Set (ℝ × ℝ) :=
  {st | α.start < st.1 ∧ st.1 < st.2 ∧ st.2 < α.finish ∧
    D.curve α.component st.1 = D.curve α.component st.2}

/-- The crossings of one arc with another, each as its pair of parameters on the two arcs. -/
def mutualCrossings (α β : DiagramArc D.numComponents) : Set (ℝ × ℝ) :=
  {st | st.1 ∈ Set.Ioo α.start α.finish ∧ st.2 ∈ Set.Ioo β.start β.finish ∧
    D.curve α.component st.1 = D.curve β.component st.2}

/-- In the coordinates of a window the branch `p` is above the branch `q`: the marked corner is
the one swept by `p` turning anticlockwise towards `q`. -/
def IsAboveIn (φ : ℝ × ℝ → F) (p q : Fin D.numComponents × ℝ) : Prop :=
  D.IsMarked p q ↔ 0 < Link.planeCross (windowVelocity φ (D.curve p.1) p.2)
    (windowVelocity φ (D.curve q.1) q.2)

/-- In a window an arc without crossings becomes one with a curl, marked either way. -/
def AddsCurl (D D' : MarkedDiagram I F) (e : Fin D.numComponents ≃ Fin D'.numComponents) :
    Prop :=
  ∃ φ, ∃ arc : Fin 1 → DiagramArc D.numComponents, IsLocalChange D D' φ e arc ∧
    D.selfCrossings (arc 0) = ∅ ∧ (D'.selfCrossings ((arc 0).map e)).encard = 1

/-- In a window two disjoint arcs become arcs that cross twice, the same one above at both
crossings: exactly one of the two crossings has the forward velocities spanning a marked
corner. -/
def AddsBigon (D D' : MarkedDiagram I F) (e : Fin D.numComponents ≃ Fin D'.numComponents) :
    Prop :=
  ∃ φ, ∃ arc : Fin 2 → DiagramArc D.numComponents, IsLocalChange D D' φ e arc ∧
    (∀ a, D.selfCrossings (arc a) = ∅ ∧ D'.selfCrossings ((arc a).map e) = ∅) ∧
    D.mutualCrossings (arc 0) (arc 1) = ∅ ∧
    (D'.mutualCrossings ((arc 0).map e) ((arc 1).map e)).encard = 2 ∧
    ∀ st ∈ D'.mutualCrossings ((arc 0).map e) ((arc 1).map e),
    ∀ uv ∈ D'.mutualCrossings ((arc 0).map e) ((arc 1).map e), st ≠ uv →
      (D'.IsMarked (e (arc 0).component, st.1) (e (arc 1).component, st.2) ↔
        ¬D'.IsMarked (e (arc 0).component, uv.1) (e (arc 1).component, uv.2))

/-- The move `R̄₁` or its inverse: inside a disc an arc without crossings is exchanged for an arc
with one curl, of either kind of marking.
-/
def IsMoveOne (D D' : MarkedDiagram I F) (e : Fin D.numComponents ≃ Fin D'.numComponents) :
    Prop :=
  AddsCurl D D' e ∨ AddsCurl D' D e.symm

/-- The move `R̄₂` or its inverse: inside a disc two disjoint arcs are exchanged for two arcs that
cross twice, marked so that one lies above the other.
-/
def IsMoveTwo (D D' : MarkedDiagram I F) (e : Fin D.numComponents ≃ Fin D'.numComponents) :
    Prop :=
  AddsBigon D D' e ∨ AddsBigon D' D e.symm

/-- The move `R̄₃`: inside a disc three arcs, marked so that they lie one above the other, cross
each other once, and on each arc the order of its two crossings is changed.
-/
def IsMoveThree (D D' : MarkedDiagram I F) (e : Fin D.numComponents ≃ Fin D'.numComponents) :
    Prop :=
  ∃ φ, ∃ arc : Fin 3 → DiagramArc D.numComponents, IsLocalChange D D' φ e arc ∧
    (∀ a, D.selfCrossings (arc a) = ∅ ∧ D'.selfCrossings ((arc a).map e) = ∅) ∧
    (∀ a b, a ≠ b → (D.mutualCrossings (arc a) (arc b)).encard = 1 ∧
      (D'.mutualCrossings ((arc a).map e) ((arc b).map e)).encard = 1) ∧
    (∀ a b, a < b → (∀ st ∈ D.mutualCrossings (arc a) (arc b),
        D.IsAboveIn φ ((arc a).component, st.1) ((arc b).component, st.2)) ∧
      ∀ st ∈ D'.mutualCrossings ((arc a).map e) ((arc b).map e),
        D'.IsAboveIn φ (e (arc a).component, st.1) (e (arc b).component, st.2)) ∧
    ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      ∀ st ∈ D.mutualCrossings (arc a) (arc b), ∀ uv ∈ D.mutualCrossings (arc a) (arc c),
      ∀ st' ∈ D'.mutualCrossings ((arc a).map e) ((arc b).map e),
      ∀ uv' ∈ D'.mutualCrossings ((arc a).map e) ((arc c).map e),
        (st.1 < uv.1 ↔ uv'.1 < st'.1)

/-- One step between marked diagrams, with the correspondence of their components: an isotopy of
the surface or one of the moves `R̄₁`, `R̄₂`, `R̄₃` or their inverses. -/
def IsMoveStep (D D' : MarkedDiagram I F) (e : Fin D.numComponents ≃ Fin D'.numComponents) :
    Prop :=
  IsIsotopicVia D D' e ∨ IsMoveOne D D' e ∨ IsMoveTwo D D' e ∨ IsMoveThree D D' e

/-- One can go from the first diagram to the second by finitely many isotopies of the surface and
moves `R̄₁`, `R̄₂`, `R̄₃` and their inverses; `e` is the correspondence of components that the
sequence defines.
-/
inductive MoveSequence : (D D' : MarkedDiagram I F) →
    (Fin D.numComponents ≃ Fin D'.numComponents) → Prop
  | refl (D : MarkedDiagram I F) : MoveSequence D D (Equiv.refl _)
  | step {D D' D'' : MarkedDiagram I F} {e : Fin D.numComponents ≃ Fin D'.numComponents}
      {f : Fin D'.numComponents ≃ Fin D''.numComponents} :
      MoveSequence D D' e → IsMoveStep D' D'' f → MoveSequence D D'' (e.trans f)

end MarkedDiagram

end Canon
