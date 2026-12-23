import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Segal spaces and complete Segal spaces

A Segal space is a simplicial object in Kan complexes whose Segal squares are homotopy pullbacks.
It is complete when the space of objects maps by a weak equivalence onto the space of invertible
morphisms, the union of the components of invertible edges in the space of morphisms.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

/-- A simplicial space: a simplicial object in simplicial sets.

-/
abbrev SimplicialSpace := SimplicialObject SSet.{u}

namespace SimplicialSpace

variable (X : SimplicialSpace)

/-- The inclusion of `[m]` as the first `m + 1` vertices of `[m + l]`. -/
def frontIncl (m l : ℕ) : (⦋m⦌ : SimplexCategory) ⟶ ⦋m + l⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ Fin.castLE (Nat.succ_le_succ (Nat.le_add_right m l)) i,
    fun _ _ h ↦ h⟩

/-- The inclusion of `[l]` as the last `l + 1` vertices of `[m + l]`. -/
def backIncl (m l : ℕ) : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + l⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ Fin.natAdd m i, fun _ _ h ↦ Nat.add_le_add_left h m⟩

/-- The last vertex of the front part is the first vertex of the back part. -/
theorem frontIncl_comp_last (m l : ℕ) :
    SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ frontIncl m l =
      SimplexCategory.const ⦋0⦌ ⦋l⦌ 0 ≫ backIncl m l := by
  ext i
  simp [frontIncl, backIncl, SimplexCategory.const]
  rfl

/-- A point of the space of morphisms has a left and a right inverse up to homotopy: it is, up to
a path, the first edge of a triangle whose composite edge is, up to a path, an identity, and
likewise the second edge of such a triangle. For a Segal space this says that its class in the
homotopy category has a left and a right inverse.

-/
def IsInvertibleEdge (f : (X _⦋1⦌) _⦋0⦌) : Prop :=
  (∃ (s : (X _⦋2⦌) _⦋0⦌) (z : (X _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk ((X.δ 2).app _ s) = SSet.π₀.mk f ∧
        SSet.π₀.mk ((X.δ 1).app _ s) = SSet.π₀.mk ((X.σ 0).app _ z)) ∧
    ∃ (t : (X _⦋2⦌) _⦋0⦌) (z : (X _⦋0⦌) _⦋0⦌),
      SSet.π₀.mk ((X.δ 0).app _ t) = SSet.π₀.mk f ∧
        SSet.π₀.mk ((X.δ 1).app _ t) = SSet.π₀.mk ((X.σ 0).app _ z)

/-- The space of invertible morphisms: the union of the path components of the invertible edges
in the space of morphisms.

-/
def invertibleEdges : (X _⦋1⦌).Subcomplex :=
  componentsSubcomplex _ {c | ∃ f, SSet.π₀.mk f = c ∧ X.IsInvertibleEdge f}

/-- Identities are invertible. -/
theorem isInvertibleEdge_σ (z : (X _⦋0⦌) _⦋0⦌) : X.IsInvertibleEdge ((X.σ 0).app _ z) := by
  let s := (X.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app _ z
  have key : ∀ i : Fin 3, (X.δ i).app _ s = (X.σ 0).app _ z := by
    intro i
    simp only [s, SimplicialObject.δ_def, SimplicialObject.σ_def, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp]
    rw [Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
      (SimplexCategory.σ 0)]
  exact ⟨⟨s, z, congrArg _ (key _), congrArg _ (key _)⟩, s, z, congrArg _ (key _),
    congrArg _ (key _)⟩

/-- The degeneracy map from objects to invertible morphisms. -/
def toInvertibleEdges : X _⦋0⦌ ⟶ (X.invertibleEdges : SSet) :=
  SSet.Subcomplex.lift (X.σ 0) (by
    rintro a _ ⟨x, rfl⟩ j
    rw [← NatTrans.naturality_apply]
    exact ⟨_, rfl, X.isInvertibleEdge_σ _⟩)

/-- The two halves of a simplex agree at their common vertex. -/
theorem map_frontIncl_last (m l : ℕ) :
    X.map (frontIncl m l).op ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
      X.map (backIncl m l).op ≫ X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op := by
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, frontIncl_comp_last]

/-- A Segal space: every level is a Kan complex and every Segal square is a homotopy
pullback.

-/
structure IsSegalSpace : Prop where
  /-- Spaces are Kan complexes. -/
  isKan : ∀ a, SSet.KanComplex (X.obj a)
  /-- The Segal condition. -/
  segal : ∀ m l, haveI := isKan (op ⦋0⦌)
    IsHomotopyPullback (f := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (g := X.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op)
      (X.map (frontIncl m l).op) (X.map (backIncl m l).op) (X.map_frontIncl_last m l)

/-- A complete Segal space: a Segal space whose degeneracy from objects to invertible morphisms
is a weak equivalence.

-/
structure IsCompleteSegalSpace : Prop extends IsSegalSpace X where
  /-- Every invertible morphism is an identity up to a path, coherently. -/
  complete : IsWeakEquivalence X.toInvertibleEdges

end SimplicialSpace

end Canon
