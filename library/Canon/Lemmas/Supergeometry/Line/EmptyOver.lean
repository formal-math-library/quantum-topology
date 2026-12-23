import Canon.Lemmas.Supergeometry.Line.BordismOver
import Canon.Lemmas.Supergeometry.Line.ConstantMap
import Canon.Lemmas.Supergeometry.Line.EmptyObject

/-!
# The empty object over a manifold

The empty object has exactly one smooth map to every manifold, and there is exactly one map between
bordisms with empty core over a manifold.

## Main definitions

* `Supermanifold.emptyOver I X S`: the empty object over `S` with its map to the manifold `X`.
* `Supermanifold.LineBordism.Over.unionEmpty B`: a bordism over `X` as the disjoint union of the
  empty one and itself.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S' S : Supermanifold.{u}} {f : Hom S' S}

variable (I X S) in
/-- The empty object with its map to a manifold. -/
def emptyOver : LineObject.Over I X S :=
  ⟨emptyObject S, default⟩

instance : IsEmpty (emptyOver I X S).1.total.space := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty (emptyOver I X S).1.core.space := inferInstanceAs (IsEmpty PEmpty)

namespace LineBordism.Over

variable {A₀' A₁' : LineObject.Over I X S'} {A₀ A₁ : LineObject.Over I X S}

instance {A : LineObject.Over I X S} [h : IsEmpty A.1.core.space] : IsEmpty (refl A).core :=
  ⟨fun x => let ⟨y, _⟩ := (core_refl A.1).subset x.2; h.elim y⟩

/-- There is one map between bordisms with empty core over a manifold. -/
instance {B' : Over A₀' A₁'} {B : Over A₀ A₁} [IsEmpty B'.core] [IsEmpty B.core] :
    Unique (Map f B' B) where
  default := ⟨default, LineBordism.Map.isFibrewise_of_isEmpty _, Germ.isOver_of_isEmpty _ _ _⟩
  uniq _ := Map.toMap_injective (Subsingleton.elim _ _)

/-- A bordism over a manifold is the disjoint union of the empty one and itself. -/
def unionEmpty (B : Over A₀ A₁) : Union (refl (emptyOver I X S)) B B :=
  ⟨default, .id _, B.toLineBordism.isUnion_empty, Germ.isOver_of_isEmpty _ _ _, Germ.isOver_id _ _⟩

end LineBordism.Over

end Supermanifold

end
