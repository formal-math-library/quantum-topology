/-
The maps of the closure of a glued space of ideal triangles: the inclusion of the surface, the
cut closure and its projection, and the wall.
-/
import Canon.Lemmas.Skein.Closure.Pattern
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Lemmas.Surface.IdealRealization.Orientation
import Canon.Skein.BoundaryTangle

/-!
# The closure of a glued space of ideal triangles: maps

Let `P` be a closure pattern (`Surface.ClosurePattern`) of a labelling `side₀` of the sides of
a family of ideal triangles.  The glued space `S` of `side₀` is included in the glued space of
the closure `P.side`, a surface without boundary.  The closure cut open along all the sides of
the triangles of the fans is the glued space of `P.cutSide`: the disjoint union of `S` and of
the triangles of the fans.

## Main definitions

* `Surface.ClosurePattern.incl`: the inclusion of the surface in its closure.
* `Surface.ClosurePattern.cutIncl`, `Surface.ClosurePattern.earMap y`,
  `Surface.ClosurePattern.proj`: the inclusions of the surface and of the triangles of the fans
  in the cut closure, and the projection of the cut closure onto the closure.
* `Surface.ClosurePattern.wall`: the union of the sides of the triangles of the fans, in the
  closure.
* `Surface.ClosurePattern.sideSet b`: the boundary side `b`, as a subset of the surface.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)

instance [hs : Fact (SideLeTwo side₀)] : Fact (SideLeTwo P.side) :=
  ⟨P.sideLeTwo_side hs.out⟩

instance [hs : Fact (SideLeTwo side₀)] : Fact (SideLeTwo P.cutSide) :=
  ⟨P.sideLeTwo_cutSide hs.out⟩

/-- The inclusion of the glued space of a labelling in the glued space of its closure. -/
def incl : IdealRealization side₀ → IdealRealization P.side :=
  IdealRealization.map Sum.inl Sum.inl_injective Label.old fun _ _ => rfl

/-- The inclusion of the glued space of a labelling in the cut closure. -/
def cutIncl : IdealRealization side₀ → IdealRealization P.cutSide :=
  IdealRealization.map Sum.inl Sum.inl_injective Sum.inl fun _ _ => rfl

/-- The triangle `y` of a fan, as a map from the model triangle to the cut closure. -/
def earMap (y : P.Ear) : ModelTriangle.{u} → IdealRealization P.cutSide :=
  IdealRealization.map (fun _ => Sum.inr y) (fun _ _ _ => Subsingleton.elim _ _)
    (fun k => Sum.inr (y, k)) fun _ _ => rfl

/-- The projection of the cut closure onto the closure, which glues the sides of the triangles
of the fans. -/
def proj : IdealRealization P.cutSide → IdealRealization P.side :=
  IdealRealization.map id Function.injective_id P.cutLabel fun f k => P.side_eq_cutLabel f k

/-- The inclusion of the surface on the points of a face. -/
@[simp]
theorem incl_mk (f : F) (x : idealTriangle) :
    P.incl (IdealRealization.mk side₀ f x) = IdealRealization.mk P.side (Sum.inl f) x :=
  rfl

/-- The inclusion of the surface in the cut closure on the points of a face. -/
@[simp]
theorem cutIncl_mk (f : F) (x : idealTriangle) :
    P.cutIncl (IdealRealization.mk side₀ f x) = IdealRealization.mk P.cutSide (Sum.inl f) x :=
  rfl

/-- The projection of the cut closure restricts to the inclusion of the surface. -/
theorem proj_cutIncl (z : IdealRealization side₀) : P.proj (P.cutIncl z) = P.incl z := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rfl

/-- The *wall* of the closure: the union of the sides of the triangles of the fans. -/
def wall : Set (IdealRealization P.side) :=
  {z | ∃ (y : P.Ear) (x : idealTriangle) (k : Fin 3),
    (x : Fin 3 → ℝ) k = 0 ∧ IdealRealization.mk P.side (Sum.inr y) x = z}

/-- The boundary side `b` of the labelling, as a subset of the glued space. -/
def sideSet (b : BoundarySide side₀) : Set (IdealRealization side₀) :=
  {z | ∃ x : idealTriangle,
    (x : Fin 3 → ℝ) (b.1.2 + 2) = 0 ∧ IdealRealization.mk side₀ b.1.1 x = z}

end ClosurePattern

end Surface
