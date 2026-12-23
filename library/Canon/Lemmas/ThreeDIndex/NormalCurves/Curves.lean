/-
Oriented closed curves in normal position on the boundary of an ideal triangulation.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceFamily
import Canon.Lemmas.ThreeDIndex.NormalCurves.Chart
import Canon.Lemmas.Topology.CircleDegree
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Closed curves in normal position

Disjoint unions of oriented simple closed curves on the boundary of an ideal triangulation that meet
every truncation triangle in arcs each cutting off one corner, their normal isotopies, and the
records of their arcs in the sense of `TuraevViro.GluedTetrahedra.NormalMulticurve`.

## Main definitions

* `TuraevViro.GluedTetrahedra.NormalCurves`: disjoint simple closed curves in normal position.
* `TuraevViro.GluedTetrahedra.NormalCurves.HasArcs`: the directions of the arcs of the curves.
* `TuraevViro.GluedTetrahedra.NormalCurves.IsNormallyIsotopic`: normal isotopy.
-/

noncomputable section

open Set Equiv NormalSurface

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- Finitely many disjoint oriented simple closed curves on the boundary, in normal position: they
meet every truncation triangle in disjoint arcs, each of which cuts off one corner. -/
structure NormalCurves (T : GluedTetrahedra M) where
  /-- The number of curves. -/
  count : ℕ
  /-- The curves. -/
  curve : Fin count → C(Circle, M)
  /-- They are simple and disjoint. -/
  injective : Function.Injective fun x : Fin count × Circle => curve x.1 x.2
  /-- They lie on the boundary. -/
  mem_surface : ∀ i z, curve i z ∈ T.truncationSurface
  /-- They meet every triangle in disjoint normal arcs. -/
  exists_layout : ∀ t a, ∃ n L, IsArcLayout a n L ∧
    layoutUnion n L = {x ∈ faceSet a | ∃ i z, T.triangleChart t a x = curve i z}

namespace NormalCurves

variable {T : GluedTetrahedra M} (c : T.NormalCurves)

/-- The points of a triangle that lie on the curves. -/
def part (t : T.Tet) (a : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {x ∈ faceSet a | ∃ i z, T.triangleChart t a x = c.curve i z}

/-- The points of the curves on glued sides correspond. -/
theorem permPoint_mem_part_iff {t : T.Tet} {a b : Fin 4} (hab : a ≠ b)
    {x : stdSimplex ℝ (Fin 4)} (hb : (x : Fin 4 → ℝ) b = 0) :
    permPoint (T.gluingPerm t b) x ∈ c.part (T.neighbourSide t b).1 (T.gluingPerm t b a) ↔
      x ∈ c.part t a := by
  have hg := fun hx => triangleChart_glue (T := T) (t := t) (x := x) hab hx hb
  refine ⟨fun ⟨hx, h⟩ => ?_, fun ⟨hx, h⟩ => ⟨(permPoint_mem_faceSet_iff _ x a).2 hx, ?_⟩⟩
  · rw [permPoint_mem_faceSet_iff] at hx
    exact ⟨hx, hg hx ▸ h⟩
  · rwa [hg hx]

/-- One of the curves runs through the arc `A` of a triangle from the side opposite to `b` to the
side opposite to `d`: its parameter increases along the arc in this direction. -/
def RunsAlong (t : T.Tet) (a : Fin 4) (A : Set (stdSimplex ℝ (Fin 4))) (b d : Fin 4) : Prop :=
  ∃ (i : Fin c.count) (p : C(unitInterval, stdSimplex ℝ (Fin 4))) (θ : C(unitInterval, ℝ)),
    Function.Injective p ∧ range p = A ∧ (p 0 : Fin 4 → ℝ) b = 0 ∧ (p 1 : Fin 4 → ℝ) d = 0 ∧
      StrictMono θ ∧ ∀ u, T.triangleChart t a (p u) = c.curve i (Circle.exp (θ u))

/-- The arcs of the curves at each corner of a triangle, numbered from the corner, are as many as
there are directions in the list `arcs t a b`, and have these directions: `true` is anticlockwise
around the corner, which is at the corner `π 2`, for an even ordering `π`, from the side opposite to
`π 3` to the side opposite to `π 1`. -/
def HasArcs (arcs : T.Tet → Fin 4 → Fin 4 → List Bool) : Prop :=
  ∀ t a, ∃ L, IsArcLayout a (fun b => (arcs t a b).length) L ∧
    layoutUnion (fun b => (arcs t a b).length) L = c.part t a ∧
      ∀ π : Perm (Fin 4), Perm.sign π = 1 → π 0 = a → ∀ k (hk : k < (arcs t a (π 2)).length),
        if (arcs t a (π 2))[k] then c.RunsAlong t a (L (π 2) k) (π 3) (π 1)
        else c.RunsAlong t a (L (π 2) k) (π 1) (π 3)

/-- An isotopy of the boundary that moves every truncation triangle, and each of its sides, in
itself. -/
structure IsSurfaceIsotopy (Φ : C(unitInterval × T.truncationSurface, T.truncationSurface)) :
    Prop where
  /-- It begins with the identity. -/
  zero : ∀ x, Φ (0, x) = x
  /-- At every time it is a bijection. -/
  bijective : ∀ s, Function.Bijective fun x => Φ (s, x)
  /-- It comes from an isotopy of every triangle which keeps the sides. -/
  exists_faceMap : ∀ t a, ∃ Ψ : unitInterval → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4),
    (∀ s, IsFaceMap a (Ψ s)) ∧ (∀ x ∈ faceSet a, Ψ 0 x = x) ∧
      ContinuousOn (fun p : unitInterval × stdSimplex ℝ (Fin 4) => Ψ p.1 p.2) (univ ×ˢ faceSet a) ∧
        ∀ s, ∀ x ∈ faceSet a, ∀ y : T.truncationSurface, (y : M) = T.triangleChart t a x →
          (Φ (s, y) : M) = T.triangleChart t a (Ψ s x)

/-- **Normal isotopy** of oriented multicurves: an isotopy of the boundary that keeps all triangles
and their sides carries the curves to those of the other family, up to their order and changes of
the parameters that keep the orientation. -/
def IsNormallyIsotopic (c c' : T.NormalCurves) : Prop :=
  ∃ Φ : C(unitInterval × T.truncationSurface, T.truncationSurface), IsSurfaceIsotopy Φ ∧
    ∃ σ : Fin c.count ≃ Fin c'.count, ∀ i, ∃ h : Circle ≃ₜ Circle,
      Circle.degree (h : C(Circle, Circle)) = 1 ∧
        ∀ z, (Φ (1, ⟨c.curve i z, c.mem_surface i z⟩) : M) = c'.curve (σ i) (h z)

end NormalCurves

end TuraevViro.GluedTetrahedra

end
