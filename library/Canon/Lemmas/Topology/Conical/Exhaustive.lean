/-
Morphisms of families of singular manifolds on points.
-/
import Canon.Topology.Stratified.Conical.Families

/-!
# Morphisms of families of singular manifolds on points

A morphism of families of singular manifolds is a partial injection on points: the points of the
members that are sent to members go to their images.  A morphism is exhaustive when every point of
its target is an image, so when it exhibits each member of the target as a disjoint union.

## Main definitions

* `Topology.SnglrFam.SendsPoint`: a point goes to a point.
* `Topology.SnglrFam.IsExhaustive`: every point of the target is an image.

## Main results

* `Topology.SnglrFam.sendsPoint_comp_iff`, `Topology.SnglrFam.sendsPoint_id_iff`.
* `Topology.SnglrFam.SendsPoint.left_unique`: the partial map is injective.
-/

open CategoryTheory Opposite Simplicial Set

noncomputable section

namespace Topology.SnglrFam

variable {X Y Z : SnglrFam}

/-- A point of a family: an index and a point of the member. -/
abbrev Pt (X : SnglrFam) : Type :=
  Σ i : Fin X.card, (X.mem i).space.carrier

/-- The morphism `g` sends the point `p` to the point `q`. -/
def SendsPoint (g : X ⟶ Y) (p : X.Pt) (q : Y.Pt) : Prop :=
  ∃ h : HomSimplex.index g p.1 = some q.1, (HomSimplex.map g p.1 q.1 h).1 (0, p.2) = q.2

/-- The morphism `g` is exhaustive: every point of its target is the image of a point. -/
def IsExhaustive (g : X ⟶ Y) : Prop :=
  ∀ q, ∃ p, SendsPoint g p q

/-- The images of a morphism are the points in the ranges of its embeddings. -/
theorem exists_sendsPoint_iff (g : X ⟶ Y) (q : Y.Pt) :
    (∃ p, SendsPoint g p q) ↔
      ∃ (i : Fin X.card) (h : HomSimplex.index g i = some q.1),
        q.2 ∈ range fun x => (HomSimplex.map g i q.1 h).1 (0, x) :=
  ⟨fun ⟨⟨i, x⟩, h, hx⟩ => ⟨i, h, x, hx⟩, fun ⟨i, h, x, hx⟩ => ⟨⟨i, x⟩, h, hx⟩⟩

/-- A point of a member that is sent to a member has an image. -/
theorem exists_sendsPoint (g : X ⟶ Y) (p : X.Pt) {l : Fin Y.card}
    (h : HomSimplex.index g p.1 = some l) : ∃ q, SendsPoint g p q :=
  ⟨⟨l, (HomSimplex.map g p.1 l h).1 (0, p.2)⟩, h, rfl⟩

/-- A point has one image at most. -/
theorem SendsPoint.right_unique {g : X ⟶ Y} {p : X.Pt} {q q' : Y.Pt} (h : SendsPoint g p q)
    (h' : SendsPoint g p q') : q = q' := by
  obtain ⟨j, y⟩ := q
  obtain ⟨j', y'⟩ := q'
  obtain ⟨h, hy⟩ := h
  obtain ⟨h', hy'⟩ := h'
  obtain rfl : j = j' := Option.some_injective _ (h.symm.trans h')
  obtain rfl : y = y' := hy.symm.trans hy'
  rfl

/-- The partial map of points is injective. -/
theorem SendsPoint.left_unique {g : X ⟶ Y} {p p' : X.Pt} {q : Y.Pt} (h : SendsPoint g p q)
    (h' : SendsPoint g p' q) : p = p' := by
  obtain ⟨i, x⟩ := p
  obtain ⟨i', x'⟩ := p'
  obtain ⟨h, hx⟩ := h
  obtain ⟨h', hx'⟩ := h'
  obtain rfl : i = i' := by
    by_contra hne
    exact disjoint_left.1 (HomSimplex.disjoint g i i' q.1 h h' hne 0) ⟨x, hx⟩ ⟨x', hx'⟩
  obtain rfl : x = x' := congrArg Prod.snd
    ((HomSimplex.map g i q.1 h).2.1.injective (a₁ := (0, x)) (a₂ := (0, x'))
      (Prod.ext rfl (hx.trans hx'.symm)))
  rfl

/-- The identity sends every point to itself. -/
theorem sendsPoint_id_iff (p q : X.Pt) : SendsPoint (𝟙 X) p q ↔ p = q := by
  refine ⟨fun h => h.right_unique ?_ |>.symm, fun h => h ▸ ?_⟩
  all_goals exact ⟨rfl, rfl⟩

/-- The images of a composite are the images of images. -/
theorem sendsPoint_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) (p : X.Pt) (r : Z.Pt) :
    SendsPoint (f ≫ g) p r ↔ ∃ q, SendsPoint f p q ∧ SendsPoint g q r := by
  have key : ∀ (j : Fin Y.card) (h : HomSimplex.index (f ≫ g) p.1 = some r.1)
      (hj : HomSimplex.index f p.1 = some j) (hl : HomSimplex.index g j = some r.1),
      (HomSimplex.map (f ≫ g) p.1 r.1 h).1 (0, p.2) =
        (HomSimplex.map g j r.1 hl).1 (0, (HomSimplex.map f p.1 j hj).1 (0, p.2)) :=
    fun j h hj hl => by
      change (compMap f g p.1 r.1 h).1 (0, p.2) = _
      rw [compMap_eq f g h hj hl]
      rfl
  constructor
  · rintro ⟨h, hx⟩
    obtain ⟨j, hj, hl⟩ := exists_of_bind_eq (f := f) (g := g) h
    exact ⟨⟨j, (HomSimplex.map f p.1 j hj).1 (0, p.2)⟩, ⟨hj, rfl⟩, hl,
      (key j h hj hl).symm.trans hx⟩
  · rintro ⟨⟨j, y⟩, ⟨hj, hy⟩, hl, hx⟩
    dsimp only at hj hy hl hx
    subst hy
    have h : HomSimplex.index (f ≫ g) p.1 = some r.1 :=
      (congrArg (fun o => o.bind (HomSimplex.index g)) hj).trans hl
    exact ⟨h, (key j h hj hl).trans hx⟩

end Topology.SnglrFam

end
