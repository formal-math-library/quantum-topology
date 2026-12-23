import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop
import Canon.CobordismLow.Structured.Proofs.Local.Faces

/-!
# Maps out of a set of faces

The faces in a downward closed set form a diagram without spatial directions.  A map from it to a
diagram of spaces is a natural choice of vertices for the faces, and a natural choice of edges is a
path of maps.

## Main definitions

* `Supplements.FaceElements s Y l`: natural choices of `l`-simplices.
* `Supplements.FaceElements.toHom`: the map given by vertices.

## Main results

* `Supplements.FaceElements.comp_toHom`: the map on one face.
* `Supplements.FaceElements.π₀_mk_toHom_eq`: the ends of a path.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace Supplements

variable {N r : ℕ} {k : Fin N → SimplexCategory}

/-- Simplices of a diagram for the faces in `s`, natural in the face. -/
structure FaceElements (s : LowerSet (Face r k)) (Y : Diagram N) (l : ℕ) where
  /-- The simplex of a face. -/
  val : ∀ {d : Index N} (g : Index.mk r k ⟶ d), face g ∈ s → (Y.obj d) _⦋l⦌
  /-- The simplices are natural. -/
  map_val : ∀ {d d' : Index N} (g : Index.mk r k ⟶ d) (hg : face g ∈ s) (a : d ⟶ d')
    (ha : face (g ≫ a) ∈ s), (Y.map a).app (op ⦋l⦌) (val g hg) = val (g ≫ a) ha

namespace FaceElements

variable {s : LowerSet (Face r k)} {Y : Diagram N}

/-- The map of diagrams given by vertices for the faces. -/
def toHom (y : FaceElements s Y 0) : (part s).toDiagram ⟶ Y where
  app d :=
    { app := fun L => ↾fun x =>
        (Y.obj d).map (L.unop.const ⦋0⦌ 0).op (y.val (x.1 : Index.mk r k ⟶ d) x.2)
      naturality := fun L L' u => by
        ext x
        exact (Functor.map_comp_apply (Y.obj d) (L.unop.const ⦋0⦌ 0).op u _) }
  naturality d d' a := by
    ext L x
    refine (congrArg ((Y.obj d').map (L.unop.const ⦋0⦌ 0).op) (y.map_val x.1 x.2 a _).symm).trans ?_
    exact (NatTrans.naturality_apply (Y.map a) (L.unop.const ⦋0⦌ 0).op _).symm

/-- The vertex of a face under the map. -/
theorem toHom_app (y : FaceElements s Y 0) {d : Index N} (g : Index.mk r k ⟶ d) (hg : face g ∈ s) :
    (y.toHom.app d).app (op ⦋0⦌) ⟨g, hg⟩ = y.val g hg := by
  change (Y.obj d).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op _ = _
  rw [SimplexCategory.const_eq_id]
  simp

/-- A map of diagrams to the faces in `s` which is given by a face takes values in `s`. -/
theorem mem_of_comp_ι {d : Index N} {g : Index.mk r k ⟶ d} {u : corep d ⟶ (part s).toDiagram}
    (hu : u ≫ (part s).ι = corepMap g) : face g ∈ s := by
  let x : ((corep d).obj d) _⦋0⦌ := 𝟙 d
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hu d) (op ⦋0⦌)) x
  have h₂ : ((u.app d).app (op ⦋0⦌) x).1 = g := Eq.trans h₁ (Category.comp_id g)
  exact h₂ ▸ ((u.app d).app (op ⦋0⦌) x).2

/-- **The map given by vertices on one face** is given by the vertex of that face. -/
theorem comp_toHom (y : FaceElements s Y 0) {d : Index N} {g : Index.mk r k ⟶ d}
    {u : corep d ⟶ (part s).toDiagram} (hu : u ≫ (part s).ι = corepMap g) :
    u ≫ y.toHom = elementMap (y.val g (mem_of_comp_ι hu)) := by
  ext d' L x
  have key : ∀ z : ((part s).toDiagram.obj d').obj L, z.1 = g ≫ x →
      y.val z.1 z.2 = (Y.map x).app (op ⦋0⦌) (y.val g (mem_of_comp_ι hu)) := by
    rintro ⟨_, hz⟩ rfl
    exact (y.map_val g _ x hz).symm
  refine (congrArg ((Y.obj d').map (L.unop.const ⦋0⦌ 0).op) (key _ ?_)).trans
    (NatTrans.naturality_apply (Y.map x) (L.unop.const ⦋0⦌ 0).op _).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hu d') L) x

/-- The path of maps given by edges for the faces. -/
def toHomotopy (y : FaceElements s Y 1) :
    (part s).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y where
  app d :=
    { app := fun L => ↾fun x => (Y.obj d).map (SSet.stdSimplex.objEquiv x.2).op
        (y.val (x.1.1 : Index.mk r k ⟶ d) x.1.2)
      naturality := fun L L' u => by
        ext x
        exact (Functor.map_comp_apply (Y.obj d) (SSet.stdSimplex.objEquiv x.2).op u _) }
  naturality d d' a := by
    ext L x
    refine (congrArg ((Y.obj d').map (SSet.stdSimplex.objEquiv x.2).op)
      (y.map_val x.1.1 x.1.2 a _).symm).trans ?_
    exact (NatTrans.naturality_apply (Y.map a) (SSet.stdSimplex.objEquiv x.2).op _).symm

/-- The end of the path of maps at a vertex of the interval. -/
theorem δ_toHomotopy (y : FaceElements s Y 1) {y₀ : FaceElements s Y 0} {i : Fin 2}
    (h : ∀ {d : Index N} (g : Index.mk r k ⟶ d) hg, (Y.obj d).δ i (y.val g hg) = y₀.val g hg) :
    (Canon.mapSpace (part s).toDiagram Y).δ i y.toHomotopy = Canon.mapSpace.ofHom y₀.toHom := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun L => ?_)
  ext x
  have e : SSet.stdSimplex.objEquiv x.2 = L.unop.const ⦋0⦌ 0 := Subsingleton.elim _ _
  refine Eq.trans ?_ (congrArg ((Y.obj d).map (L.unop.const ⦋0⦌ 0).op) (h x.1.1 x.1.2))
  rw [← e]
  exact Functor.map_comp_apply (Y.obj d) (SimplexCategory.δ i).op
    (SSet.stdSimplex.objEquiv x.2).op _

/-- **The ends of a path of maps** lie in one component. -/
theorem π₀_mk_toHom_eq (y : FaceElements s Y 1) {y₀ y₁ : FaceElements s Y 0}
    (h₀ : ∀ {d : Index N} (g : Index.mk r k ⟶ d) hg, (Y.obj d).δ 1 (y.val g hg) = y₀.val g hg)
    (h₁ : ∀ {d : Index N} (g : Index.mk r k ⟶ d) hg, (Y.obj d).δ 0 (y.val g hg) = y₁.val g hg) :
    SSet.π₀.mk (Canon.mapSpace.ofHom y₀.toHom) = SSet.π₀.mk (Canon.mapSpace.ofHom y₁.toHom) :=
  SSet.π₀.sound (.mk y.toHomotopy (y.δ_toHomotopy h₀) (y.δ_toHomotopy h₁))

end FaceElements

end Supplements
