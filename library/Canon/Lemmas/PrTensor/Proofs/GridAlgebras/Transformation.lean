/-
Transformations from diagrams of categories on grids to the points of a plane.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Pairs
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Reading
import Canon.Lemmas.PrTensor.Proofs.LineAlgebras.Transformation
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.PointFunctor

/-!
# Transformations to the points of a plane

A transformation from a diagram of categories, indexed by the grids in `[a] × [b]`, to the diagram
of the points of a plane is given by its values at the pairs of chains.

## Main definitions

* `PrTensor.PairTrans.trans`: the transformation with given values at the pairs of chains.
-/

noncomputable section

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans)

namespace PrTensor

universe u

variable {I : Fin 2 → SimplexCategory} {m n m' n' m'' n'' : ℕ}

section

/-- A grid is the pair of its chains. -/
theorem pairGrid_eta (g : Grid.{u} I) :
    pairGrid (g.unop.hom 0).toOrderHom (g.unop.hom 1).toOrderHom = g := by
  obtain ⟨⟨⟨a⟩, ⟨⟨⟩⟩, f⟩⟩ := g
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℕ, a = pairShape p q :=
    ⟨(a 0).len, (a 1).len, funext fun i => match i with
      | 0 => rfl
      | 1 => rfl⟩
  exact congrArg (fun f => Opposite.op (Over.mk f)) (deltaHom_ext rfl rfl)

/-- The vertex of the nerve that a pair of chains is. -/
abbrev pairVertex (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) : (NDelta.over.{u + 2} I) _⦋0⦌ :=
  nerveEquiv.symm (pairGrid.{u} x y)

/-- A vertex of the nerve is the pair of its chains. -/
theorem pairVertex_gridChain (s : (NDelta.over.{u + 2} I) _⦋0⦌) :
    pairVertex (gridChain s 0) (gridChain s 1) = s :=
  (congrArg nerveEquiv.symm (pairGrid_eta (nerveEquiv s))).trans (nerveEquiv.symm_apply_apply s)

variable {x : Fin (m + 1) →o Fin ((I 0).len + 1)} {y : Fin (n + 1) →o Fin ((I 1).len + 1)}
  {x' : Fin (m' + 1) →o Fin ((I 0).len + 1)} {y' : Fin (n' + 1) →o Fin ((I 1).len + 1)}

/-- The edge of the nerve that a restriction of a pair of chains is. -/
abbrev pairEdge (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1))
    (h : x.comp f = x') (g : y.comp e = y') : Edge (pairVertex.{u} x y) (pairVertex x' y') :=
  nerve.edgeMk (pairMap f e h g)

/-- An edge between pairs of chains is the restriction along its monotone maps. -/
theorem pairEdge_gridMap (e : Edge (pairVertex.{u} x y) (pairVertex x' y')) :
    pairEdge (gridMap e 0) (gridMap e 1) (gridChain_comp e 0) (gridChain_comp e 1) = e := by
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have h (i : Fin 2) := congrArg (fun g : pairGrid x y ⟶ pairGrid x' y' => g.unop.left i)
    (nerve.homEquiv_edgeMk f)
  exact congrArg nerve.edgeMk (Quiver.Hom.unop_inj (Over.OverMorphism.ext
    (deltaHom_ext (h 0) (h 1))))

end

/-! ### Transformations that are given at pairs of chains -/

namespace PairTrans

variable {k : Type u} [Field k] {D : CatDiagram.{u + 2, u, u + 1} (NDelta.over.{u + 2} I)}
  {A : PlaneData k (I 0) (I 1)}
  (app : ∀ {m n : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)), D.obj (pairVertex x y) ⥤ PlanePoint (A.restrict x y))
  (naturality : ∀ {m n m' n' : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)),
    app x y ⋙ PlanePoint.restrictFunctor (A.restrict x y) f e ≅
      D.map (pairEdge (x := x) (y := y) f e rfl rfl) ⋙ app (x.comp f) (y.comp e))
  {x : Fin (m + 1) →o Fin ((I 0).len + 1)} {y : Fin (n + 1) →o Fin ((I 1).len + 1)}
  {x' : Fin (m' + 1) →o Fin ((I 0).len + 1)} {y' : Fin (n' + 1) →o Fin ((I 1).len + 1)}
  {x'' : Fin (m'' + 1) →o Fin ((I 0).len + 1)} {y'' : Fin (n'' + 1) →o Fin ((I 1).len + 1)}

/-- The isomorphism for a restriction to a given pair of chains. -/
def restrictIso (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1))
    (h : x.comp f = x') (g : y.comp e = y') (d : Edge (pairVertex.{u} x y) (pairVertex x' y'))
    (hd : pairEdge f e h g = d) :
    app x y ⋙ restrictGrid A f e h g ≅ D.map d ⋙ app x' y' := by
  subst h g hd
  exact naturality x y f e

variable (naturality_comp : ∀ {m n m' n' m'' n'' : ℕ} (x : Fin (m + 1) →o Fin ((I 0).len + 1))
    (y : Fin (n + 1) →o Fin ((I 1).len + 1)) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) (f' : Fin (m'' + 1) →o Fin (m' + 1))
    (e' : Fin (n'' + 1) →o Fin (n' + 1)) (V : D.obj (pairVertex x y)),
    (PlanePoint.restrictFunctor ((A.restrict x y).restrict f e) f' e').map
        ((naturality x y f e).hom.app V) ≫
      (naturality (x.comp f) (y.comp e) f' e').hom.app
          ((D.map (pairEdge (x := x) (y := y) f e rfl rfl)).obj V) ≫
        (app _ _).map ((D.arrowComp (pairMap_comp (x := x) (y := y) (f := f) (e := e) (f' := f')
          (e' := e') rfl rfl rfl rfl rfl rfl rfl rfl)).hom.app V) =
      (naturality x y (f.comp f') (e.comp e')).hom.app V)

include naturality_comp in
/-- The isomorphisms for restrictions to given pairs of chains are compatible with composition. -/
theorem restrictIso_comp {f : Fin (m' + 1) →o Fin (m + 1)} {e : Fin (n' + 1) →o Fin (n + 1)}
    (h : x.comp f = x') (g : y.comp e = y') {f' : Fin (m'' + 1) →o Fin (m' + 1)}
    {e' : Fin (n'' + 1) →o Fin (n' + 1)} (h' : x'.comp f' = x'') (g' : y'.comp e' = y'')
    {f'' : Fin (m'' + 1) →o Fin (m + 1)} {e'' : Fin (n'' + 1) →o Fin (n + 1)}
    (hf : f.comp f' = f'') (he : e.comp e' = e'') (h'' : x.comp f'' = x'') (g'' : y.comp e'' = y'')
    {a : Edge (pairVertex.{u} x y) (pairVertex x' y')} (ha : pairEdge f e h g = a)
    {b : Edge (pairVertex.{u} x' y') (pairVertex x'' y'')} (hb : pairEdge f' e' h' g' = b)
    {c : Edge (pairVertex.{u} x y) (pairVertex x'' y'')} (hc : pairEdge f'' e'' h'' g'' = c)
    (t : Edge.CompStruct a b c) (V : D.obj (pairVertex x y)) :
    (eqToIso (restrictGrid_comp A h g h' g' hf he h'' g'')).hom.app ((app x y).obj V) ≫
        (restrictIso app naturality f'' e'' h'' g'' c hc).hom.app V =
      (restrictGrid A f' e' h' g').map ((restrictIso app naturality f e h g a ha).hom.app V) ≫
        (restrictIso app naturality f' e' h' g' b hb).hom.app ((D.map a).obj V) ≫
          (app x'' y'').map ((D.comp t).hom.app V) := by
  subst hf he h g h' g'
  subst ha hb hc
  obtain rfl : t = ((nerve.nonempty_compStruct_iff _ _ _).2 (pairMap_comp rfl rfl rfl rfl rfl rfl
      rfl rfl)).some := Edge.CompStruct.ext (InfinityCat.nerve_ext_two
    (t.d₂.trans (Edge.CompStruct.d₂ _).symm) (t.d₀.trans (Edge.CompStruct.d₀ _).symm))
  exact (Category.id_comp _).trans (naturality_comp x y f e f' e' V).symm

/-- A transformation from a diagram of categories to the points of a plane that is given at the
pairs of chains. -/
def trans : CatTrans D (gridDiagram A) :=
  CatTrans.ofVertices (fun s => pairVertex (gridChain s 0) (gridChain s 1)) pairVertex_gridChain
    (fun s => app (gridChain s 0) (gridChain s 1))
    (fun e => restrictIso app naturality (gridMap e 0) (gridMap e 1) (gridChain_comp e 0)
      (gridChain_comp e 1) e (pairEdge_gridMap e))
    fun t V => restrictIso_comp app naturality naturality_comp _ _ _ _ (gridMap_comp t 0)
      (gridMap_comp t 1) _ _ _ _ _ t V

/-- What holds for the functors at the pairs of chains holds for the transformation. -/
theorem trans_app {p : ∀ s : (NDelta.over.{u + 2} I) _⦋0⦌,
      (D.obj s ⥤ (gridDiagram A).obj s) → Prop}
    (h : ∀ s : (NDelta.over.{u + 2} I) _⦋0⦌,
      p (pairVertex (gridChain s 0) (gridChain s 1)) (app (gridChain s 0) (gridChain s 1)))
    (s : (NDelta.over.{u + 2} I) _⦋0⦌) : p s ((trans app naturality naturality_comp).app s) :=
  CatTrans.ofVertices_app _ _ _ _
    (fun t V => restrictIso_comp app naturality naturality_comp _ _ _ _ (gridMap_comp t 0)
      (gridMap_comp t 1) _ _ _ _ _ t V) h s

end PairTrans

end PrTensor
