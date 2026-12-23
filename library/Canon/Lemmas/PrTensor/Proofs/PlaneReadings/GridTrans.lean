/-
Maps of points of planes as transformations between diagrams over the grids.
-/
import Canon.Lemmas.PrTensor.Proofs.GridAlgebras.Transformation
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.PlaneTrans

/-!
# Maps of points of planes as transformations of diagrams

The maps of points between two planes on `[a]` and `[b]` are the transformations between the
diagrams of the categories of points over the grids in `[a] × [b]`: the functor from the former to
the latter is an equivalence of categories.

## Main definitions

* `PrTensor.gridTransFunctor`: the functor; it is fully faithful.
* `PrTensor.ofGridTrans`, `PrTensor.ofGridTransIso`: the map of points that a transformation is.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat
open BraidedDualizability.BrTensModel
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans)

namespace PrTensor

variable {k : Type u} [Field k]

/-! ### Restriction to equal pairs of chains -/

section

variable {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q} {r s r' s' r'' s'' : ℕ}
  {x : Fin (r + 1) →o P} {y : Fin (s + 1) →o Q} {x' : Fin (r' + 1) →o P} {y' : Fin (s' + 1) →o Q}
  {x'' : Fin (r'' + 1) →o P} {y'' : Fin (s'' + 1) →o Q}

/-- A map of points commutes with the restriction to any equal pair of chains. -/
def restrictGridIso (Φ : PlaneTrans A B) (t : Fin (r' + 1) →o Fin (r + 1))
    (v : Fin (s' + 1) →o Fin (s + 1)) (h : x.comp t = x') (g : y.comp v = y') :
    Φ.functor x y ⋙ restrictGrid B t v h g ≅ restrictGrid A t v h g ⋙ Φ.functor x' y' := by
  subst h g
  exact Φ.restrictIso x y t v

/-- The comparisons with restrictions are compatible with composition. -/
theorem restrictGridIso_comp (Φ : PlaneTrans A B) {t : Fin (r' + 1) →o Fin (r + 1)}
    {v : Fin (s' + 1) →o Fin (s + 1)} (h : x.comp t = x') (g : y.comp v = y')
    {t' : Fin (r'' + 1) →o Fin (r' + 1)} {v' : Fin (s'' + 1) →o Fin (s' + 1)}
    (h' : x'.comp t' = x'') (g' : y'.comp v' = y'') {t'' : Fin (r'' + 1) →o Fin (r + 1)}
    {v'' : Fin (s'' + 1) →o Fin (s + 1)} (e : t.comp t' = t'') (e' : v.comp v' = v'')
    (h'' : x.comp t'' = x'') (g'' : y.comp v'' = y'') (p : PlanePoint (A.restrict x y)) :
    (eqToIso (restrictGrid_comp B h g h' g' e e' h'' g'')).hom.app ((Φ.functor x y).obj p) ≫
        (restrictGridIso Φ t'' v'' h'' g'').hom.app p =
      (restrictGrid B t' v' h' g').map ((restrictGridIso Φ t v h g).hom.app p) ≫
        (restrictGridIso Φ t' v' h' g').hom.app ((restrictGrid A t v h g).obj p) ≫
          (Φ.functor x'' y'').map
            ((eqToIso (restrictGrid_comp A h g h' g' e e' h'' g'')).hom.app p) := by
  subst h g h' g' e e'
  exact (Category.id_comp _).trans ((Φ.restrictIso_comp x y t v t' v' p).trans
    (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))

/-- A morphism of maps of points is compatible with the restriction to any equal pair of chains. -/
theorem restrictGrid_comm {Φ Ψ : PlaneTrans A B} (m : Φ ⟶ Ψ) {t : Fin (r' + 1) →o Fin (r + 1)}
    {v : Fin (s' + 1) →o Fin (s + 1)} (h : x.comp t = x') (g : y.comp v = y')
    (p : PlanePoint (A.restrict x y)) :
    (restrictGrid B t v h g).map ((m.app x y).app p) ≫ (restrictGridIso Ψ t v h g).hom.app p =
      (restrictGridIso Φ t v h g).hom.app p ≫
        (m.app x' y').app ((restrictGrid A t v h g).obj p) := by
  subst h g
  exact m.restrict_comm x y t v p

end

/-! ### Maps of points and transformations -/

variable {I : Fin 2 → SimplexCategory}

/-- Every vertex of the nerve of grids is a pair of chains. -/
theorem exists_pairVertex_eq (s : (NDelta.over.{u + 2} I) _⦋0⦌) :
    ∃ (m n : ℕ) (x : Fin (m + 1) →o Fin ((I 0).len + 1)) (y : Fin (n + 1) →o Fin ((I 1).len + 1)),
      pairVertex x y = s :=
  ⟨_, _, _, _, pairVertex_gridChain s⟩

variable {A B : PlaneData k (I 0) (I 1)}

/-- The transformation between the diagrams of points that a map of points is. -/
def gridTransFunctor : PlaneTrans A B ⥤ CatTrans (gridDiagram A) (gridDiagram B) where
  obj Φ :=
    { app := fun s => Φ.functor (gridChain s 0) (gridChain s 1)
      naturality := fun e => restrictGridIso Φ (gridMap e 0) (gridMap e 1) (gridChain_comp e 0)
        (gridChain_comp e 1)
      naturality_comp := fun {_ _ _ e f g} t p => restrictGridIso_comp Φ (gridChain_comp e 0)
        (gridChain_comp e 1) (gridChain_comp f 0) (gridChain_comp f 1) (gridMap_comp t 0)
          (gridMap_comp t 1) (gridChain_comp g 0) (gridChain_comp g 1) p }
  map m :=
    { app := fun s => m.app (gridChain s 0) (gridChain s 1)
      naturality := fun e p => restrictGrid_comm m (gridChain_comp e 0) (gridChain_comp e 1) p }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The law of composition of a transformation at a triangle that both diagrams carry to
equalities. -/
theorem naturality_comp_eqToHom {K : SSet.{u}} {P Q : CatDiagram K} (Ψ : CatTrans P Q)
    {s s' s'' : K _⦋0⦌} {e : Edge s s'} {f : Edge s' s''} {g : Edge s s''}
    (T : Edge.CompStruct e f g) {hP : P.map e ⋙ P.map f = P.map g}
    {hQ : Q.map e ⋙ Q.map f = Q.map g} (eP : P.comp T = eqToIso hP) (eQ : Q.comp T = eqToIso hQ)
    (p : P.obj s) :
    eqToHom (Functor.congr_obj hQ ((Ψ.app s).obj p)) ≫ (Ψ.naturality g).hom.app p =
      (Q.map f).map ((Ψ.naturality e).hom.app p) ≫ (Ψ.naturality f).hom.app ((P.map e).obj p) ≫
        (Ψ.app s'').map (eqToHom (Functor.congr_obj hP p)) := by
  have h := Ψ.naturality_comp T p
  rwa [eP, eQ, eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app] at h

/-- An equation without its identities. -/
theorem eq_comp_of_eqToHom_comp_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x y : D}
    {z : C} {hx : x = x} {hz : z = z} {a : x ⟶ F.obj z} {b : x ⟶ y} {c : y ⟶ F.obj z}
    (h : eqToHom hx ≫ a = b ≫ c ≫ F.map (eqToHom hz)) : a = b ≫ c := by
  simpa using h

section

variable (Ψ : CatTrans (gridDiagram A) (gridDiagram B)) {r s r' s' r'' s'' : ℕ}
  {x : Fin (r + 1) →o Fin ((I 0).len + 1)} {y : Fin (s + 1) →o Fin ((I 1).len + 1)}
  {x' : Fin (r' + 1) →o Fin ((I 0).len + 1)} {y' : Fin (s' + 1) →o Fin ((I 1).len + 1)}
  {x'' : Fin (r'' + 1) →o Fin ((I 0).len + 1)} {y'' : Fin (s'' + 1) →o Fin ((I 1).len + 1)}

variable (x y) in
/-- The functor of a transformation at a pair of chains. -/
def pairApp : PlanePoint (A.restrict x y) ⥤ PlanePoint (B.restrict x y) :=
  Ψ.app (pairVertex x y)

/-- The functors of a transformation at pairs of chains commute with restriction. -/
def pairNaturality (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1))
    (h : x.comp t = x') (g : y.comp v = y') :
    pairApp Ψ x y ⋙ restrictGrid B t v h g ≅ restrictGrid A t v h g ⋙ pairApp Ψ x' y' :=
  Ψ.naturality (pairEdge t v h g)

/-- The comparisons with restrictions are compatible with composition. -/
theorem pairNaturality_comp {t : Fin (r' + 1) →o Fin (r + 1)} {v : Fin (s' + 1) →o Fin (s + 1)}
    (h : x.comp t = x') (g : y.comp v = y') {t' : Fin (r'' + 1) →o Fin (r' + 1)}
    {v' : Fin (s'' + 1) →o Fin (s' + 1)} (h' : x'.comp t' = x'') (g' : y'.comp v' = y'')
    {t'' : Fin (r'' + 1) →o Fin (r + 1)} {v'' : Fin (s'' + 1) →o Fin (s + 1)}
    (e : t.comp t' = t'') (e' : v.comp v' = v'') (h'' : x.comp t'' = x'') (g'' : y.comp v'' = y'')
    (p : PlanePoint (A.restrict x y)) :
    eqToHom (Functor.congr_obj (restrictGrid_comp B h g h' g' e e' h'' g'')
          ((pairApp Ψ x y).obj p)) ≫ (pairNaturality Ψ t'' v'' h'' g'').hom.app p =
      (restrictGrid B t' v' h' g').map ((pairNaturality Ψ t v h g).hom.app p) ≫
        (pairNaturality Ψ t' v' h' g').hom.app ((restrictGrid A t v h g).obj p) ≫
          (pairApp Ψ x'' y'').map
            (eqToHom (Functor.congr_obj (restrictGrid_comp A h g h' g' e e' h'' g'') p)) :=
  naturality_comp_eqToHom Ψ ((nerve.nonempty_compStruct_iff _ _ _).2
    (pairMap_comp h g h' g' e e' h'' g'')).some rfl rfl p

/-- The components of a modification at pairs of chains are compatible with restriction. -/
theorem pairNaturality_comm {Φ Ψ : CatTrans (gridDiagram A) (gridDiagram B)} (m : Φ ⟶ Ψ)
    (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1)) (h : x.comp t = x')
    (g : y.comp v = y') (p : PlanePoint (A.restrict x y)) :
    (restrictGrid B t v h g).map ((m.app (pairVertex x y)).app p) ≫
        (pairNaturality Ψ t v h g).hom.app p =
      (pairNaturality Φ t v h g).hom.app p ≫
        (m.app (pairVertex x' y')).app ((restrictGrid A t v h g).obj p) :=
  m.naturality (pairEdge t v h g) p

/-- The map of points of a transformation between the diagrams of points: its values at the pairs
of chains. -/
def ofGridTrans : PlaneTrans A B where
  functor x y := pairApp Ψ x y
  restrictIso _ _ t v := pairNaturality Ψ t v rfl rfl
  restrictIso_comp _ _ _ _ _ _ p := eq_comp_of_eqToHom_comp_eq (pairApp Ψ _ _)
    (pairNaturality_comp Ψ rfl rfl rfl rfl rfl rfl rfl rfl p)

/-- The comparisons with restrictions of the map of points of a transformation. -/
theorem restrictGridIso_ofGridTrans (t : Fin (r' + 1) →o Fin (r + 1))
    (v : Fin (s' + 1) →o Fin (s + 1)) (h : x.comp t = x') (g : y.comp v = y')
    (p : PlanePoint (A.restrict x y)) :
    (restrictGridIso (ofGridTrans Ψ) t v h g).hom.app p = (pairNaturality Ψ t v h g).hom.app p := by
  subst h g
  rfl

end

instance : (gridTransFunctor (A := A) (B := B)).Faithful where
  map_injective {_ _} _ _ h := PlaneTrans.Hom.ext (by
    funext r s x y
    exact congrArg (fun f => CatTrans.Hom.app f (pairVertex x y)) h)

instance : (gridTransFunctor (A := A) (B := B)).Full where
  map_surjective {Φ Ψ} m := by
    refine ⟨⟨fun x y => m.app (pairVertex x y),
      fun x y t v p => pairNaturality_comm m t v rfl rfl p⟩, CatTrans.Hom.ext (funext fun s => ?_)⟩
    obtain ⟨m, n, x, y, rfl⟩ := exists_pairVertex_eq s
    rfl

/-- The functor of a transformation at a vertex is that at its pair of chains. -/
theorem gridTransFunctor_obj_ofGridTrans_app (Ψ : CatTrans (gridDiagram A) (gridDiagram B))
    (s : (NDelta.over.{u + 2} I) _⦋0⦌) :
    (gridTransFunctor.obj (ofGridTrans Ψ)).app s = Ψ.app s := by
  obtain ⟨m, n, x, y, rfl⟩ := exists_pairVertex_eq s
  rfl

/-- A transformation between the diagrams of points is given by its values at the pairs of
chains. -/
def ofGridTransIso (Ψ : CatTrans (gridDiagram A) (gridDiagram B)) :
    gridTransFunctor.obj (ofGridTrans Ψ) ≅ Ψ :=
  CatTrans.isoMk (fun s => eqToIso (gridTransFunctor_obj_ofGridTrans_app Ψ s)) fun {s s'} e p => by
    obtain ⟨_, _, x, y, rfl⟩ := exists_pairVertex_eq s
    obtain ⟨_, _, x', y', rfl⟩ := exists_pairVertex_eq s'
    obtain ⟨t, v, h, g, rfl⟩ : ∃ t v h g, pairEdge t v h g = e := ⟨_, _, _, _, pairEdge_gridMap e⟩
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.id_comp _).trans ((restrictGridIso_ofGridTrans Ψ t v h g p).symm.trans
        (Category.comp_id _).symm))

end PrTensor
