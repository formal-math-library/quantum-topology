/-
The nerve of a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.CobordismLurie.LabelledSimplex.Category
import Canon.Lemmas.StatementNotions.Tricategory.OfBicategory
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The nerve of a bicategory

A simplex of the nerve of a bicategory is a string of composable 1-morphisms together with all their
composites, which are given up to coherent isomorphisms.

* `StatementNotions.NerveSimplex v`: the simplices with the vertices `v 0`, …, `v n`.
* `StatementNotions.bicategoryNerve A`: the nerve of a bicategory `A`, on all labelled simplices.
* `StatementNotions.NerveSimplex.edge`: an edge of a simplex; the simplices with two vertices are the
  1-morphisms between them.
-/

universe w v u

open CategoryTheory Bicategory Opposite CobordismLurie

namespace StatementNotions

variable {A : Type u} [Bicategory.{w, v} A] {m n : ℕ}

/-- A simplex of the nerve of a bicategory: 1-morphisms between the objects `v 0`, …, `v n`, with
coherent isomorphisms that make them composites of each other. -/
structure NerveSimplex (v : Fin (n + 1) → A) where
  /-- The edge from `v i` to `v j`. -/
  map {i j : Fin (n + 1)} (ij : i ≤ j) : v i ⟶ v j
  /-- The edge from `v i` to `v i` is the identity. -/
  mapId (i : Fin (n + 1)) : map (le_refl i) ≅ 𝟙 (v i)
  /-- The long edge of a triangle is the composite of the short ones. -/
  mapComp {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) : map ij ≫ map jk ≅ map (ij.trans jk)
  assoc {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    (α_ (map ij) (map jk) (map kl)).hom ≫ map ij ◁ (mapComp jk kl).hom ≫
        (mapComp ij (jk.trans kl)).hom =
      (mapComp ij jk).hom ▷ map kl ≫ (mapComp (ij.trans jk) kl).hom
  id_comp {i j : Fin (n + 1)} (ij : i ≤ j) :
    (mapComp (le_refl i) ij).hom = (mapId i).hom ▷ map ij ≫ (λ_ (map ij)).hom
  comp_id {i j : Fin (n + 1)} (ij : i ≤ j) :
    (mapComp ij (le_refl j)).hom = map ij ◁ (mapId j).hom ≫ (ρ_ (map ij)).hom

namespace NerveSimplex

/-- A morphism of simplices with the same vertices. -/
@[ext]
structure Hom {v : Fin (n + 1) → A} (x y : NerveSimplex v) where
  /-- The 2-morphism on the edge from `v i` to `v j`. -/
  app {i j : Fin (n + 1)} (ij : i ≤ j) : x.map ij ⟶ y.map ij
  mapId (i : Fin (n + 1)) : app (le_refl i) ≫ (y.mapId i).hom = (x.mapId i).hom
  mapComp {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (x.mapComp ij jk).hom ≫ app (ij.trans jk) =
      (app ij ▷ x.map jk ≫ y.map ij ◁ app jk) ≫ (y.mapComp ij jk).hom

instance (v : Fin (n + 1) → A) : Category (NerveSimplex v) where
  Hom := Hom
  id x := ⟨fun _ => 𝟙 _, by simp, by simp⟩
  comp f g := ⟨fun ij => f.app ij ≫ g.app ij, by simp [f.mapId, g.mapId], fun ij jk => by
    rw [← Category.assoc, f.mapComp, Category.assoc, g.mapComp]
    simp [whisker_exchange_assoc]⟩

section Restrict

variable {v : Fin (n + 1) → A} (θ : Fin (m + 1) →o Fin (n + 1))

/-- The face or degeneracy of a simplex with the vertices `v (θ 0)`, …, `v (θ m)`. -/
def face : NerveSimplex v ⥤ NerveSimplex (v ∘ θ) where
  obj x :=
    { map ij := x.map (θ.monotone ij)
      mapId i := x.mapId (θ i)
      mapComp ij jk := x.mapComp (θ.monotone ij) (θ.monotone jk)
      assoc ij jk kl := x.assoc (θ.monotone ij) (θ.monotone jk) (θ.monotone kl)
      id_comp ij := x.id_comp (θ.monotone ij)
      comp_id ij := x.comp_id (θ.monotone ij) }
  map f :=
    { app ij := f.app (θ.monotone ij)
      mapId i := f.mapId (θ i)
      mapComp ij jk := f.mapComp (θ.monotone ij) (θ.monotone jk) }

/-- The restriction of simplices along a map of vertices. -/
def restrict {v' : Fin (m + 1) → A} (h : v ∘ θ = v') : NerveSimplex v ⥤ NerveSimplex v' :=
  h ▸ face θ

theorem restrict_comp {k : ℕ} {v' : Fin (m + 1) → A} {v'' : Fin (k + 1) → A} (h : v ∘ θ = v')
    (θ' : Fin (k + 1) →o Fin (m + 1)) (h' : v' ∘ θ' = v'') (h'' : v ∘ θ.comp θ' = v'') :
    restrict (θ.comp θ') h'' = restrict θ h ⋙ restrict θ' h' := by
  subst h
  subst h'
  rfl

end Restrict

section Edge

variable (v : Fin (n + 1) → A) {i j : Fin (n + 1)} (ij : i ≤ j)

/-- The edge of simplices from `v i` to `v j`. -/
@[simps]
def edge : NerveSimplex v ⥤ (v i ⟶ v j) where
  obj x := x.map ij
  map f := f.app ij

variable {v} {x y : NerveSimplex v}

theorem app_self (f : x ⟶ y) (i : Fin (n + 1)) :
    f.app (le_refl i) = (x.mapId i).hom ≫ (y.mapId i).inv := by
  rw [Iso.eq_comp_inv, f.mapId]

theorem id_naturality (f : x.map ij ⟶ y.map ij) : (x.mapComp (le_refl i) ij).hom ≫ f =
    (((x.mapId i).hom ≫ (y.mapId i).inv) ▷ x.map ij ≫ y.map (le_refl i) ◁ f) ≫
      (y.mapComp (le_refl i) ij).hom := by
  rw [x.id_comp, y.id_comp]
  simp [whisker_exchange_assoc]

theorem naturality_id (f : x.map ij ⟶ y.map ij) : (x.mapComp ij (le_refl j)).hom ≫ f =
    (f ▷ x.map (le_refl j) ≫ y.map ij ◁ ((x.mapId j).hom ≫ (y.mapId j).inv)) ≫
      (y.mapComp ij (le_refl j)).hom := by
  rw [x.comp_id, y.comp_id]
  simp [← whisker_exchange_assoc]

end Edge

section Pair

variable {v : Fin 2 → A}

/-- The simplex of one 1-morphism. -/
def ofHom (f : v 0 ⟶ v 1) : NerveSimplex v where
  map {i j} ij := match i, j, ij with
    | 0, 0, _ => 𝟙 _
    | 0, 1, _ => f
    | 1, 1, _ => 𝟙 _
  mapId i := match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
  mapComp {i j k} ij jk := match i, j, k, ij, jk with
    | 0, 0, 0, _, _ => λ_ _
    | 0, 0, 1, _, _ => λ_ _
    | 0, 1, 1, _, _ => ρ_ _
    | 1, 1, 1, _, _ => λ_ _
  assoc {i j k l} ij jk kl := match i, j, k, l, ij, jk, kl with
    | 0, 0, 0, 0, _, _, _ => by simp
    | 0, 0, 0, 1, _, _, _ => by simp [-unitors_equal]
    | 0, 0, 1, 1, _, _, _ => by simp
    | 0, 1, 1, 1, _, _, _ => by simp
    | 1, 1, 1, 1, _, _, _ => by simp
  id_comp {i j} ij := match i, j, ij with
    | 0, 0, _ => by simp
    | 0, 1, _ => by simp
    | 1, 1, _ => by simp
  comp_id {i j} ij := match i, j, ij with
    | 0, 0, _ => by simp
    | 0, 1, _ => by simp
    | 1, 1, _ => by simp

/-- The simplices with two vertices are the 1-morphisms between these. -/
instance : (edge v (i := 0) (j := 1) (Fin.zero_le 1)).IsEquivalence where
  faithful := ⟨fun {x y} f g h => Hom.ext (by
    funext i j ij
    match i, j, ij with
    | 0, 0, _ => exact (app_self f 0).trans (app_self g 0).symm
    | 0, 1, _ => exact h
    | 1, 1, _ => exact (app_self f 1).trans (app_self g 1).symm)⟩
  full := ⟨fun {x y} f => ⟨
    { app {i j} ij := match i, j, ij with
        | 0, 0, _ => (x.mapId 0).hom ≫ (y.mapId 0).inv
        | 0, 1, _ => f
        | 1, 1, _ => (x.mapId 1).hom ≫ (y.mapId 1).inv
      mapId i := match i with
        | 0 => by simp
        | 1 => by simp
      mapComp {i j k} ij jk := match i, j, k, ij, jk with
        | 0, 0, 0, ij, _ => id_naturality ij _
        | 0, 0, 1, _, jk => id_naturality jk _
        | 0, 1, 1, ij, _ => naturality_id ij _
        | 1, 1, 1, ij, _ => id_naturality ij _ }, rfl⟩⟩
  essSurj := ⟨fun f => ⟨ofHom f, ⟨Iso.refl _⟩⟩⟩

end Pair

end NerveSimplex

/-- Categories as locally discrete bicategories. -/
def locallyDiscrete : Cat.{v, u} ⥤ Bicat.{v, v, u} where
  obj C := Bicat.of (LocallyDiscrete C)
  map F := F.toFunctor.toPseudofunctor
  map_id _ := ext_of_locallyDiscrete rfl HEq.rfl
  map_comp _ _ := ext_of_locallyDiscrete rfl HEq.rfl

/-- The nerve of a bicategory, on labelled simplices. -/
def bicategoryNerve (A : Type u) [Bicategory.{w, v} A] :
    (LabelledSimplex A)ᵒᵖ ⥤ Cat.{w, max v w} where
  obj s := Cat.of (NerveSimplex s.unop.vert)
  map f := (NerveSimplex.restrict f.unop.1.toOrderHom (funext f.unop.2)).toCatHom
  map_id _ := rfl
  map_comp _ _ := congrArg Functor.toCatHom (NerveSimplex.restrict_comp _ _ _ _ _)

end StatementNotions
