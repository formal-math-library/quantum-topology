import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Morphism spaces of multi-simplicial spaces

An `(n + 1)`-uple simplicial space is sliced along its first simplicial direction, which gives a
simplicial object in `n`-uple simplicial spaces. The strict fibres of *source and target* over a
pair of objects are the morphism spaces of an injectively fibrant such space.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

/-- The multi-simplex `([0], …, [0])`. -/
abbrev zero (n : ℕ) : MultiSimplex n := fun _ ↦ ⦋0⦌

/-- The unique map to the multi-simplex `([0], …, [0])`. -/
def toZero {n : ℕ} (k : MultiSimplex n) : k ⟶ zero n :=
  fun i ↦ SimplexCategory.const (k i) ⦋0⦌ 0

/-- Put a simplex in front of a multi-simplex. -/
def cons (n : ℕ) : SimplexCategory × MultiSimplex n ⥤ MultiSimplex (n + 1) where
  obj p := Fin.cons p.1 p.2
  map f := Fin.cases f.1 f.2
  map_id p := by funext i; cases i using Fin.cases <;> rfl
  map_comp f g := by funext i; cases i using Fin.cases <;> rfl

end MultiSimplex

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- An `(n + 1)`-uple simplicial space as a simplicial object in `n`-uple simplicial spaces,
along its first index: `[a] ↦ X_{a, •, …, •}`. -/
def slice (X : MultiSimplicialSpace (n + 1)) : SimplexCategoryᵒᵖ ⥤ MultiSimplicialSpace n :=
  Functor.curry.obj
    ((prodOpEquiv SimplexCategory (D := MultiSimplex n)).inverse ⋙ (MultiSimplex.cons n).op ⋙ X)

/-- The objects of a multi-simplicial space: the vertices of the space `X_{0, …, 0}`.

-/
def Object (X : MultiSimplicialSpace.{u} n) : Type u :=
  (X.obj (op (MultiSimplex.zero n))) _⦋0⦌

/-- The image of an object under the degeneracies, a vertex of `X_k`. -/
def degenerate {X : MultiSimplicialSpace n} (x : X.Object) (k : MultiSimplex n) :
    (X.obj (op k)) _⦋0⦌ :=
  (X.map (MultiSimplex.toZero k).op).app _ x

/-- The source map `X_{1, •, …, •} ⟶ X_{0, •, …, •}`. -/
def sourceMap (X : MultiSimplicialSpace (n + 1)) :
    X.slice.obj (op ⦋1⦌) ⟶ X.slice.obj (op ⦋0⦌) :=
  X.slice.map (SimplexCategory.δ 1).op

/-- The target map `X_{1, •, …, •} ⟶ X_{0, •, …, •}`. -/
def targetMap (X : MultiSimplicialSpace (n + 1)) :
    X.slice.obj (op ⦋1⦌) ⟶ X.slice.obj (op ⦋0⦌) :=
  X.slice.map (SimplexCategory.δ 0).op

/-- An object of an `(n + 1)`-uple simplicial space as an object of `X_{0, •, …, •}`, pushed
up to `X_{0, k}` by degeneracies. -/
def objectSimplex {X : MultiSimplicialSpace (n + 1)} (x : X.Object) (k : MultiSimplex n) :
    ((X.slice.obj (op ⦋0⦌)).obj (op k)) _⦋0⦌ :=
  degenerate x ((MultiSimplex.cons n).obj (⦋0⦌, k))

lemma objectSimplex_map {X : MultiSimplicialSpace (n + 1)} (x : X.Object) {k k' : MultiSimplex n}
    (g : k' ⟶ k) :
    ((X.slice.obj (op ⦋0⦌)).map g.op).app _ (objectSimplex x k) = objectSimplex x k' := by
  change (X.map _ ≫ X.map _).app _ x = (X.map _).app _ x
  rw [← Functor.map_comp]
  rfl

/-- The simplices of `X_{1, k}` with source `x` and target `y`, both pushed up by degeneracies. -/
def homSubcomplex {X : MultiSimplicialSpace (n + 1)} (x y : X.Object) (k : MultiSimplex n) :
    ((X.slice.obj (op ⦋1⦌)).obj (op k)).Subcomplex :=
  (SSet.Subcomplex.ofSimplex (objectSimplex x k)).preimage (X.sourceMap.app (op k)) ⊓
    (SSet.Subcomplex.ofSimplex (objectSimplex y k)).preimage (X.targetMap.app (op k))

lemma homSubcomplex_le_preimage {X : MultiSimplicialSpace (n + 1)} (x y : X.Object)
    {k k' : MultiSimplex n} (g : k' ⟶ k) :
    homSubcomplex x y k ≤
      (homSubcomplex x y k').preimage ((X.slice.obj (op ⦋1⦌)).map g.op) := by
  have key : ∀ (z : X.Object) (F : X.slice.obj (op ⦋1⦌) ⟶ X.slice.obj (op ⦋0⦌))
      (m : SimplexCategoryᵒᵖ) (σ : ((X.slice.obj (op ⦋1⦌)).obj (op k)).obj m),
      (F.app (op k)).app m σ ∈ (SSet.Subcomplex.ofSimplex (objectSimplex z k)).obj m →
      (F.app (op k')).app m (((X.slice.obj (op ⦋1⦌)).map g.op).app m σ) ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex z k')).obj m := by
    intro z F m σ hσ
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hσ
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, ?_⟩
    rw [← objectSimplex_map z g, ← NatTrans.naturality_apply, hf]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality g.op) m) σ).symm
  exact fun m σ hσ ↦ ⟨key x _ m σ hσ.1, key y _ m σ hσ.2⟩

/-- The mapping space of two objects: the fibre of `(source, target)` on `X_{1, •, …, •}` over
their degeneracies, as an `n`-uple simplicial space. For injectively fibrant `X` source and target
form a Kan fibration at every multi-index, so it is then a homotopy fibre as well.


-/
def Hom {X : MultiSimplicialSpace (n + 1)} (x y : X.Object) : MultiSimplicialSpace n where
  obj k := homSubcomplex x y k.unop
  map {k k'} g := SSet.Subcomplex.lift
    ((homSubcomplex x y k.unop).ι ≫ (X.slice.obj (op ⦋1⦌)).map g)
    (fun _ ↦ by rintro _ ⟨⟨σ, hσ⟩, rfl⟩; exact homSubcomplex_le_preimage x y g.unop _ hσ)
  map_id k := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((X.slice.obj (op ⦋1⦌)).map_id k) m) σ.1
  map_comp f g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((X.slice.obj (op ⦋1⦌)).map_comp f g) m) σ.1

/-- The inclusion of the morphisms from `x` to `y` into `X_{1, •, …, •}`. -/
def homι {X : MultiSimplicialSpace (n + 1)} (x y : X.Object) :
    Hom x y ⟶ X.slice.obj (op ⦋1⦌) where
  app k := (homSubcomplex x y k.unop).ι

/-- The image of an object under a map of multi-simplicial spaces. -/
def Object.map {X Y : MultiSimplicialSpace n} (F : X ⟶ Y) (x : X.Object) : Y.Object :=
  (F.app _).app _ x

lemma map_degenerate {X Y : MultiSimplicialSpace n} (F : X ⟶ Y) (x : X.Object)
    (k : MultiSimplex n) : (F.app _).app _ (degenerate x k) = degenerate (x.map F) k :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality (MultiSimplex.toZero k).op) _) x

/-- A map of `(n + 1)`-uple simplicial spaces, sliced at `[a]`. -/
def sliceMap {X Y : MultiSimplicialSpace (n + 1)} (F : X ⟶ Y) (a : SimplexCategoryᵒᵖ) :
    X.slice.obj a ⟶ Y.slice.obj a where
  app k := F.app (op ((MultiSimplex.cons n).obj (a.unop, k.unop)))
  naturality _ _ _ := F.naturality _

/-- The map on morphism spaces induced by a map of multi-simplicial spaces. -/
def mapHom {X Y : MultiSimplicialSpace (n + 1)} (F : X ⟶ Y) (x y : X.Object) :
    Hom x y ⟶ Hom (x.map F) (y.map F) where
  app k := SSet.Subcomplex.lift ((homι x y).app k ≫ (sliceMap F _).app k) (fun m ↦ by
    rintro _ ⟨⟨σ, hσ⟩, rfl⟩
    have key : ∀ (z : X.Object) (θ : ⦋0⦌ ⟶ ⦋1⦌),
        ((X.slice.map θ.op).app k).app m σ ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex z k.unop)).obj m →
        ((Y.slice.map θ.op).app k).app m (((sliceMap F (op ⦋1⦌)).app k).app m σ) ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex (z.map F) k.unop)).obj m := by
      intro z θ hz
      obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
      refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f, ?_⟩
      have e : ((sliceMap F (op ⦋0⦌)).app k).app _ (objectSimplex z k.unop) =
          objectSimplex (z.map F) k.unop := map_degenerate F z _
      rw [← e, ← NatTrans.naturality_apply]
      refine (congrArg _ hf).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality _) m) σ
    exact ⟨key x _ hσ.1, key y _ hσ.2⟩)
  naturality k k' g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((sliceMap F _).naturality g) m) σ.1

/-- The identity morphism of an object: its degeneracy, as an object of the space of morphisms
from it to itself. -/
def identity {X : MultiSimplicialSpace (n + 1)} (x : X.Object) : (Hom x x).Object :=
  ⟨degenerate x ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n)), by
    have key : ∀ θ : ⦋0⦌ ⟶ ⦋1⦌,
        ((X.slice.map θ.op).app (op (MultiSimplex.zero n))).app _
          (degenerate x ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n))) =
            objectSimplex x (MultiSimplex.zero n) := by
      intro θ
      change (X.map _ ≫ X.map _).app _ x = (X.map _).app _ x
      rw [← Functor.map_comp]
      congr 4
    exact ⟨(SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans (key _).symm⟩,
      (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans (key _).symm⟩⟩⟩

/-- The `a`-simplices of the simplicial space `X_{•, 0, …, 0}`: vertices of `X_{a, 0, …, 0}`. -/
abbrev Simplices (X : MultiSimplicialSpace.{u} (n + 1)) (a : ℕ) : Type u :=
  (X.slice.obj (op ⦋a⦌)).Object

/-- The `i`-th face of a simplex in the first direction. -/
def face {X : MultiSimplicialSpace (n + 1)} {a : ℕ} (i : Fin (a + 2))
    (σ : X.Simplices (a + 1)) : X.Simplices a :=
  Object.map (X.slice.map (SimplexCategory.δ i).op) σ

/-- The `i`-th degeneracy of a simplex in the first direction. -/
def degeneracy {X : MultiSimplicialSpace (n + 1)} {a : ℕ} (i : Fin (a + 1))
    (σ : X.Simplices a) : X.Simplices (a + 1) :=
  Object.map (X.slice.map (SimplexCategory.σ i).op) σ

end MultiSimplicialSpace

end Canon
