import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperObject
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedCats

/-!
# Functors to the linear 3-categories of the Witt space

A functor to linear Gray categories with a central functor, on any sets of objects, lifts to the
linear 3-categories of the Witt space if its values satisfy their conditions and are carried to each
other by weak equivalences.

## Main definitions

* `HigherFusion.WittObject.toIndexed`: the inclusion of the linear 3-categories of the Witt space.
* `HigherFusion.WittObject.lift`: the lift of a functor.
* `HigherFusion.WittObject.toLift`, `HigherFusion.WittObject.liftTrans`: lifts of natural
  transformations.

## Main results

* `HigherFusion.WittObject.zigzag_of_span`: two functors are joined by a zigzag if a functor to
  linear Gray categories is weakly equivalent to both.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory TensorCat FurtherNotions.MugerFibre
open FurtherProofs.MultifusionClassification (IndexedCat)

noncomputable section

namespace HigherFusion.WittObject

variable {k : Type w} [Field k]

/-- The underlying linear Gray category and its central functor. -/
def toIndexed : WittObject.{w, u} k ⥤ IndexedCat.{w, u} k (SuperVec k).1 where
  obj X := ⟨X.index, X.toCentralCat⟩
  map f := ⟨f.onIndex, f.toHom⟩

instance : (toIndexed.{w, u} (k := k)).Faithful where
  map_injective h := Hom.ext (congrArg IndexedCat.Hom.onIndex h)
    (congr_arg_heq IndexedCat.Hom.toHom h)

/-- A linear Gray category with a central functor belongs to the Witt space: each of its objects
generates it, and the central functor identifies `sVect` with the Müger centres. -/
structure IsWitt (X : IndexedCat.{w, u} k (SuperVec k).1) : Prop where
  nonempty : Nonempty X.index
  isMoritaSimplex : IsMoritaSimplex X.toCentralCat.toGrayCat
  isNondegenerateOver (i : X.index) : IsNondegenerateOver k (X.toCentralCat.central.fn i)

variable {A : Type u₁} [Category.{v₁} A]

section

variable {C : A ⥤ IndexedCat.{w, u} k (SuperVec k).1} (hC : ∀ a, IsWitt (C.obj a))
  (hC' : ∀ {a b} (f : a ⟶ b), CentralCat.weakEquivalences (C.map f).toHom)

/-- A functor whose values belong to the Witt space. -/
def lift : A ⥤ WittObject.{w, u} k where
  obj a := ⟨(C.obj a).index, (hC a).nonempty, (C.obj a).toCentralCat, (hC a).isMoritaSimplex,
    (hC a).isNondegenerateOver⟩
  map f := ⟨(C.map f).onIndex, (C.map f).toHom, hC' f⟩
  map_id a := toIndexed.map_injective (C.map_id a)
  map_comp f g := toIndexed.map_injective (C.map_comp f g)

/-- A natural transformation to a lift. -/
def toLift {B : Type u₂} [Category.{v₂} B] {F : B ⥤ WittObject.{w, u} k} {G : B ⥤ A}
    (t : F ⋙ toIndexed ⟶ G ⋙ C) (ht : ∀ b, CentralCat.weakEquivalences (t.app b).toHom) :
    F ⟶ G ⋙ lift hC hC' where
  app b := ⟨(t.app b).onIndex, (t.app b).toHom, ht b⟩
  naturality _ _ f := toIndexed.map_injective (t.naturality f)

end

/-- A natural transformation by weak equivalences. -/
def liftTrans {F G : A ⥤ WittObject.{w, u} k} (t : F ⋙ toIndexed ⟶ G ⋙ toIndexed)
    (ht : ∀ a, CentralCat.weakEquivalences (t.app a).toHom) : F ⟶ G where
  app a := ⟨(t.app a).onIndex, (t.app a).toHom, ht a⟩
  naturality _ _ f := toIndexed.map_injective (t.naturality f)

theorem weakEquivalences_of_comp {ι : Type} {X Y Z : CentralCat.{w, u} k ι (SuperVec k).1}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hg : CentralCat.weakEquivalences g)
    (h : CentralCat.weakEquivalences (f ≫ g)) : CentralCat.weakEquivalences f := fun i => by
  have := hg i
  have := h i
  have := Functor.isEquivalence_of_iso (CentralCat.endMapCompIso f g i)
  exact Functor.isEquivalence_of_comp_right _ (g.functor.endMap i)

/-- Two functors are joined by a zigzag if a functor to linear Gray categories is weakly equivalent
to both. -/
theorem zigzag_of_span {F G : A ⥤ WittObject.{w, u} k} {C : A ⥤ IndexedCat.{w, u} k (SuperVec k).1}
    (hC : ∀ a, IsWitt (C.obj a)) (s : C ⟶ F ⋙ toIndexed) (t : C ⟶ G ⋙ toIndexed)
    (hs : ∀ a, CentralCat.weakEquivalences (s.app a).toHom)
    (ht : ∀ a, CentralCat.weakEquivalences (t.app a).toHom) : Zigzag F G := by
  have h {a b} (f : a ⟶ b) : CentralCat.weakEquivalences (C.map f).toHom := by
    refine weakEquivalences_of_comp
      (g := CentralCat.reindexHom (C.map f).onIndex (s.app b).toHom) (fun i => hs b _) ?_
    change CentralCat.weakEquivalences (C.map f ≫ s.app b).toHom
    rw [s.naturality f]
    exact CentralCat.weakEquivalences.comp_mem _ _ (hs a) fun i => (F.map f).isWeakEquivalence _
  exact (Zigzag.of_inv (liftTrans (F := lift hC h) s hs)).trans
    (.of_hom (liftTrans (F := lift hC h) t ht))

end HigherFusion.WittObject
