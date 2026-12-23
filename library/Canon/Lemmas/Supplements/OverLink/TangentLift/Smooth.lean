/-
Smooth manifolds with all smooth open embeddings, and their tangent bundles.
-/
import Canon.Lemmas.InfinityCat.CoherentNervePullback
import Canon.Lemmas.Supplements.OverLink.TangentLift.Fibration
import Canon.Lemmas.Supplements.OverLink.TangentLift.ReframePiece

/-!
# Smooth manifolds and their tangent bundles

The manifolds of the operad of framed manifolds, with all smooth open embeddings: an embedding need
not respect the framings, which only give coordinates of tangent vectors.  The tangent classifier
sends a manifold to its space of points with the tangent bundle.

## Main definitions and results

* `Supplements.TangentLift.Man n`: smooth manifolds and smooth open embeddings.
* `Supplements.TangentLift.tangent n`: the tangent classifier.
* `Supplements.TangentLift.isPullback_lift`: smooth manifolds with a framing and a map to `L` as a
  fibre product.
-/

open CategoryTheory Topology Simplicial SimplicialCategory Opposite InfinityCat
open InfinityCat.OperadicNerve CoherentNerve FactorizationHomology FurtherTheory.OverLink
open scoped ContDiff unitInterval

noncomputable section

namespace Supplements.TangentLift

variable {n : ℕ}

/-- The points of a manifold with the tangent bundle, which the framing trivialises. -/
def tangentBundle (P : Piece n) : Bun n := ⟨⟨P.pts⟩⟩

/-- A map of tangent bundles is *the tangent map of an embedding* if the map of points is a smooth
open embedding with these matrices as its derivative, in the coordinates of the framings. -/
def IsTangentMap (P Q : Piece n) (t : tangentBundle P ⟶ tangentBundle Q) : Prop :=
  IsOpenEmbedding (Bun.Hom.map t) ∧ HasDerivative P Q (Bun.Hom.map t) (Bun.Hom.matrix t)

/-- The identity is a tangent map. -/
theorem isTangentMap_id (P : Piece n) : IsTangentMap P P (𝟙 (tangentBundle P)) :=
  ⟨IsOpenEmbedding.id, fun r _ f _ _ hf hg => ⟨r, f, hf, fun y => ⟨hg y, fun _ _ h => h⟩⟩⟩

/-- The composite of tangent maps is a tangent map. -/
theorem IsTangentMap.comp {P Q R : Piece n} {t : tangentBundle P ⟶ tangentBundle Q}
    {t' : tangentBundle Q ⟶ tangentBundle R} (h : IsTangentMap P Q t) (h' : IsTangentMap Q R t') :
    IsTangentMap P R (t ≫ t') := by
  refine ⟨h'.1.comp h.1, fun r U f g hU hf hg => ?_⟩
  obtain ⟨s, f', hf', hg'⟩ := h.2 r U f g hU hf hg
  obtain ⟨k, f'', hf'', hg''⟩ :=
    h'.2 s U f' (fun y => Bun.Hom.map t (g y)) hU hf' fun y => (hg' y).1
  exact ⟨k, f'', hf'', fun y => ⟨(hg'' y).1, fun v w hw => (hg'' y).2 v _ ((hg' y).2 v w hw)⟩⟩

variable (n) in
/-- A smooth manifold with trivial tangent bundle.  Its framing only serves as coordinates. -/
structure Man : Type 1 where
  /-- The manifold with a framing. -/
  piece : Piece n

namespace Man

/-- Smooth open embeddings, with their differentials. -/
instance instCategory : Category.{0} (Man n) where
  Hom P Q := {t : tangentBundle P.piece ⟶ tangentBundle Q.piece // IsTangentMap P.piece Q.piece t}
  id P := ⟨𝟙 _, isTangentMap_id P.piece⟩
  comp t t' := ⟨t.1 ≫ t'.1, t.2.comp t'.2⟩

instance instTopologicalSpaceHom (P Q : Man n) : TopologicalSpace (P ⟶ Q) :=
  instTopologicalSpaceSubtype

/-- Composition is continuous in both embeddings. -/
theorem continuous_comp (P Q R : Man n) : Continuous fun p : (P ⟶ Q) × (Q ⟶ R) => p.1 ≫ p.2 :=
  ((Bun.continuous_comp _ _ _).comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable (n) in
/-- The objects of the simplicial category of smooth manifolds. -/
abbrev Obj : Type 1 := Objects (Man.continuous_comp (n := n))

/-- The manifold of an object. -/
def Obj.piece (P : Obj n) : Piece n := Man.piece P

variable (n) in
/-- The functor that sends a manifold to its tangent bundle and an embedding to its tangent map. -/
def tangentFunctor : Obj n ⥤ Bun.Obj n where
  obj P := tangentBundle P.piece
  map t := t.1

end Man

variable (n) in
/-- **The tangent classifier**: the functor of infinity-categories that sends a smooth manifold to
its space of points with the tangent bundle. -/
def tangent : SimplicialNerve (Man.Obj n) ⟶ SimplicialNerve (Bun.Obj n) :=
  mapOfEnriched (Objects.functor (Man.tangentFunctor n) fun _ _ => continuous_subtype_val)

variable {L : Type} [TopologicalSpace L]

variable (n L) in
/-- A smooth manifold with a framing of its tangent bundle and a map to `L`. -/
structure Lift : Type 1 where
  /-- The manifold, with a framing that serves as coordinates. -/
  piece : Piece n
  /-- The map to `L`. -/
  toBase : C(piece.pts, L)
  /-- The framing in these coordinates. -/
  framing : C(piece.pts, GLn n)

namespace Lift

/-- The points of the manifold, with the framing and the map to `L`. -/
def fr (M : Lift n L) : Fr n L := ⟨⟨⟨M.piece.pts⟩, M.toBase⟩, M.framing⟩

/-- The map of tangent bundles of a morphism. -/
def bundleMap {M N : Lift n L} (f : M.fr ⟶ N.fr) :
    tangentBundle M.piece ⟶ tangentBundle N.piece :=
  (Fr.forget n L).map (X := M.fr) (Y := N.fr) f

/-- The embeddings with a homotopy of the maps to `L` and a path of framings. -/
instance instCategory : Category.{0} (Lift n L) where
  Hom M N := {f : M.fr ⟶ N.fr // IsTangentMap M.piece N.piece (bundleMap f)}
  id M := ⟨𝟙 M.fr, by
    have h : bundleMap (𝟙 M.fr) = 𝟙 (tangentBundle M.piece) := (Fr.forget n L).map_id M.fr
    rw [h]
    exact isTangentMap_id M.piece⟩
  comp {M N P} f g := ⟨f.1 ≫ g.1, by
    have h : bundleMap (f.1 ≫ g.1) = bundleMap f.1 ≫ bundleMap g.1 :=
      (Fr.forget n L).map_comp (X := M.fr) (Y := N.fr) (Z := P.fr) f.1 g.1
    rw [h]
    exact f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

instance instTopologicalSpaceHom (M N : Lift n L) : TopologicalSpace (M ⟶ N) :=
  instTopologicalSpaceSubtype

/-- Composition is continuous in both morphisms. -/
theorem continuous_comp (M N P : Lift n L) : Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2 :=
  ((Fr.continuous_comp M.fr N.fr P.fr).comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable (n L) in
/-- The objects of the simplicial category of manifolds with a framing and a map to `L`. -/
abbrev Obj : Type 1 := Objects (Lift.continuous_comp (n := n) (L := L))

/-- The manifold of an object with its framing and its map to `L`. -/
def Obj.lift (M : Obj n L) : Lift n L := M

variable (n L) in
/-- The functor that forgets the framing and the map to `L`. -/
def forget : Obj n L ⥤ Man.Obj n where
  obj M := (⟨M.lift.piece⟩ : Man n)
  map f := ⟨bundleMap f.1, f.2⟩
  map_id M := Subtype.ext ((Fr.forget n L).map_id M.lift.fr)
  map_comp {M N P} f g := Subtype.ext ((Fr.forget n L).map_comp (X := M.lift.fr) (Y := N.lift.fr)
    (Z := P.lift.fr) f.1 g.1)

/-- The embedding of a morphism depends continuously on it. -/
theorem continuous_forget (M N : Obj n L) : Continuous fun f : M ⟶ N => (forget n L).map f :=
  ((Fr.continuous_map M.lift.fr N.lift.fr).comp continuous_subtype_val).subtype_mk _

variable (n L) in
/-- The functor that forgets the smooth structure. -/
def toFr : Obj n L ⥤ Fr.Obj n L where
  obj M := M.lift.fr
  map f := f.1

variable (n L) in
/-- The simplicial functor that forgets the framing and the map to `L`. -/
abbrev forgetFunctor : EnrichedFunctor SSet.{0} (Obj n L) (Man.Obj n) :=
  Objects.functor (forget n L) continuous_forget

variable (n L) in
/-- The simplicial functor that forgets the smooth structure. -/
abbrev toFrFunctor : EnrichedFunctor SSet.{0} (Obj n L) (Fr.Obj n L) :=
  Objects.functor (toFr n L) fun _ _ => continuous_subtype_val

end Lift

variable (n L) in
/-- **Smooth manifolds with a framing and a map to `L` form the fibre product** of smooth manifolds
and of spaces with a framing and a map to `L`. -/
theorem isPullback_lift : IsPullback (mapOfEnriched (Lift.forgetFunctor n L))
    (mapOfEnriched (Lift.toFrFunctor n L)) (tangent n) (mapOfEnriched (Fr.forgetFunctor n L)) := by
  refine isPullback_mapOfEnriched ?_ ?_ ?_ rfl ?_
  · rintro P ⟨⟨X, f⟩, A⟩ h
    obtain rfl : X = ⟨P.piece.pts⟩ := (congrArg Bun.space h).symm
    exact ⟨(⟨P.piece, f, A⟩ : Lift n L), rfl, rfl⟩
  · intro X Y m x y h₁ h₂
    exact Objects.simplexMap_injective (ContinuousMap.ext fun t => Subtype.ext
      (congrArg (fun z => Objects.simplexMap z t) h₂))
  · intro X Y m a e h
    have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
    let a' := Objects.simplexMap a
    let e' := Objects.simplexMap e
    have he : ∀ t, (a' t).1 = (Fr.forget n L).map (e' t) := fun t =>
      congrArg (fun z => Objects.simplexMap z t) h'
    let f : C(stdSimplex ℝ (Fin (m.unop.len + 1)), X ⟶ Y) :=
      ⟨fun t => ⟨e' t, (he t).subst (motive := IsTangentMap _ _) (a' t).2⟩,
        e'.continuous.subtype_mk _⟩
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) m).symm f, ?_, ?_⟩
    · exact Objects.simplexMap_injective (ContinuousMap.ext fun t => Subtype.ext (he t).symm)
    · exact Objects.simplexMap_injective (ContinuousMap.ext fun t => rfl)
  · rintro ⟨P, f, A⟩ ⟨Q, g, B⟩ h h'
    obtain rfl : P = Q := congrArg Man.piece h
    obtain ⟨h₁, h₂⟩ := Fr.mk.inj h'
    obtain rfl : f = g := eq_of_heq (LCOver.mk.inj h₁).2
    exact congrArg (Lift.mk P f) (eq_of_heq h₂)

end Supplements.TangentLift

end
