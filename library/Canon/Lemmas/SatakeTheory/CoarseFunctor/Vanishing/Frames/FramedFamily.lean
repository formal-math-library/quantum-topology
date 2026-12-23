import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedSpread
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Unions

/-!
# Families of finite subsets with a common point

Among the families of finite subsets of a curve that contain a point `x`, the set `{x}` is final,
and every family maps to that of all subsets containing `x`, without a change of the subsets.  Other
families may be added.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily x`: the category, with `FramedFamily.all`,
  `FramedFamily.point` and `FramedFamily.extend`.
* `SatakeTheory.CoarseFunctor.FramedFamily.toAll`, `SatakeTheory.CoarseFunctor.FramedFamily.toPoint`,
  `SatakeTheory.CoarseFunctor.FramedFamily.forget`: the maps.
* `SatakeTheory.CoarseFunctor.FramedFamily.isPullback_extendMap`: the framed prestacks change base.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (Prestack.algebraPoints X).sections)

/-- The families of finite subsets that contain a point. -/
abbrev FramedFamily := (ContainsPoint x).FullSubcategory

/-- The finite subsets that contain a point. -/
def subsetsContaining : Subfunctor (finiteSubsets (Prestack.algebraPoints X)) where
  obj R := {S | x.1 R ∈ S.1}
  map f _ h := ⟨_, h, x.2 f⟩

namespace FramedFamily

/-- All finite subsets that contain the point. -/
def all : FramedFamily x :=
  ⟨.ofKind (subsetsContaining x), fun _ S => S.2⟩

/-- The point alone. -/
def point : FramedFamily x where
  obj :=
    { index := (Functor.const _).obj PUnit
      subset :=
        { app R := ↾fun _ => ⟨{x.1 R}, Set.finite_singleton _, Set.singleton_nonempty _⟩
          naturality R R' f := by
            ext
            exact Subtype.ext ((Set.image_singleton).trans (congrArg _ (x.2 f))).symm } }
  property _ _ := Set.mem_singleton _

variable {x} (A A' : FramedFamily x) (B : SubsetFamily X)

/-- The union with another family. -/
def extend : FramedFamily x :=
  ⟨.union A.obj B, fun R n => Set.mem_union_left _ (A.property R n.1)⟩

/-- Forgetting the other family. -/
def forget : A.extend B ⟶ A :=
  ObjectProperty.homMk SubsetFamily.union.fst

/-- A family of subsets that contain the point maps to all of them. -/
def toAll : A ⟶ all x :=
  ObjectProperty.homMk (SubsetFamily.toKind A.property)

/-- The point is a part of subsets that contain it. -/
def toPoint : A ⟶ point x :=
  ObjectProperty.homMk
    { index := { app _ := ↾fun _ => PUnit.unit }
      subset_le R n := Set.singleton_subset_iff.2 (A.property R n) }

variable {A A'}

/-- Unions with another family are functorial. -/
def extendMap (f : A ⟶ A') : A.extend B ⟶ A'.extend B :=
  ObjectProperty.homMk (SubsetFamily.union.map f.hom B)

variable {W E : Prestack k} (e : E ⟶ W) (he : SSet.leftFibrations (Prestack.Hom.points e))

/-- **Framed prestacks change base**: forgetting additional points commutes with maps of families
that keep the subsets. -/
theorem isPullback_extendMap {f : A ⟶ A'} (hf : f.hom.index ≫ A'.obj.subset = A.obj.subset) :
    IsPullback (Prestack.Hom.points ((framedSpreads x e he).map (extendMap B f)))
      (Prestack.Hom.points ((framedSpreads x e he).map (A.forget B)))
      (Prestack.Hom.points ((framedSpreads x e he).map (A'.forget B)))
      (Prestack.Hom.points ((framedSpreads x e he).map f)) :=
  isPullback_liftedPrestacks_map _ e he rfl (isPullback_spreads_map W
    (SubsetFamily.isPullback_union_map f.hom B) (SubsetFamily.union.map_subset hf B) hf)

end FramedFamily

end SatakeTheory.CoarseFunctor

end
