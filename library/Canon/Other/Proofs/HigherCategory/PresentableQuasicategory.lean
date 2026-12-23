import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Presentable quasicategories by presentations

A presentable quasicategory is given by a presentation: a small category `J` and a small set `S`
of maps of diagrams of simplicial sets on `J`. Its objects are the injectively fibrant `S`-local
diagrams and its mapping spaces are those of diagrams.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

universe u

namespace Canon

/-- A presentable quasicategory, given by a small category and a small set of maps of diagrams
of simplicial sets on it.


-/
structure PresentableQuasicategory where
  /-- The indexing category. -/
  Index : Type
  [category : SmallCategory Index]
  /-- The set of maps to be inverted. -/
  Gen : Type
  /-- The source of each map to be inverted. -/
  source : Gen → (Index ⥤ SSet.{0})
  /-- The target of each map to be inverted. -/
  target : Gen → (Index ⥤ SSet.{0})
  /-- The maps to be inverted. -/
  gen : ∀ i, source i ⟶ target i

instance (Q : PresentableQuasicategory) : SmallCategory Q.Index :=
  Q.category

/-- An object of a presented quasicategory: an injectively fibrant diagram which is local, in
that each map to be inverted induces a weak equivalence of mapping spaces into it.

-/
structure PresentableQuasicategory.IsObject (Q : PresentableQuasicategory)
    (X : Q.Index ⥤ SSet.{0}) : Prop where
  /-- The diagram is injectively fibrant. -/
  fibrant : IsInjectivelyFibrant X
  /-- The diagram is local. -/
  isLocal : ∀ i, IsWeakEquivalence (mapSpace.precomp (Q.gen i) X)

variable {J : Type} [SmallCategory J]

/-- An injective fibration of diagrams of simplicial sets: the right lifting property against
monomorphisms which are levelwise weak equivalences.

-/
def IsInjectiveFibration {X Y : J ⥤ SSet.{u}} (p : X ⟶ Y) : Prop :=
  ∀ ⦃A B : J ⥤ SSet.{u}⦄ (i : A ⟶ B), Mono i → IsLevelwiseWeakEquivalence i →
    HasLiftingProperty i p

/-- The projection of a product with a simplicial set to the diagram. -/
def mapSpace.proj (W : J ⥤ SSet.{0}) (K : SSet.{0}) : W ⋙ tensorRight K ⟶ W where
  app _ := fst _ _
  naturality _ _ _ := rfl

/-- The simplicial set of maps over a base `c`: the simplices of the mapping space which lie
over `c`.


-/
def overMapSpace {W H c : J ⥤ SSet.{0}} (t : W ⟶ c) (r : H ⟶ c) : SSet.{0} where
  obj l := {φ : (mapSpace W H).obj l // φ ≫ r = mapSpace.proj W _ ≫ t}
  map {l l'} a := ↾fun φ ↦ ⟨(mapSpace W H).map a φ.1,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) φ.2).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ t) (NatTrans.ext (funext fun _ ↦ rfl)))))⟩
  map_id l := ConcreteCategory.hom_ext _ _ fun φ ↦
    Subtype.ext (ConcreteCategory.congr_hom ((mapSpace W H).map_id l) φ.1)
  map_comp a b := ConcreteCategory.hom_ext _ _ fun φ ↦
    Subtype.ext (ConcreteCategory.congr_hom ((mapSpace W H).map_comp a b) φ.1)

section InternalHom

variable {c X Y H : J ⥤ SSet.{0}} {p : X ⟶ c} {q : Y ⟶ c} {r : H ⟶ c}

/-- The map `(X ×_c W) ⊗ K ⟶ X ×_c H` induced by a family `W ⊗ K ⟶ H` over `c`. -/
noncomputable def pullbackFamily {W : J ⥤ SSet.{0}} (t : W ⟶ c) (K : SSet.{0})
    (φ : W ⋙ tensorRight K ⟶ H) (hφ : φ ≫ r = mapSpace.proj W K ≫ t) :
    pullback p t ⋙ tensorRight K ⟶ pullback p r :=
  pullback.lift (mapSpace.proj _ K ≫ pullback.fst p t)
    (Functor.whiskerRight (pullback.snd p t) (tensorRight K) ≫ φ)
    (by
      rw [Category.assoc, Category.assoc, hφ, pullback.condition, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ t) (NatTrans.ext (funext fun _ ↦ rfl)))

lemma pullbackFamily_fst {W : J ⥤ SSet.{0}} (t : W ⟶ c) (K : SSet.{0})
    (φ : W ⋙ tensorRight K ⟶ H) (hφ : φ ≫ r = mapSpace.proj W K ≫ t) :
    pullbackFamily (p := p) t K φ hφ ≫ pullback.fst p r =
      mapSpace.proj _ K ≫ pullback.fst p t :=
  pullback.lift_fst _ _ _

lemma pullbackFamily_snd {W : J ⥤ SSet.{0}} (t : W ⟶ c) (K : SSet.{0})
    (φ : W ⋙ tensorRight K ⟶ H) (hφ : φ ≫ r = mapSpace.proj W K ≫ t) :
    pullbackFamily (p := p) t K φ hφ ≫ pullback.snd p r =
      Functor.whiskerRight (pullback.snd p t) (tensorRight K) ≫ φ :=
  pullback.lift_snd _ _ _

/-- The comparison of maps over `c` into `H` with maps over `c` out of fibre products with `X`,
given by an evaluation map `X ×_c H ⟶ Y` over `c`. -/
noncomputable def internalHomComparison {W : J ⥤ SSet.{0}} (t : W ⟶ c)
    (ev : pullback p r ⟶ Y) (hev : ev ≫ q = pullback.fst p r ≫ p) :
    overMapSpace t r ⟶ overMapSpace (pullback.fst p t ≫ p) q where
  app l := ↾fun φ ↦ ⟨pullbackFamily t _ φ.1 φ.2 ≫ ev, by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hev).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ p) (pullbackFamily_fst (r := r) t _ φ.1 φ.2)).trans
      (Category.assoc _ _ _)⟩
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext ?_
    show pullbackFamily t _ ((mapSpace W H).map a φ.1) _ ≫ ev =
      Functor.whiskerLeft (pullback p t)
        ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map a.unop)) ≫
          pullbackFamily t _ φ.1 φ.2 ≫ ev
    rw [← Category.assoc]
    refine congrArg (· ≫ ev) (pullback.hom_ext ?_ ?_)
    · refine (pullbackFamily_fst (r := r) t _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullbackFamily_fst (r := r) t _ φ.1 φ.2)).trans ((Category.assoc _ _ _).symm.trans ?_))
      exact congrArg (· ≫ pullback.fst p t) (NatTrans.ext (funext fun _ ↦ rfl))
    · refine (pullbackFamily_snd (r := r) t _ _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullbackFamily_snd (r := r) t _ φ.1 φ.2)).trans ?_)
      refine NatTrans.ext (funext fun j ↦ ?_)
      exact whisker_exchange_assoc ((pullback.snd p t).app j) (SSet.stdSimplex.map a.unop)
        (φ.1.app j)

/-- Objects over `c` have internal homs: for fibrations `p : X ⟶ c` and `q : Y ⟶ c` there is a
fibration `H ⟶ c` with an evaluation `X ×_c H ⟶ Y` over `c`, through which maps `W ⟶ H` over `c`
correspond to maps `X ×_c W ⟶ Y` over `c`.


-/
def PresentableQuasicategory.HasInternalHomsOver (Q : PresentableQuasicategory)
    (c : Q.Index ⥤ SSet.{0}) : Prop :=
  ∀ (X Y : Q.Index ⥤ SSet.{0}) (p : X ⟶ c) (q : Y ⟶ c), Q.IsObject X → Q.IsObject Y →
    IsInjectiveFibration p → IsInjectiveFibration q →
    ∃ (H : Q.Index ⥤ SSet.{0}) (r : H ⟶ c) (ev : pullback p r ⟶ Y)
      (hev : ev ≫ q = pullback.fst p r ≫ p),
      Q.IsObject H ∧ IsInjectiveFibration r ∧
        ∀ (W : Q.Index ⥤ SSet.{0}) (t : W ⟶ c), Q.IsObject W →
          IsWeakEquivalence (internalHomComparison t ev hev)

end InternalHom

end Canon
