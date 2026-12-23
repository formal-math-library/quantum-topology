import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Homotopy

/-!
# Restricted nerves of diagrams of simplicial sets

A functor `f` from a small category `K` into diagrams of simplicial sets turns a diagram `X` into
the presheaf of spaces `k ↦ Map(f k, X)` on `K`, and maps of diagrams into maps of presheaves,
compatibly with the mapping spaces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon

namespace mapSpace

variable {J : Type} [SmallCategory J]

/-- Restriction of mapping spaces along a functor of index categories. -/
def restrict {K : Type} [SmallCategory K] (G : K ⥤ J) (X Y : J ⥤ SSet.{0}) :
    mapSpace X Y ⟶ mapSpace (G ⋙ X) (G ⋙ Y) where
  app _ := ↾fun φ ↦ Functor.whiskerLeft G φ
  naturality _ _ _ := rfl

/-- The composite of a simplex `ψ` of `Map(X, Y)` and a simplex `φ` of `Map(Y, Z)`, the latter
taken along `σ`: on `x` and `s` it is `φ (ψ (x, s), σ s)`. -/
def compSimplex {X Y Z : J ⥤ SSet.{0}} {l m : SimplexCategoryᵒᵖ} (ψ : (mapSpace X Y).obj m)
    (σ : (SSet.stdSimplex.obj m.unop : SSet.{0}) ⟶ SSet.stdSimplex.obj l.unop)
    (φ : (mapSpace Y Z).obj l) : (mapSpace X Z).obj m where
  app j := lift (ψ.app j) (snd _ _ ≫ σ) ≫ φ.app j
  naturality i j a := by
    refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality a) p) x
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality a) p)
      (((ψ.app i).app p x, σ.app p x.2) : (Y.obj i).obj p × _)
    show (φ.app j).app p ((ψ.app j).app p ((X.map a).app p x.1, x.2), σ.app p x.2) =
      (Z.map a).app p ((φ.app i).app p ((ψ.app i).app p x, σ.app p x.2))
    exact (congrArg (fun y ↦ (φ.app j).app p (y, σ.app p x.2)) h₁).trans h₂

end mapSpace

variable {J K : Type} [SmallCategory J] [SmallCategory K] (f : K ⥤ J ⥤ SSet.{0})

/-- The restricted nerve of `X` along `f`: the presheaf of spaces `k ↦ Map(f k, X)`.


-/
def restrictedNerve (X : J ⥤ SSet.{0}) : Kᵒᵖ ⥤ SSet.{0} where
  obj k := mapSpace (f.obj k.unop) X
  map a := mapSpace.precomp (f.map a.unop) X
  map_id k := by
    show mapSpace.precomp (f.map (𝟙 k.unop)) X = _
    rw [f.map_id, mapSpace.precomp_id]
  map_comp a b := by
    show mapSpace.precomp (f.map (b.unop ≫ a.unop)) X = _
    rw [f.map_comp, mapSpace.precomp_comp]

/-- The action of the restricted nerve on mapping spaces: a simplex of `Map(X, Y)` acts on each
`Map(f k, X)` by composition. -/
def restrictedNerveMap (X Y : J ⥤ SSet.{0}) :
    mapSpace X Y ⟶ mapSpace (restrictedNerve f X) (restrictedNerve f Y) where
  app l := ↾fun φ ↦
    { app := fun k ↦
        { app := fun m ↦ ↾fun q ↦ mapSpace.compSimplex q.1 (SSet.yonedaEquiv.symm q.2) φ
          naturality := fun m m' a ↦ by
            refine ConcreteCategory.hom_ext _ _ fun q ↦ NatTrans.ext (funext fun j ↦ ?_)
            refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            refine congrArg (fun s ↦ (φ.app j).app p ((q.1.app j).app p
              (x.1, (SSet.stdSimplex.map a.unop).app p x.2), s)) ?_
            exact ConcreteCategory.congr_hom
              (NatTrans.congr_app (SSet.yonedaEquiv_symm_naturality_left a.unop q.2).symm p) x.2 }
      naturality := fun k k' b ↦ by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦
          NatTrans.ext (funext fun j ↦ ?_)
        exact SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun x ↦ rfl }
  naturality l l' a := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext (funext fun k ↦ ?_)
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦
      NatTrans.ext (funext fun j ↦ ?_)
    refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine congrArg (fun s ↦ (φ.app j).app p ((q.1.app j).app p x, s)) ?_
    have e : SSet.yonedaEquiv.symm q.2 ≫ SSet.stdSimplex.map a.unop =
        SSet.yonedaEquiv.symm ((SSet.stdSimplex.map a.unop).app m q.2) :=
      SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e p) x.2).symm

end Canon
