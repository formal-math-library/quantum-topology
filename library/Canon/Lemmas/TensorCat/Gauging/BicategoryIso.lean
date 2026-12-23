/-
Invertible 2-morphisms in the two bicategories of the gauging correspondence.
-/
import Canon.TensorCat.Gauging.ContainingRep
import Canon.TensorCat.Gauging.CrossedFunctor

/-!
# Invertible 2-morphisms from natural isomorphisms

A monoidal natural isomorphism compatible with the data of two 1-morphisms is an invertible
2-morphism, for braided fusion categories containing `Rep(G)` and for braided `G`-crossed fusion
categories.
-/

open CategoryTheory MonoidalCategory

universe w w' v u

namespace TensorCat

namespace BraidedFusionContainingRep

variable {k : Type w} [Field k] {G : Type w} [Group G]
  {X Y : BraidedFusionContainingRep.{w, v, u} k G}

/-- An invertible transformation from a monoidal natural isomorphism compatible with the
isomorphisms of the embeddings. -/
def isoMk {F F' : X ⟶ Y} (e : F.functor ≅ F'.functor) (he : NatTrans.IsMonoidal e.hom)
    (comm : ∀ V, e.hom.app (X.embedding.obj V) ≫ F'.compIso.hom.app V = F.compIso.hom.app V) :
    F ≅ F' where
  hom := ⟨e.hom, he, comm⟩
  inv := ⟨e.inv, have := he; inferInstance, fun V => by rw [← comm, Iso.inv_hom_id_app_assoc]⟩
  hom_inv_id := hom₂_ext e.hom_inv_id
  inv_hom_id := hom₂_ext e.inv_hom_id

end BraidedFusionContainingRep

namespace BraidedGCrossedFusion

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {X Y : BraidedGCrossedFusion.{w, w', v, u} k G}

/-- An invertible transformation from a monoidal natural isomorphism compatible with the
isomorphisms `η`. -/
def isoMk {F F' : X ⟶ Y} (e : F.functor ≅ F'.functor) (he : NatTrans.IsMonoidal e.hom)
    (comm : ∀ (g : G) (A : X.carrier),
      (F.η g).hom.app A ≫ (Y.crossed.action.F g).map (e.hom.app A) =
        e.hom.app ((X.crossed.action.F g).obj A) ≫ (F'.η g).hom.app A) : F ≅ F' where
  hom := ⟨e.hom, he, comm⟩
  inv := ⟨e.inv, have := he; inferInstance, fun g A => by
    rw [← cancel_epi (e.hom.app ((X.crossed.action.F g).obj A)), ← reassoc_of% comm g A,
      ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id,
      Iso.hom_inv_id_app_assoc]⟩
  hom_inv_id := hom₂_ext e.hom_inv_id
  inv_hom_id := hom₂_ext e.inv_hom_id

end BraidedGCrossedFusion

end TensorCat
