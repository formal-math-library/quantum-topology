import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverSwap
import Canon.Lemmas.StatementNotions.Supercohomology.ProductPentagon

/-!
# The exchange of the factors of the product of indexed linear Gray categories

The products `IndexedCat.over` of two linear Gray categories in both orders are isomorphic, over the
exchange of the two sets of objects.

## Main definitions

* `IndexedCat.exchange`: the morphism that exchanges the two factors of `IndexedCat.over`.

## Main results

* `IndexedCat.exchange_naturality`: it is natural.
* `IndexedCat.isDenseEmbedding_exchange`: it is a dense embedding.
-/

universe u

open CategoryTheory HigherFusion TensorCat FurtherProofs.RelativeProduct
open HigherFusion.CentralCat (reindexHom)

namespace FurtherProofs.MultifusionClassification.IndexedCat

variable {k : Type u} [Field k] [IsAlgClosed k] {T V T' V' : IndexedCat.{u, u} k (SuperVec k).1}
  {μ κ : Type} {A B : CentralCat.{u, u} k μ (SuperVec k).1}
  {A' B' : CentralCat.{u, u} k κ (SuperVec k).1}

theorem pairOver_comp_overSwap (c : μ → κ) (f : A ⟶ A'.reindex c) (g : B ⟶ B'.reindex c) :
    pairOver c f g ≫ ofHom (overSwap A' B') = ofHom (overSwap A B) ≫ pairOver c g f := by
  rw [ofHom_comp, comp_ofHom]
  exact congrArg (Hom.mk (X := of (MultifusionClassification.over A B))
    (Y := of (MultifusionClassification.over B' A')) c) (overSwap_naturality c f g)

variable (T V) in
/-- The exchange of the factors of a product. -/
noncomputable def exchange : IndexedCat.over.obj (T, V) ⟶ IndexedCat.over.obj (V, T) :=
  ofHom (overSwap (T.toCentralCat.reindex Prod.fst) (V.toCentralCat.reindex Prod.snd)) ≫
    pair (ofReindex V Prod.snd) (ofReindex T Prod.fst)

theorem pair_comp_exchange (f : of A ⟶ T) (g : of B ⟶ V) :
    pair f g ≫ exchange T V = ofHom (overSwap A B) ≫ pair g f := by
  have h := pairOver_comp_overSwap (A' := T.toCentralCat.reindex Prod.fst)
    (B' := V.toCentralCat.reindex Prod.snd) (fun i => (f.onIndex i, g.onIndex i)) f.toHom g.toHom
  have h' := (pairOver_comp_pair (A' := V.toCentralCat.reindex Prod.snd)
    (B' := T.toCentralCat.reindex Prod.fst) (fun i => (f.onIndex i, g.onIndex i)) g.toHom f.toHom
      (ofReindex V Prod.snd) (ofReindex T Prod.fst)).trans
        (congrArg₂ pair (comp_ofReindex _ _ _) (comp_ofReindex _ _ _))
  rw [exchange]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h')

variable (T V) in
theorem pair_ofReindex_self :
    pair (ofReindex T Prod.fst) (ofReindex V Prod.snd) = 𝟙 (IndexedCat.over.obj (T, V)) :=
  congrArg (Hom.mk (X := IndexedCat.over.obj (T, V)) (Y := IndexedCat.over.obj (T, V)) id)
    (overReindexed_id (T.toCentralCat.reindex Prod.fst) (V.toCentralCat.reindex Prod.snd))

open scoped Prod in
/-- The exchange is natural. -/
theorem exchange_naturality (f : T ⟶ T') (g : V ⟶ V') :
    IndexedCat.over.map (f ×ₘ g) ≫ exchange T' V' =
      exchange T V ≫ IndexedCat.over.map (g ×ₘ f) := by
  have h : IndexedCat.over.map (f ×ₘ g) = pair (ofReindex T Prod.fst ≫ f)
      (ofReindex V Prod.snd ≫ g) := (Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) (pair_ofReindex_self T V).symm).trans (pair_comp_map _ _ f g))
  rw [h]
  refine (pair_comp_exchange _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (pair_comp_map _ _ g f).symm

omit [IsAlgClosed k] in
theorem isDenseEmbedding_ofHom_comp {a : A ⟶ B} {f : of B ⟶ T} (ha : IsDenseEmbedding a.functor)
    (hf : IsDenseEmbedding f.toHom.functor) : IsDenseEmbedding (ofHom a ≫ f).toHom.functor :=
  ha.comp hf

theorem isDenseEmbedding_pair {f : of A ⟶ T} {g : of B ⟶ V} (hf : IsDenseEmbedding f.toHom.functor)
    (hg : IsDenseEmbedding g.toHom.functor) : IsDenseEmbedding (pair f g).toHom.functor :=
  isDenseEmbedding_overReindexed (X' := T.toCentralCat.reindex Prod.fst)
    (Y' := V.toCentralCat.reindex Prod.snd) hf hg

theorem isDenseEmbedding_exchange (T V : IndexedCat.{u, u} k (SuperVec k).1) :
    IsDenseEmbedding (exchange T V).toHom.functor :=
  isDenseEmbedding_ofHom_comp (a := overSwap _ _)
    (f := pair (ofReindex V Prod.snd) (ofReindex T Prod.fst)) (isDenseEmbedding_overSwap _ _)
      (isDenseEmbedding_pair (isDenseEmbedding_id _) (isDenseEmbedding_id _))

end FurtherProofs.MultifusionClassification.IndexedCat
