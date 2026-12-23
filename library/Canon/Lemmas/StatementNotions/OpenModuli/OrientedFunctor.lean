/-
Maps of categories enriched in oriented simplicial sets and their functors of chains.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedMonoidal
import Canon.Lemmas.StatementNotions.OpenModuli.QuasiEquivalence

/-!
# Functors of chains

A map of categories enriched in oriented simplicial sets that is the identity on boundary types
gives a strict monoidal functor of the categories of chains.

## Main definitions

* `StatementNotions.OpenModuli.OrientedCategory.Hom`: the maps.
* `StatementNotions.OpenModuli.OrientedCategory.Hom.chainFunctor`: the functor of chains.
-/

open CategoryTheory Simplicial ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedCategory

open OrientedSimplicialSet OrientedPairing ChainDGCategory DGSymmetricMonoidalCategory

variable {L : Type u}

/-- A map of enriched symmetric monoidal categories that is the identity on boundary types. -/
structure Hom (S T : OrientedCategory L) where
  /-- The maps of morphisms. -/
  map : ∀ α β : OpenBoundary L, (S.hom α β).Hom (T.hom α β)
  map_strip : ∀ {α β : OpenBoundary L} (n : ℕ) (e : BoundaryIso α.1 β.1),
    (map α β).toFun n (S.strip n e) = T.strip n e
  map_comp : ∀ {α β γ : OpenBoundary L} (n : ℕ) (y : (S.hom β γ).simplices _⦋n⦌)
    (x : (S.hom α β).simplices _⦋n⦌), (map α γ).toFun n ((S.comp α β γ).toFun n y x) =
      (T.comp α β γ).toFun n ((map β γ).toFun n y) ((map α β).toFun n x)
  map_union : ∀ {α α' β β' : OpenBoundary L} (n : ℕ) (x : (S.hom α α').simplices _⦋n⦌)
    (y : (S.hom β β').simplices _⦋n⦌),
    (map (α.union β) (α'.union β')).toFun n ((S.union α α' β β').toFun n x y) =
      (T.union α α' β β').toFun n ((map α α').toFun n x) ((map β β').toFun n y)

namespace Hom

variable {S T : OrientedCategory L} (F : S.Hom T) {K : Type u} [CommRing K] {d : ℤ}

theorem mapChains_cross {X Y Z X' Y' Z' : OrientedSimplicialSet.{u}} (P : OrientedPairing X Y Z)
    (P' : OrientedPairing X' Y' Z') (f : X.Hom X') (g : Y.Hom Y') (h : Z.Hom Z')
    (H : ∀ n x y, h.toFun n (P.toFun n x y) = P'.toFun n (f.toFun n x) (g.toFun n y))
    (x : X.Chains K d) (y : Y.Chains K d) :
    h.mapChains K d (P.cross K d x y) = P'.cross K d (f.mapChains K d x) (g.mapChains K d y) := by
  rw [cross_map, ← Hom.mapChains_refl (P'.cross K d _ _), ← cross_compHom]
  exact cross_congr H x y

theorem mapChains_stripChain {α β : OpenBoundary L} (e : BoundaryIso α.1 β.1) :
    (F.map α β).mapChains K d (S.stripChain K d e) = T.stripChain K d e := by
  rw [stripChain, Hom.mapChains_chain, F.map_strip, stripChain]

variable (K d) in
/-- The strict monoidal functor of chains. -/
def chainFunctor : DGSymmetricMonoidalFunctor K (ChainCategory S K d) (ChainCategory T K d) where
  obj X := ⟨X.boundary⟩
  map {X Y} := (F.map X.boundary Y.boundary).mapChains K d
  map_id X := F.mapChains_stripChain _
  map_comp f g := mapChains_cross _ _ _ _ _ F.map_comp g f
  map_add := map_add _
  map_smul := map_smul _
  map_mem hf := Hom.mapChains_mem _ hf
  map_d f := (Hom.boundary_mapChains _ f).symm
  μ X Y := 𝟙 (⟨X.boundary.union Y.boundary⟩ : ChainCategory T K d)
  μ_mem X Y := (closedDegZero (R := K) (ChainCategory T K d)).id_mem _
  μ_natural f g := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (mapChains_cross _ _ _ _ _ F.map_union f g).symm
  associativity X Y Z := by
    show (T.comp _ _ _).cross K d ((T.comp _ _ _).cross K d ((F.map
        ((X.boundary.union Y.boundary).union Z.boundary)
          (X.boundary.union (Y.boundary.union Z.boundary))).mapChains K d (S.stripChain K d
            (BoundaryIso.assoc X.boundary.1 Y.boundary.1 Z.boundary.1)))
        (T.stripChain K d (BoundaryIso.refl _)))
          ((T.union _ _ _ _).cross K d (T.stripChain K d (BoundaryIso.refl _))
            (T.stripChain K d (BoundaryIso.refl _))) =
      (T.comp _ _ _).cross K d ((T.comp _ _ _).cross K d (T.stripChain K d (BoundaryIso.refl _))
        ((T.union _ _ _ _).cross K d (T.stripChain K d (BoundaryIso.refl _))
          (T.stripChain K d (BoundaryIso.refl _)))) (T.stripChain K d _)
    rw [mapChains_stripChain, union_stripChain, union_stripChain, comp_stripChain_stripChain,
      comp_stripChain_stripChain, comp_stripChain_stripChain, comp_stripChain_stripChain,
      BoundaryIso.union_refl_refl, BoundaryIso.union_refl_refl]
    rfl
  symmetry X Y := by
    show (T.comp _ _ _).cross K d (T.stripChain K d (BoundaryIso.refl _)) (T.stripChain K d _) =
      (T.comp _ _ _).cross K d ((F.map (X.boundary.union Y.boundary)
        (Y.boundary.union X.boundary)).mapChains K d (S.stripChain K d
          (BoundaryIso.swap X.boundary.1 Y.boundary.1))) (T.stripChain K d (BoundaryIso.refl _))
    rw [mapChains_stripChain, comp_stripChain_stripChain, comp_stripChain_stripChain]
    rfl

/-- The comparison maps of the functor of chains are identities. -/
def splitting : DerivedExtension.Splitting (F.chainFunctor K d) where
  ν X Y := 𝟙 (⟨X.boundary.union Y.boundary⟩ : ChainCategory T K d)
  ν_mem _ _ := (closedDegZero (R := K) (ChainCategory T K d)).id_mem _
  μ_ν _ _ := Category.comp_id _
  ν_μ _ _ := Category.comp_id _

theorem surjective_obj : Function.Surjective (F.chainFunctor K d).obj :=
  fun X => ⟨⟨X.boundary⟩, rfl⟩

end Hom

end StatementNotions.OpenModuli.OrientedCategory
