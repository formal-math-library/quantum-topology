/-
Stalks of iterated inverse images of sheaves and complexes of sheaves.
-/
import Canon.TopologicalTheories.SkeinFloer.CochainSheaf
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.Homology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.StalkMap

/-!
# Pulling germs back along composable maps

Pulling a germ back along `i` and then along `j` gives, through `sheafPullbackComp`, its pull-back
along `j ≫ i`; the same holds on the stalks of cohomology sheaves of complexes.

## Main results

* `FarTopology.SkeinFloer.pullbackStalkHom_sheafPullbackComp`: for sheaves.
* `FarTopology.SkeinFloer.stalkHomologyMap_pullbackComp`: for complexes, along an equality of maps.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [Field k] {X P P' : TopCat.{0}} (j : P' ⟶ P) (i : P ⟶ X)

/-- Stalk maps of maps into direct images compose. -/
theorem stalkTranspose_stalkTranspose {A : TopCat.Presheaf (ModuleCat.{0} k) X}
    {B : TopCat.Presheaf (ModuleCat.{0} k) P} {C : TopCat.Presheaf (ModuleCat.{0} k) P'}
    (α : A ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{0} k) i).obj B)
    (β : B ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{0} k) j).obj C) (x : P') :
    stalkTranspose (j ≫ i) (α ≫ (TopCat.Presheaf.pushforward (ModuleCat.{0} k) i).map β) x =
      stalkTranspose i α (j x) ≫ stalkTranspose j β x := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
  refine (germ_stalkTranspose _ x U hU).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (α.app (op U) ≫ ·)
    (germ_stalkTranspose β x ((Opens.map i).obj U) hU).symm).trans ?_
  exact (germ_stalkTranspose_assoc α (j x) U hU _).symm

/-- **A germ pulled back twice is the germ pulled back along the composite.** -/
theorem pullbackStalkHom_sheafPullbackComp (F : X.Sheaf (ModuleCat.{0} k)) (x : P') :
    pullbackStalkHom i F (j x) ≫
        pullbackStalkHom j ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F) x ≫
          (moduleStalk k x).map ((sheafPullbackComp k j i).hom.app F) =
      pullbackStalkHom (j ≫ i) F x := by
  have h := congrArg (·.hom) (Adjunction.unit_leftAdjointUniq_hom_app
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) j))
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (j ≫ i)) F)
  refine (congrArg (pullbackStalkHom i F (j x) ≫ ·)
    (stalkTranspose_comp (g := j) _ ((sheafPullbackComp k j i).hom.app F).hom x).symm).trans ?_
  refine (stalkTranspose_stalkTranspose j i _ _ x).symm.trans ?_
  exact congrArg (fun α => stalkTranspose (j ≫ i) α x) h

/-- A comparison of inverse images compatible with pulled back germs of sheaves is compatible with
those of cohomology sheaves. -/
theorem stalkHomologyMap_mapNatTrans
    (τ : TopCat.Sheaf.pullback (ModuleCat.{0} k) i ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) j ⟶
      TopCat.Sheaf.pullback (ModuleCat.{0} k) (j ≫ i))
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ) (x : P') (n : ℤ)
    (hτ : ∀ F, pullbackStalkHom i F (j x) ≫
        pullbackStalkHom j ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F) x ≫
          (moduleStalk k x).map (τ.app F) = pullbackStalkHom (j ≫ i) F x) :
    stalkHomologyMap (j := i) (C := K) (𝟙 _) (j x) n ≫
        stalkHomologyMap (j := j) ((NatTrans.mapHomologicalComplex τ _).app K) x n =
      stalkHomologyMap (j := j ≫ i) (C := K) (𝟙 _) x n := by
  have hc : (TopCat.Sheaf.pullback (ModuleCat.{0} k) i ⋙
      TopCat.Sheaf.pullback (ModuleCat.{0} k) j).PreservesHomology := inferInstance
  have h1 := homologyMap_mapNatTrans_comp_hom (K.sc n) τ
  rw [mapHomologyIso_comp_functor, Iso.trans_hom, Functor.mapIso_hom] at h1
  have key : (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).map
      ((K.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) i)).inv ≫
      (((((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).sc n).mapHomologyIso
          (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)).inv ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K) n =
      τ.app (K.homology n) ≫
        ((K.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) (j ≫ i))).inv := by
    refine (Iso.eq_comp_inv _).2 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ h1))).trans ?_
    refine (congrArg _ (congrArg _ (Category.assoc _ _ _))).trans ?_
    refine (congrArg _ (Iso.inv_hom_id_assoc _ _)).trans ?_
    exact ((TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapIso
      ((K.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) i))).inv_hom_id_assoc _
  simp only [stalkHomologyMap, HomologicalComplex.homologyMap_id, Category.assoc]
  refine (congrArg (pullbackStalkHom i (K.homology n) (j x) ≫ ·) ?_).trans
    (((reassoc_of% (hτ (K.homology n))) _).trans (congrArg (pullbackStalkHom (j ≫ i) _ x ≫ ·)
      (congrArg (moduleStalk k x).map (Category.comp_id _).symm)))
  refine (congrArg (fun f => (moduleStalk k (j x)).map f ≫ _) (Category.comp_id
    ((K.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) i)).inv)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullbackStalkHom_naturality j
    ((K.sc n).mapHomologyIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) i)).inv x).symm)).trans
      ((Category.assoc _ _ _).trans (congrArg (pullbackStalkHom j _ x ≫ ·) ?_))
  exact ((Functor.map_comp _ _ _).symm.trans (congrArg (moduleStalk k x).map key)).trans
    (Functor.map_comp _ _ _)

/-- **Germs of cohomology classes pulled back along equal maps agree** under the comparison of
iterated inverse images. -/
theorem stalkHomologyMap_pullbackComp {h : P' ⟶ X} (e : j ≫ i = h)
    (K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ) (x : P') (n : ℤ) (U : Opens X)
    (hU : i (j x) ∈ U) (hU' : h x ∈ U) (s : (K.homology n).presheaf.obj (op U)) :
    stalkHomologyMap (j := j) ((NatIso.mapHomologicalComplex (sheafPullbackComp k j i ≪≫
          eqToIso (by rw [e])) (ComplexShape.up ℤ)).hom.app K) x n
        (stalkHomologyMap (j := i) (C := K) (𝟙 _) (j x) n
          ((K.homology n).presheaf.germ U (i (j x)) hU s)) =
      stalkHomologyMap (j := h) (C := K) (𝟙 _) x n
        ((K.homology n).presheaf.germ U (h x) hU' s) := by
  subst e
  have hτ : ∀ F, pullbackStalkHom i F (j x) ≫
      pullbackStalkHom j ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F) x ≫
        (moduleStalk k x).map ((sheafPullbackComp k j i ≪≫ eqToIso rfl).hom.app F) =
      pullbackStalkHom (j ≫ i) F x := fun F => by
    rw [eqToIso_refl, Iso.trans_refl]
    exact pullbackStalkHom_sheafPullbackComp j i F x
  exact ConcreteCategory.congr_hom
    (stalkHomologyMap_mapNatTrans j i (sheafPullbackComp k j i ≪≫ eqToIso rfl).hom K x n hτ)
    ((K.homology n).presheaf.germ U ((j ≫ i) x) hU s)

end FarTopology.SkeinFloer

end
