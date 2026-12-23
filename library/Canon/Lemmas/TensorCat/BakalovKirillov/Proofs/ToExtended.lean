/-
The modular functors extended by a category from the modular functors of Bakalov and Kirillov.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Proofs.GlueIso
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.FusionMoves

/-!
# From the modular functors of Bakalov and Kirillov to those extended by a category

A modular functor of Bakalov and Kirillov which induces the ribbon structure of `C` has the same
spaces of surfaces as a modular functor extended by `C`: gluing along one simple object and its dual
instead of pairs of simple objects with multiplicities.

## Main definitions

* `TensorCat.BakalovKirillov.toExtended`: the modular functor extended by `C`.

## Main results

* `TensorCat.BakalovKirillov.exists_corresponds`: it corresponds to the given one.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB BordismB.ParametrizedSurface
open BordismPresentation.ModularFunctor BordismPresentation.ModularFunctor.Labels
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat.BakalovKirillov

section Word

variable {C : Type u} [Category.{v} C]

/-- A label may be replaced along a morphism. -/
theorem exists_replace {ι : Type*} (l : ι → C) (c : ι) {X Y : C} (h : l c = X) (d : X ⟶ Y) :
    ∃ (l' : ι → C) (hc : Y = l' c) (hl : ∀ s, s ≠ c → l s = l' s) (ζ : l ⟶ l'),
      ζ c = eqToHom h ≫ d ≫ eqToHom hc ∧ ∀ s hs, ζ s = eqToHom (hl s hs) := by
  classical
  have hc : Y = Function.update l c Y c := (Function.update_self c Y l).symm
  have hl s (hs : s ≠ c) : l s = Function.update l c Y s := (Function.update_of_ne hs Y l).symm
  refine ⟨Function.update l c Y, hc, hl, fun s =>
    if hs : s = c then eqToHom (hs ▸ h) ≫ d ≫ eqToHom (hs ▸ hc) else eqToHom (hl s hs), ?_,
    fun s hs => dif_neg hs⟩
  exact dif_pos rfl

end Word

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : ModularFunctor C}
  {D : RibbonData F θ} (H : ∀ i j, Function.Bijective (D.pairing i j))

/-- Gluing two standard spheres is the contraction by the evaluation. -/
theorem fusion_summandMap {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (h1 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (h2 : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (h3 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (h4 : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i : SimpleClass C) (A B : List C)
    (hl : U.labels lS lS' = G.labels i.out (i.out)ᘁ l)
    (hS : A ++ [(i.out)ᘁ] = List.ofFn fun k => lS (P.order k))
    (hS' : i.out :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [(i.out)ᘁ])) (v : 𝟙_ C ⟶ tensorWord (i.out :: B)) :
    D.sphereIso Q l (summandMap F (dualMult H) G l i
        ((F.space X).map (eqToHom hl) ((F.unionIso U lS lS').symm
          ((D.sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
            (D.sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS')))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractWord A i.out B ≫ eqToHom (congrArg tensorWord hT) := by
  have hlast : lS (P.order (Fin.last n)) = (i.out)ᘁ :=
    (labels_inl U lS lS' _).symm.trans ((congrFun hl _).trans (labels_snd G _ _ l))
  have hfirst : lS' (P'.order 0) = i.out :=
    (labels_inr U lS lS' _).symm.trans ((congrFun hl _).trans (labels_fst G _ _ l))
  have hinl k s (h : U.indexEquiv (G.keep k) = .inl s) : s ≠ P.order (Fin.last n) ∧ lS s = l k :=
    ⟨fun hs => keep_ne_snd G k (U.indexEquiv.eq_symm_apply.2 (h.trans (congrArg Sum.inl hs))),
      (union_labels_of_inl U lS lS' h).symm.trans ((congrFun hl _).trans (labels_keep G _ _ l k))⟩
  have hinr k t (h : U.indexEquiv (G.keep k) = .inr t) : lS' t = l k :=
    (union_labels_of_inr U lS lS' h).symm.trans ((congrFun hl _).trans (labels_keep G _ _ l k))
  have hb : U.indexEquiv (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) = .inl _ :=
    U.indexEquiv.apply_symm_apply _
  have ha : U.indexEquiv (U.indexEquiv.symm (.inr (P'.order 0))) = .inr _ :=
    U.indexEquiv.apply_symm_apply _
  obtain ⟨lS₂, hc, hlS, ζ, hζ, hζ'⟩ := exists_replace lS _ hlast (dualOutIso i).hom
  have hl₂ : U.labels lS₂ lS' = G.labels i.out (SimpleClass.dual ℂ i).out l := funext fun j => by
    rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
    · rw [labels_keep]
      rcases h : U.indexEquiv (G.keep k) with s | t
      · rw [union_labels_of_inl U lS₂ lS' h, ← hlS s (hinl k s h).1, (hinl k s h).2]
      · rw [union_labels_of_inr U lS₂ lS' h, hinr k t h]
    · rw [labels_fst, union_labels_of_inr U lS₂ lS' ha, hfirst]
    · rw [labels_snd, union_labels_of_inl U lS₂ lS' hb, hc]
  have key : eqToHom hl ≫ pairMap G (𝟙 i.out) (dualOutIso i).hom (𝟙 l) =
      U.labelsMap ζ (𝟙 lS') ≫ eqToHom hl₂ := by
    refine labels_hom_ext (G := G) (fun k => ?_) ?_ ?_
    · rcases h : U.indexEquiv (G.keep k) with s | t
      · simp [pairMap_keep, unionMap_of_inl U _ _ h, hζ' s (hinl k s h).1]
      · simp [pairMap_keep, unionMap_of_inr U _ _ h]
    · simp [pairMap_fst, unionMap_of_inr U _ _ ha]
    · simp [pairMap_snd, unionMap_of_inl U _ _ hb, hζ]
  obtain ⟨A', B', hgS, hgS', hgT, u', v', hu, hv, hnat⟩ :=
    exists_contractPair_natural (fun k => ζ (P.order k)) (fun k => 𝟙 (lS' (P'.order k)))
      (fun k => 𝟙 (l (Q.order k)))
      (fun k => by rw [hζ' _ (hinl _ _ (h3 k)).1, arrow_mk_eqToHom _ (hinl _ _ (h3 k)).2])
      (fun k => congrArg (fun X => Arrow.mk (𝟙 X)) (hinr _ _ (h4 k)).symm) (dualOutIso i).hom
      (𝟙 i.out) (by rw [hζ, arrow_mk_conj]) (congrArg (fun X => Arrow.mk (𝟙 X)) hfirst)
      (ε_ i.out (i.out)ᘁ) (pairing i) (by rw [tensorHom_id, whiskerRight_pairing]) hS hS' hT u v
  have hF := D.fusion P P' U G Q h1 h2 h3 h4 l lS₂ lS' i _ (dualMult H i) A' B' hl₂ hgS hgS' hgT
    u' v'
  rw [tensorWordMap_id, Category.comp_id, contractPair_eval] at hnat
  rw [tensorWordMap_id, Category.comp_id] at hv
  rw [pairing_dualMult, pairWord_eq_contractPair, ← hnat, ← hu, ← hv] at hF
  rw [summandMap_apply, ← hF, ← Functor.map_comp_apply, key, Functor.map_comp_apply]
  refine congrArg (fun z => D.sphereIso Q l (F.glue G l i _ _ ((F.space X).map (eqToHom hl₂) z))) ?_
  rw [LinearEquiv.eq_symm_apply, F.unionIso_natural, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul, CategoryTheory.Functor.map_id]
  refine congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ rfl
  refine (LinearEquiv.eq_symm_apply _).2 ((D.sphereIso_natural P ζ _).trans ?_)
  rw [LinearEquiv.apply_symm_apply]

/-- The modular functor extended by `C` which a modular functor of Bakalov and Kirillov with the
ribbon structure of `C` gives. -/
def toExtended (hθ : IsRibbon θ) (hC : IsSemisimple C ∧ Finite (SimpleClass C)) :
    ExtendedModularFunctor C θ hθ hC where
  space := F.space
  map := F.map
  map_natural := F.map_natural
  map_id := F.map_id
  map_comp := F.map_comp
  space_update_add := F.space_update_add
  space_update_smul := F.space_update_smul
  anomaly := F.anomaly
  map_addWeight := F.map_addWeight
  emptyIso := F.emptyIso
  emptyIso_map := F.emptyIso_map
  unionIso := F.unionIso
  unionIso_natural := F.unionIso_natural
  unionIso_map := F.unionIso_map
  unionIso_assoc := F.unionIso_assoc
  unionIso_comm := F.unionIso_comm
  unionIso_empty := F.unionIso_empty
  glueIso := glueIso H
  glueIso_natural := glueIso_natural H
  glueIso_map G := glueIso_map H G
  glueIso_swap G G' := glueIso_swap H G hθ G'
  glueIso_comm := glueIso_comm H
  glueIso_union := glueIso_union H
  sphereIso := D.sphereIso
  sphereIso_natural := D.sphereIso_natural
  sphereIso_map := D.sphereIso_map
  ribbonData :=
    { twist := D.twist
      braiding := D.braiding
      fusion := fun P P' U G Q h1 h2 h3 h4 l lS lS' i A B hl hS hS' hT u v => by
        rw [glueIso_symm_lof]
        exact fusion_summandMap H P P' U G Q h1 h2 h3 h4 l lS lS' i A B hl hS hS' hT u v }

/-- **Every modular functor of Bakalov and Kirillov with the ribbon structure of `C` comes from a
modular functor extended by `C`.** -/
theorem exists_corresponds (hθ : IsRibbon θ) (hC : IsSemisimple C ∧ Finite (SimpleClass C))
    (F : RibbonFunctor θ) (H : ∀ i j, Function.Bijective (F.data.pairing i j)) :
    ∃ (τ : ExtendedModularFunctor C θ hθ hC) (φ : _), Corresponds τ F φ :=
  ⟨toExtended H hθ hC, SurfaceIso.refl F.functor.toSurfaceFunctor,
    { sphereIso_app := fun _ _ _ => rfl
      glue_app := fun G l i _ r s hs x =>
        (glue_eq H G l r s hs x).trans (glueIso_symm_lof H G l i _).symm }⟩

end TensorCat.BakalovKirillov
