import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAction

/-!
# The regular balanced Deligne–Kelly product

If the right action of `D` on a locally presentable category `M` is cocontinuous in each variable,
it exhibits `M` as the balanced Deligne–Kelly product of `M` and `D` over `D`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction

namespace Canon

universe w v u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{v} M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

/-- The right action is a balanced Deligne–Kelly product of the module category and the acting
category. -/
theorem isBalancedDeligneKellyProduct_rightAction
    (h : IsCocontinuousBilinear k (rightActionBalanced k C D M).toFunctor) :
    (rightActionBalanced k C D M).IsBalancedDeligneKellyProduct where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := h
  isEquivalence L _ _ _ _ :=
    { faithful := ⟨fun {G G'} η θ he ↦ by
        have := rightActionBalanced.postcomp_faithful (k := k) (C := C) (D := D) (M := M) (L := L)
        exact (ObjectProperty.ιOfLE fun _ hG ↦
          IsCocontinuousLinear.isRightExactLinear k hG).map_injective
            (((rightActionBalanced k C D M).postcomp L).map_injective
              congr(($he).hom))⟩
      full := ⟨fun {G G'} τ ↦ by
        have := rightActionBalanced.postcomp_full (k := k) (C := C) (D := D) (M := M) (L := L)
        obtain ⟨η, hη⟩ := ((rightActionBalanced k C D M).postcomp L).map_surjective τ.hom
        exact ⟨ObjectProperty.homMk η.hom, ObjectProperty.hom_ext _ hη⟩⟩
      essSurj := ⟨fun F ↦ by
        have := rightActionBalanced.postcomp_essSurj (k := k) (C := C) (D := D) (M := M) (L := L)
        obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
          (F := (rightActionBalanced k C D M).postcomp L) F.obj
        let e' : G.obj ≅ F.obj.toFunctor.flip.obj (𝟙_ D) :=
          NatIso.ofComponents (fun m ↦
            G.obj.mapIso (MonoidalRightAction.actionUnitIso (C := D) m).symm ≪≫
              { hom := (e.hom.toNatTrans.app m).app (𝟙_ D)
                inv := (e.inv.toNatTrans.app m).app (𝟙_ D)
                hom_inv_id := congr((($(e.hom_inv_id)).toNatTrans.app m).app (𝟙_ D))
                inv_hom_id := congr((($(e.inv_hom_id)).toNatTrans.app m).app (𝟙_ D)) })
            fun {m m'} f ↦ by
              have hn : G.obj.map (f ⊵ᵣ 𝟙_ D) ≫ (e.hom.toNatTrans.app m').app (𝟙_ D) =
                  (e.hom.toNatTrans.app m).app (𝟙_ D) ≫ (F.obj.toFunctor.map f).app (𝟙_ D) :=
                NatTrans.congr_app (e.hom.toNatTrans.naturality f) (𝟙_ D)
              change G.obj.map f ≫
                  G.obj.map (MonoidalRightAction.actionUnitIso (C := D) m').inv ≫
                    (e.hom.toNatTrans.app m').app (𝟙_ D) =
                (G.obj.map (MonoidalRightAction.actionUnitIso (C := D) m).inv ≫
                    (e.hom.toNatTrans.app m).app (𝟙_ D)) ≫ (F.obj.toFunctor.map f).app (𝟙_ D)
              refine Eq.trans ?_ (Category.assoc _ _ _).symm
              refine Eq.trans ?_ (congrArg (_ ≫ ·) hn)
              refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
              refine congrArg (· ≫ _) ?_
              refine (G.obj.map_comp _ _).symm.trans (Eq.trans ?_ (G.obj.map_comp _ _))
              exact congrArg G.obj.map (MonoidalRightAction.actionUnitIso_inv_naturality f).symm
        have hF := F.property.cocontinuousLinear_right (𝟙_ D)
        have := hF.preservesColimits
        exact ⟨⟨G.obj, G.property.additive, G.property.linear,
          preservesColimits_of_natIso e'.symm⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

end Canon
