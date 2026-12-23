import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorOpposite

/-!
# Deligne–Kelly products and monoidal opposites

A Deligne–Kelly product of linear categories `M` and `N` is one of `M` and `Nᴹᵒᵖ` and of `Mᴹᵒᵖ`
and `N`, the underlying linear categories being the same.
-/

open CategoryTheory Limits MonoidalOpposite

namespace Canon

universe w v u₁ u₂ u u'

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear

variable {k : Type w} [CommRing k]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A cocontinuous linear functor read on the monoidal opposite is cocontinuous linear. -/
lemma IsCocontinuousLinear.unmop_comp {F : M ⥤ L} (h : IsCocontinuousLinear k F) :
    IsCocontinuousLinear k (unmopFunctor M ⋙ F) := by
  obtain ⟨_, _, _⟩ := h
  have : (unmopFunctor M).Additive := { map_add := rfl }
  have : (unmopFunctor M).Linear k := { map_smul := fun _ _ ↦ rfl }
  have : PreservesColimitsOfSize.{v, v} (unmopFunctor M) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv M).inverse)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- A cocontinuous linear functor on the monoidal opposite is cocontinuous linear on the
category. -/
lemma IsCocontinuousLinear.mop_comp {F : Mᴹᵒᵖ ⥤ L} (h : IsCocontinuousLinear k F) :
    IsCocontinuousLinear k (mopFunctor M ⋙ F) := by
  obtain ⟨_, _, _⟩ := h
  have : (mopFunctor M).Additive := { map_add := rfl }
  have : (mopFunctor M).Linear k := { map_smul := fun _ _ ↦ rfl }
  have : PreservesColimitsOfSize.{v, v} (mopFunctor M) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv M).functor)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable (k M N L) in
/-- Bifunctors cocontinuous in each variable, read with the second category replaced by its
monoidal opposite. -/
def CocontinuousBilinearFunctor.mopRight :
    CocontinuousBilinearFunctor k M N L ⥤ CocontinuousBilinearFunctor k M Nᴹᵒᵖ L :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringRight M (N ⥤ L) (Nᴹᵒᵖ ⥤ L)).obj
      ((Functor.whiskeringLeft Nᴹᵒᵖ N L).obj (unmopFunctor N)))
    fun B ↦ ⟨fun X ↦ (B.property.cocontinuousLinear_left X).unmop_comp,
      fun Y ↦ B.property.cocontinuousLinear_right Y.unmop⟩

variable (k M N L) in
/-- Bifunctors cocontinuous in each variable, read with the first category replaced by its
monoidal opposite. -/
def CocontinuousBilinearFunctor.mopLeft :
    CocontinuousBilinearFunctor k M N L ⥤ CocontinuousBilinearFunctor k Mᴹᵒᵖ N L :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft Mᴹᵒᵖ M (N ⥤ L)).obj (unmopFunctor M))
    fun B ↦ ⟨fun X ↦ B.property.cocontinuousLinear_left X.unmop,
      fun Y ↦ (B.property.cocontinuousLinear_right Y).unmop_comp⟩

instance : (CocontinuousBilinearFunctor.mopRight k M N L).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ ObjectProperty.hom_ext _ <| by
    ext X Y
    exact congr((($h).hom.app X).app (mop Y))⟩
  full := ⟨fun {_ _} τ ↦ ⟨ObjectProperty.homMk
    { app := fun X ↦
        { app := fun Y ↦ (τ.hom.app X).app (mop Y)
          naturality := fun _ _ f ↦ (τ.hom.app X).naturality f.mop }
      naturality := fun _ _ f ↦ by
        ext Y
        exact NatTrans.congr_app (τ.hom.naturality f) (mop Y) }, rfl⟩⟩
  essSurj := ⟨fun B ↦ ⟨⟨B.obj ⋙ (Functor.whiskeringLeft N Nᴹᵒᵖ L).obj (mopFunctor N),
    ⟨fun X ↦ (B.property.cocontinuousLinear_left X).mop_comp,
      fun Y ↦ B.property.cocontinuousLinear_right (mop Y)⟩⟩, ⟨Iso.refl _⟩⟩⟩

instance : (CocontinuousBilinearFunctor.mopLeft k M N L).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ ObjectProperty.hom_ext _ <| by
    ext X Y
    exact congr((($h).hom.app (mop X)).app Y)⟩
  full := ⟨fun {_ _} τ ↦ ⟨ObjectProperty.homMk
    { app := fun X ↦ τ.hom.app (mop X)
      naturality := fun _ _ f ↦ τ.hom.naturality f.mop }, rfl⟩⟩
  essSurj := ⟨fun B ↦ ⟨⟨mopFunctor M ⋙ B.obj,
    ⟨fun X ↦ B.property.cocontinuousLinear_left (mop X),
      fun Y ↦ (B.property.cocontinuousLinear_right Y).mop_comp⟩⟩, ⟨Iso.refl _⟩⟩⟩

/-- A Deligne–Kelly product of `M` and `N` is one of `M` and `Nᴹᵒᵖ`. -/
theorem IsDeligneKellyProduct.mopRight {B : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k B) :
    IsDeligneKellyProduct k
      (B ⋙ (Functor.whiskeringLeft Nᴹᵒᵖ N P).obj (unmopFunctor N)) where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear :=
    ((CocontinuousBilinearFunctor.mopRight k M N P).obj ⟨B, h.isCocontinuousBilinear⟩).property
  isEquivalence L _ _ _ _ :=
    have := h.isEquivalence L
    have := (CocontinuousBilinearFunctor.mopRight k M N L).asEquivalence.core.isEquivalence_functor
    Functor.isEquivalence_of_iso (Iso.refl ((h.isCocontinuousBilinear.postcomp k L).core ⋙
      (CocontinuousBilinearFunctor.mopRight k M N L).asEquivalence.core.functor))

/-- A Deligne–Kelly product of `M` and `N` is one of `Mᴹᵒᵖ` and `N`. -/
theorem IsDeligneKellyProduct.mopLeft {B : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k B) :
    IsDeligneKellyProduct k (unmopFunctor M ⋙ B) where
  isLocallyPresentable := h.isLocallyPresentable
  isCocontinuousBilinear :=
    ((CocontinuousBilinearFunctor.mopLeft k M N P).obj ⟨B, h.isCocontinuousBilinear⟩).property
  isEquivalence L _ _ _ _ :=
    have := h.isEquivalence L
    have := (CocontinuousBilinearFunctor.mopLeft k M N L).asEquivalence.core.isEquivalence_functor
    Functor.isEquivalence_of_iso (Iso.refl ((h.isCocontinuousBilinear.postcomp k L).core ⋙
      (CocontinuousBilinearFunctor.mopLeft k M N L).asEquivalence.core.functor))

/-- A cocontinuous linear functor into a category is one into its monoidal opposite. -/
lemma IsCocontinuousLinear.comp_mop {F : L ⥤ M} (h : IsCocontinuousLinear k F) :
    IsCocontinuousLinear k (F ⋙ mopFunctor M) := by
  obtain ⟨_, _, _⟩ := h
  have : (mopFunctor M).Additive := { map_add := rfl }
  have : (mopFunctor M).Linear k := { map_smul := fun _ _ ↦ rfl }
  have : PreservesColimitsOfSize.{v, v} (mopFunctor M) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv M).functor)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

variable (k P L) in
/-- Cocontinuous linear functors out of the monoidal opposite, read on the category. -/
def CocontinuousLinearFunctor.mopSource :
    CocontinuousLinearFunctor k Pᴹᵒᵖ L ⥤ CocontinuousLinearFunctor k P L :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft P Pᴹᵒᵖ L).obj (mopFunctor P))
    fun G ↦ G.property.mop_comp

instance : (CocontinuousLinearFunctor.mopSource k P L).IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h ↦ ObjectProperty.hom_ext _ <| by
    ext X
    exact congr(($h).hom.app X.unmop)⟩
  full := ⟨fun {_ _} τ ↦ ⟨ObjectProperty.homMk
    { app := fun X ↦ τ.hom.app X.unmop
      naturality := fun _ _ f ↦ τ.hom.naturality f.unmop }, rfl⟩⟩
  essSurj := ⟨fun G ↦ ⟨⟨unmopFunctor P ⋙ G.obj, G.property.unmop_comp⟩, ⟨Iso.refl _⟩⟩⟩

/-- A Deligne–Kelly product, read in the monoidal opposite of its target, is one. -/
theorem IsDeligneKellyProduct.mopTarget {B : M ⥤ N ⥤ P} (h : IsDeligneKellyProduct k B) :
    IsDeligneKellyProduct k (B ⋙ (Functor.whiskeringRight N P Pᴹᵒᵖ).obj (mopFunctor P)) where
  isLocallyPresentable :=
    have := h.isLocallyPresentable
    (mopEquiv P).isLocallyPresentable
  isCocontinuousBilinear :=
    ⟨fun X ↦ (h.isCocontinuousBilinear.cocontinuousLinear_left X).comp_mop,
      fun Y ↦ (h.isCocontinuousBilinear.cocontinuousLinear_right Y).comp_mop⟩
  isEquivalence L _ _ _ _ :=
    have := h.isEquivalence L
    have := (CocontinuousLinearFunctor.mopSource k P L).asEquivalence.core.isEquivalence_functor
    Functor.isEquivalence_of_iso (Iso.refl
      ((CocontinuousLinearFunctor.mopSource k P L).asEquivalence.core.functor ⋙
        (h.isCocontinuousBilinear.postcomp k L).core))

end Canon
