import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.CenteredBimodule

/-!
# Functors into and out of identity bimodules under reversal

A centred functor from the identity bimodule of an opposite central algebra into a reversed
bimodule is one from the identity bimodule into the bimodule, and likewise for functors into
identity bimodules.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition 3.15.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace Canon

universe w v u

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear
  MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction BimoduleCategory.regular

/-- Compatibility with middle isomorphisms read backwards. -/
theorem middle_flip {X : Type*} [Category X] {s t a b c d : X} {e : s ≅ t} {e' : a ≅ b}
    {p : s ⟶ c} {q : c ⟶ a} {r : t ⟶ d} {r' : d ⟶ b}
    (h : r ≫ r' ≫ e'.inv = e.inv ≫ p ≫ q) : p ≫ q ≫ e'.hom = e.hom ≫ r ≫ r' := by
  have h' := (Iso.eq_inv_comp e).1 h
  rw [← reassoc_of% h']
  simp

/-- Compatibility with centred structures read backwards. -/
theorem centered_flip {X : Type*} [Category X] {s t a b : X} {e : s ≅ t} {g : a ≅ b}
    {l : s ⟶ a} {r : t ⟶ b} (h : r ≫ g.inv = e.inv ≫ l) : l ≫ g.hom = e.hom ≫ r := by
  rw [← (Iso.eq_inv_comp e).1 h]
  simp

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction BimoduleCategory.mop

namespace BimoduleFunctor

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ X : Cᴹᵒᵖ, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesFiniteColimits (tensorRight X)]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction C P] [BimoduleCategory k C C P]

/-- A functor out of the regular bimodule of the opposite into a reversed bimodule, as one out of
the regular bimodule. -/
def ofOppositeUnit (G : BimoduleFunctor k Cᴹᵒᵖ Cᴹᵒᵖ Cᴹᵒᵖ P) : BimoduleFunctor k C C C P where
  toFunctor := mopFunctor C ⋙ G.toFunctor
  rightExactLinear := (isRightExactLinear_mopFunctor C).comp G.rightExactLinear
  leftLinear :=
    { μₗ := fun c m ↦ μᵣ G.toFunctor (MonoidalOpposite.mop m) (MonoidalOpposite.mop c)
      δₗ := fun c m ↦ δᵣ G.toFunctor (MonoidalOpposite.mop m) (MonoidalOpposite.mop c)
      μₗ_naturality_left := fun f m ↦ μᵣ_naturality_right G.toFunctor (MonoidalOpposite.mop m) f.mop
      μₗ_naturality_right := fun c _ _ f ↦
        μᵣ_naturality_left G.toFunctor f.mop (MonoidalOpposite.mop c)
      μₗ_associativity := fun c c' m ↦
        μᵣ_associativity G.toFunctor (MonoidalOpposite.mop m) (MonoidalOpposite.mop c')
            (MonoidalOpposite.mop c)
      μₗ_unitality := fun m ↦ μᵣ_unitality (C := Cᴹᵒᵖ) G.toFunctor (MonoidalOpposite.mop m)
      δₗ_naturality_left := fun f m ↦ δᵣ_naturality_right G.toFunctor (MonoidalOpposite.mop m) f.mop
      δₗ_naturality_right := fun c _ _ f ↦
        δᵣ_naturality_left G.toFunctor f.mop (MonoidalOpposite.mop c)
      δₗ_associativity := fun c c' m ↦
        δᵣ_associativity G.toFunctor (MonoidalOpposite.mop m) (MonoidalOpposite.mop c')
            (MonoidalOpposite.mop c)
      δₗ_unitality_inv := fun m ↦ δᵣ_unitality_inv (C := Cᴹᵒᵖ) G.toFunctor (MonoidalOpposite.mop m)
      μₗ_comp_δₗ := fun c m ↦
        Functor.RightLinear.μᵣ_comp_δᵣ (F := G.toFunctor) (MonoidalOpposite.mop m)
            (MonoidalOpposite.mop c)
      δₗ_comp_μₗ := fun c m ↦
        Functor.RightLinear.δᵣ_comp_μᵣ (F := G.toFunctor) (MonoidalOpposite.mop m)
            (MonoidalOpposite.mop c) }
  rightLinear :=
    { μᵣ := fun m c ↦ μₗ G.toFunctor (MonoidalOpposite.mop c) (MonoidalOpposite.mop m)
      δᵣ := fun m c ↦ δₗ G.toFunctor (MonoidalOpposite.mop c) (MonoidalOpposite.mop m)
      μᵣ_naturality_left := fun f c ↦
        μₗ_naturality_right G.toFunctor (MonoidalOpposite.mop c) f.mop
      μᵣ_naturality_right := fun m _ _ f ↦
        μₗ_naturality_left G.toFunctor f.mop (MonoidalOpposite.mop m)
      μᵣ_associativity := fun m c c' ↦
        μₗ_associativity G.toFunctor (MonoidalOpposite.mop c') (MonoidalOpposite.mop c)
            (MonoidalOpposite.mop m)
      μᵣ_unitality := fun m ↦ μₗ_unitality (C := Cᴹᵒᵖ) G.toFunctor (MonoidalOpposite.mop m)
      δᵣ_naturality_left := fun f c ↦
        δₗ_naturality_right G.toFunctor (MonoidalOpposite.mop c) f.mop
      δᵣ_naturality_right := fun m _ _ f ↦
        δₗ_naturality_left G.toFunctor f.mop (MonoidalOpposite.mop m)
      δᵣ_associativity := fun m c c' ↦
        δₗ_associativity G.toFunctor (MonoidalOpposite.mop c') (MonoidalOpposite.mop c)
            (MonoidalOpposite.mop m)
      δᵣ_unitality_inv := fun m ↦ δₗ_unitality_inv (C := Cᴹᵒᵖ) G.toFunctor (MonoidalOpposite.mop m)
      μᵣ_comp_δᵣ := fun m c ↦
        Functor.LeftLinear.μₗ_comp_δₗ (F := G.toFunctor) (MonoidalOpposite.mop c)
            (MonoidalOpposite.mop m)
      δᵣ_comp_μᵣ := fun m c ↦
        Functor.LeftLinear.δₗ_comp_μₗ (F := G.toFunctor) (MonoidalOpposite.mop c)
            (MonoidalOpposite.mop m) }
  μ_middle := fun c m d ↦
    middle_flip (e := BimoduleCategory.middle k c (G.toFunctor.obj (MonoidalOpposite.mop m)) d)
      (e' := G.toFunctor.mapIso ((α_ c m d).mop))
      (G.μ_middle (MonoidalOpposite.mop d) (MonoidalOpposite.mop m) (MonoidalOpposite.mop c))

/-- A functor from a reversed bimodule into the regular bimodule of the opposite, as one into the
regular bimodule. -/
def ofOppositeCounit (G : BimoduleFunctor k Cᴹᵒᵖ Cᴹᵒᵖ P Cᴹᵒᵖ) : BimoduleFunctor k C C P C where
  toFunctor := G.toFunctor ⋙ unmopFunctor C
  rightExactLinear :=
    G.rightExactLinear.comp (isRightExactLinear_unmopFunctor C)
  leftLinear :=
    { μₗ := fun c q ↦ (μᵣ G.toFunctor q (MonoidalOpposite.mop c)).unmop
      δₗ := fun c q ↦ (δᵣ G.toFunctor q (MonoidalOpposite.mop c)).unmop
      μₗ_naturality_left := fun f q ↦
        congrArg Quiver.Hom.unmop (μᵣ_naturality_right G.toFunctor q f.mop)
      μₗ_naturality_right := fun c _ _ f ↦
        congrArg Quiver.Hom.unmop (μᵣ_naturality_left G.toFunctor f (MonoidalOpposite.mop c))
      μₗ_associativity := fun c c' q ↦
        congrArg Quiver.Hom.unmop (μᵣ_associativity G.toFunctor q (MonoidalOpposite.mop c')
            (MonoidalOpposite.mop c))
      μₗ_unitality := fun q ↦
        congrArg Quiver.Hom.unmop (μᵣ_unitality (C := Cᴹᵒᵖ) G.toFunctor q)
      δₗ_naturality_left := fun f q ↦
        congrArg Quiver.Hom.unmop (δᵣ_naturality_right G.toFunctor q f.mop)
      δₗ_naturality_right := fun c _ _ f ↦
        congrArg Quiver.Hom.unmop (δᵣ_naturality_left G.toFunctor f (MonoidalOpposite.mop c))
      δₗ_associativity := fun c c' q ↦
        congrArg Quiver.Hom.unmop (δᵣ_associativity G.toFunctor q (MonoidalOpposite.mop c')
            (MonoidalOpposite.mop c))
      δₗ_unitality_inv := fun q ↦
        congrArg Quiver.Hom.unmop (δᵣ_unitality_inv (C := Cᴹᵒᵖ) G.toFunctor q)
      μₗ_comp_δₗ := fun c q ↦ congrArg Quiver.Hom.unmop
        (Functor.RightLinear.μᵣ_comp_δᵣ (F := G.toFunctor) q (MonoidalOpposite.mop c))
      δₗ_comp_μₗ := fun c q ↦ congrArg Quiver.Hom.unmop
        (Functor.RightLinear.δᵣ_comp_μᵣ (F := G.toFunctor) q (MonoidalOpposite.mop c)) }
  rightLinear :=
    { μᵣ := fun q c ↦ (μₗ G.toFunctor (MonoidalOpposite.mop c) q).unmop
      δᵣ := fun q c ↦ (δₗ G.toFunctor (MonoidalOpposite.mop c) q).unmop
      μᵣ_naturality_left := fun f c ↦
        congrArg Quiver.Hom.unmop (μₗ_naturality_right G.toFunctor (MonoidalOpposite.mop c) f)
      μᵣ_naturality_right := fun q _ _ f ↦
        congrArg Quiver.Hom.unmop (μₗ_naturality_left G.toFunctor f.mop q)
      μᵣ_associativity := fun q c c' ↦
        congrArg Quiver.Hom.unmop (μₗ_associativity G.toFunctor (MonoidalOpposite.mop c')
            (MonoidalOpposite.mop c) q)
      μᵣ_unitality := fun q ↦
        congrArg Quiver.Hom.unmop (μₗ_unitality (C := Cᴹᵒᵖ) G.toFunctor q)
      δᵣ_naturality_left := fun f c ↦
        congrArg Quiver.Hom.unmop (δₗ_naturality_right G.toFunctor (MonoidalOpposite.mop c) f)
      δᵣ_naturality_right := fun q _ _ f ↦
        congrArg Quiver.Hom.unmop (δₗ_naturality_left G.toFunctor f.mop q)
      δᵣ_associativity := fun q c c' ↦
        congrArg Quiver.Hom.unmop (δₗ_associativity G.toFunctor (MonoidalOpposite.mop c')
            (MonoidalOpposite.mop c) q)
      δᵣ_unitality_inv := fun q ↦
        congrArg Quiver.Hom.unmop (δₗ_unitality_inv (C := Cᴹᵒᵖ) G.toFunctor q)
      μᵣ_comp_δᵣ := fun q c ↦ congrArg Quiver.Hom.unmop
        (Functor.LeftLinear.μₗ_comp_δₗ (F := G.toFunctor) (MonoidalOpposite.mop c) q)
      δᵣ_comp_μᵣ := fun q c ↦ congrArg Quiver.Hom.unmop
        (Functor.LeftLinear.δₗ_comp_μₗ (F := G.toFunctor) (MonoidalOpposite.mop c) q) }
  μ_middle := fun c q d ↦
    middle_flip (e := α_ c (G.toFunctor.obj q).unmop d)
      (e' := (unmopFunctor C).mapIso
        (G.toFunctor.mapIso (BimoduleCategory.middle k c q d)))
      (congrArg Quiver.Hom.unmop (G.μ_middle (MonoidalOpposite.mop d) q (MonoidalOpposite.mop c)))

end BimoduleFunctor

namespace CenteredBimodule.Hom

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} {C : CentralAlgebra A B}
  {P : CenteredBimodule C C}

/-- A functor out of the identity of the opposite into a reversed bimodule, as one out of the
identity. -/
noncomputable def ofOppositeUnit (G : Hom C.mop.identityBimodule P.mop) :
    Hom C.identityBimodule P where
  functor :=
    haveI : ∀ X : C.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorLeft X) :=
      C.toTensorCat.mop.preservesFiniteColimits_tensorLeft
    haveI : ∀ X : C.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorRight X) :=
      C.toTensorCat.mop.preservesFiniteColimits_tensorRight
    BimoduleFunctor.ofOppositeUnit (C := C.carrier) G.functor
  preservesColimits :=
    @comp_preservesColimits _ _ _ _ _ _ (mopFunctor C.carrier) G.functor.toFunctor
      (inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv C.carrier).functor))
      G.preservesColimits
  centered_left a m := centered_flip
    (e := P.centeredLeft.iso a (G.functor.toFunctor.obj (MonoidalOpposite.mop m)))
    (g := G.functor.toFunctor.mapIso ((C.central.left.obj a).2.β m).mop)
    (G.centered_right a (MonoidalOpposite.mop m))
  centered_right a m := centered_flip
    (e := P.centeredRight.iso a (G.functor.toFunctor.obj (MonoidalOpposite.mop m)))
    (g := G.functor.toFunctor.mapIso ((C.central.right.obj a).2.β m).mop)
    (G.centered_left a (MonoidalOpposite.mop m))

/-- A functor from a reversed bimodule into the identity of the opposite, as one into the
identity. -/
noncomputable def ofOppositeCounit (G : Hom P.mop C.mop.identityBimodule) :
    Hom P C.identityBimodule where
  functor :=
    haveI : ∀ X : C.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorLeft X) :=
      C.toTensorCat.mop.preservesFiniteColimits_tensorLeft
    haveI : ∀ X : C.carrierᴹᵒᵖ, PreservesFiniteColimits (tensorRight X) :=
      C.toTensorCat.mop.preservesFiniteColimits_tensorRight
    BimoduleFunctor.ofOppositeCounit (C := C.carrier) G.functor
  preservesColimits :=
    @comp_preservesColimits _ _ _ _ _ _ G.functor.toFunctor (unmopFunctor C.carrier)
      G.preservesColimits
      (inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv C.carrier).inverse))
  centered_left a q := centered_flip
    (e := (C.central.left.obj a).2.β (G.functor.toFunctor.obj q).unmop)
    (g := (unmopFunctor C.carrier).mapIso
      (G.functor.toFunctor.mapIso (P.centeredLeft.iso a q)))
    (congrArg Quiver.Hom.unmop (G.centered_right a q))
  centered_right a q := centered_flip
    (e := (C.central.right.obj a).2.β (G.functor.toFunctor.obj q).unmop)
    (g := (unmopFunctor C.carrier).mapIso
      (G.functor.toFunctor.mapIso (P.centeredRight.iso a q)))
    (congrArg Quiver.Hom.unmop (G.centered_left a q))

end CenteredBimodule.Hom

end Canon
