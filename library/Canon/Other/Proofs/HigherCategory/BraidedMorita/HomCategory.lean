import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The 2-category of centred bimodule categories between two centred tensor categories

For `A`-`B`-central tensor categories `C` and `D`, the finite semisimple `A`-`B`-centred
`C`-`D`-bimodule categories, their compact-preserving centred bimodule functors and the bimodule
transformations form a bicategory, in which composition is that of functors.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

variable {k : Type w} [Field k] {A B : BraidedTensorCat.{w, v, u} k}

/-- An object of the 2-category of morphisms between two central algebras in the Morita
4-category of braided fusion categories: a centred bimodule category which is finite semisimple.


-/
structure FiniteSemisimpleBimodule (C D : CentralAlgebra A B) extends CenteredBimodule C D where
  isFiniteSemisimple : toCenteredBimodule.IsFiniteSemisimple

namespace FiniteSemisimpleBimodule

variable {C D : CentralAlgebra A B}

/-- A compact-preserving centred bimodule functor: a functor of centred bimodules which sends
compact objects to compact objects.

-/
structure Hom (M N : FiniteSemisimpleBimodule C D)
    extends CenteredBimodule.Hom M.toCenteredBimodule N.toCenteredBimodule where
  compactPreserving : IsCompactPreserving functor.toFunctor

/-- The underlying bimodule functor of a compact-preserving centred bimodule functor. -/
abbrev Hom.bimoduleFunctor {M N : FiniteSemisimpleBimodule C D} (S : Hom M N) :
    BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier :=
  S.toHom.functor

end FiniteSemisimpleBimodule

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- Composites of centred bimodule functors are centred. -/
theorem BimoduleFunctor.IsCentered.comp {k : Type w} [CommRing k]
    {E : Type u} [Category.{v} E] [MonoidalCategory E]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    {F : E ⥤ DrinfeldCenter C} [F.Monoidal] {G : E ⥤ DrinfeldCenter D} [G.Monoidal]
    {M N L : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory k C D M] [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
    [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
    [MonoidalRightAction D L] [BimoduleCategory k C D L]
    {S : BimoduleFunctor k C D M N} {T : BimoduleFunctor k C D N L}
    {η : CenteredStructure k F G M} {η' : CenteredStructure k F G N}
    {η'' : CenteredStructure k F G L}
    (hS : S.IsCentered η η') (hT : T.IsCentered η' η'') : (S.comp T).IsCentered η η'' :=
  fun a m ↦ by
    change (μₗ T.toFunctor _ _ ≫ T.toFunctor.map (μₗ S.toFunctor _ _)) ≫
      T.toFunctor.map (S.toFunctor.map _) = _ ≫ μᵣ T.toFunctor _ _ ≫
        T.toFunctor.map (μᵣ S.toFunctor _ _)
    rw [Category.assoc, ← T.toFunctor.map_comp, hS a m, T.toFunctor.map_comp,
      reassoc_of% hT a (S.toFunctor.obj m)]
    rfl

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- The identity bimodule functor is centred. -/
theorem BimoduleFunctor.IsCentered.id {k : Type w} [CommRing k]
    {E : Type u} [Category.{v} E] [MonoidalCategory E]
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    {F : E ⥤ DrinfeldCenter C} [F.Monoidal] {G : E ⥤ DrinfeldCenter D} [G.Monoidal]
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory k C D M] (η : CenteredStructure k F G M) :
    (BimoduleFunctor.id k C D M).IsCentered η η := fun a m ↦ by
  change 𝟙 _ ≫ (η.iso a m).hom = (η.iso a m).hom ≫ 𝟙 _
  simp

namespace BimoduleFunctor

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M N L : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M] [Category.{v} N] [Preadditive N]
  [Linear k N] [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  [MonoidalRightAction D L] [BimoduleCategory k C D L]

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- Whiskering a bimodule transformation with a bimodule functor on the left. -/
def whiskerLeft (S : BimoduleFunctor k C D M N) {T T' : BimoduleFunctor k C D N L}
    (φ : T ⟶ T') : S.comp T ⟶ S.comp T' where
  toNatTrans := Functor.whiskerLeft S.toFunctor φ.toNatTrans
  left_comm c m := by
    change (μₗ T.toFunctor c _ ≫ T.toFunctor.map (μₗ S.toFunctor c m)) ≫ φ.toNatTrans.app _ =
      _ ⊴ₗ φ.toNatTrans.app _ ≫ μₗ T'.toFunctor c _ ≫ T'.toFunctor.map (μₗ S.toFunctor c m)
    rw [Category.assoc, φ.toNatTrans.naturality, reassoc_of% φ.left_comm]
  right_comm m d := by
    change (μᵣ T.toFunctor _ d ≫ T.toFunctor.map (μᵣ S.toFunctor m d)) ≫ φ.toNatTrans.app _ =
      φ.toNatTrans.app _ ⊵ᵣ _ ≫ μᵣ T'.toFunctor _ d ≫ T'.toFunctor.map (μᵣ S.toFunctor m d)
    rw [Category.assoc, φ.toNatTrans.naturality, reassoc_of% φ.right_comm]

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- Whiskering a bimodule transformation with a bimodule functor on the right. -/
def whiskerRight {S S' : BimoduleFunctor k C D M N} (φ : S ⟶ S')
    (T : BimoduleFunctor k C D N L) : S.comp T ⟶ S'.comp T where
  toNatTrans := Functor.whiskerRight φ.toNatTrans T.toFunctor
  left_comm c m := by
    change (μₗ T.toFunctor c _ ≫ T.toFunctor.map _) ≫ T.toFunctor.map (φ.toNatTrans.app _) =
      c ⊴ₗ T.toFunctor.map (φ.toNatTrans.app m) ≫ μₗ T.toFunctor c _ ≫ T.toFunctor.map _
    rw [Category.assoc, ← Functor.map_comp, φ.left_comm, Functor.map_comp,
      μₗ_naturality_right_assoc]
  right_comm m d := by
    change (μᵣ T.toFunctor _ d ≫ T.toFunctor.map _) ≫ T.toFunctor.map (φ.toNatTrans.app _) =
      T.toFunctor.map (φ.toNatTrans.app m) ⊵ᵣ d ≫ μᵣ T.toFunctor _ d ≫ T.toFunctor.map _
    rw [Category.assoc, ← Functor.map_comp, φ.right_comm, Functor.map_comp,
      μᵣ_naturality_left_assoc]

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- A natural isomorphism of underlying functors compatible with the comparisons is an isomorphism
of bimodule functors. -/
@[simps! hom_toNatTrans inv_toNatTrans]
def isoMk {S T : BimoduleFunctor k C D M N} (e : S.toFunctor ≅ T.toFunctor)
    (hl : ∀ (c : C) (m : M), μₗ S.toFunctor c m ≫ e.hom.app _ =
      c ⊴ₗ e.hom.app m ≫ μₗ T.toFunctor c m)
    (hr : ∀ (m : M) (d : D), μᵣ S.toFunctor m d ≫ e.hom.app _ =
      e.hom.app m ⊵ᵣ d ≫ μᵣ T.toFunctor m d) : S ≅ T where
  hom := ⟨e.hom, hl, hr⟩
  inv := ⟨e.inv, fun c m ↦ by
      rw [← cancel_mono (e.hom.app (c ⊙ₗ m))]
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, hl]
      rw [← MonoidalLeftAction.actionHomRight_comp_assoc]
      simp,
    fun m d ↦ by
      rw [← cancel_mono (e.hom.app (m ⊙ᵣ d))]
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, hr]
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc]
      simp⟩
  hom_inv_id := BimoduleTransformation.ext e.hom_inv_id
  inv_hom_id := BimoduleTransformation.ext e.inv_hom_id

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- The associator of bimodule functors, the identity on objects. -/
def associator {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]
    [MonoidalRightAction D P] [BimoduleCategory k C D P] (S : BimoduleFunctor k C D M N)
    (T : BimoduleFunctor k C D N L) (U : BimoduleFunctor k C D L P) :
    (S.comp T).comp U ≅ S.comp (T.comp U) :=
  isoMk (Functor.associator S.toFunctor T.toFunctor U.toFunctor)
    (fun c m ↦ by
      change (μₗ U.toFunctor _ _ ≫ U.toFunctor.map
          (μₗ T.toFunctor _ _ ≫ T.toFunctor.map _)) ≫ 𝟙 _ =
        c ⊴ₗ 𝟙 _ ≫ (μₗ U.toFunctor _ _ ≫ U.toFunctor.map (μₗ T.toFunctor _ _)) ≫
          U.toFunctor.map (T.toFunctor.map _)
      simp)
    (fun m d ↦ by
      change (μᵣ U.toFunctor _ _ ≫ U.toFunctor.map
          (μᵣ T.toFunctor _ _ ≫ T.toFunctor.map _)) ≫ 𝟙 _ =
        (𝟙 _) ⊵ᵣ d ≫ (μᵣ U.toFunctor _ _ ≫ U.toFunctor.map (μᵣ T.toFunctor _ _)) ≫
          U.toFunctor.map (T.toFunctor.map _)
      simp)

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- The left unitor of bimodule functors, the identity on objects. -/
def leftUnitor (S : BimoduleFunctor k C D M N) : (BimoduleFunctor.id k C D M).comp S ≅ S :=
  isoMk (Functor.leftUnitor S.toFunctor)
    (fun c m ↦ by
      change (μₗ S.toFunctor _ _ ≫ S.toFunctor.map (𝟙 _)) ≫ 𝟙 _ =
        c ⊴ₗ 𝟙 _ ≫ μₗ S.toFunctor c m
      simp)
    (fun m d ↦ by
      change (μᵣ S.toFunctor _ _ ≫ S.toFunctor.map (𝟙 _)) ≫ 𝟙 _ =
        (𝟙 _) ⊵ᵣ d ≫ μᵣ S.toFunctor m d
      simp)

open Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- The right unitor of bimodule functors, the identity on objects. -/
def rightUnitor (S : BimoduleFunctor k C D M N) : S.comp (BimoduleFunctor.id k C D N) ≅ S :=
  isoMk (Functor.rightUnitor S.toFunctor)
    (fun c m ↦ by
      change (𝟙 _ ≫ μₗ S.toFunctor c m) ≫ 𝟙 _ = c ⊴ₗ 𝟙 _ ≫ μₗ S.toFunctor c m
      simp)
    (fun m d ↦ by
      change (𝟙 _ ≫ μᵣ S.toFunctor m d) ≫ 𝟙 _ = (𝟙 _) ⊵ᵣ d ≫ μᵣ S.toFunctor m d
      simp)

end BimoduleFunctor

namespace FiniteSemisimpleBimodule

variable {C D : CentralAlgebra A B}

instance : CategoryStruct.{max u v} (FiniteSemisimpleBimodule C D) where
  Hom := Hom
  id M :=
    { functor := BimoduleFunctor.id k C.carrier D.carrier M.carrier
      preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 M.carrier))
      compactPreserving := fun _ h ↦ h
      centered_left := BimoduleFunctor.IsCentered.id M.centeredLeft
      centered_right := BimoduleFunctor.IsCentered.id M.centeredRight }
  comp {M N L} S T :=
    { functor := S.functor.comp T.functor
      preservesColimits := by
        have := S.preservesColimits; have := T.preservesColimits
        rw [BimoduleFunctor.comp_toFunctor]
        infer_instance
      compactPreserving := fun X h ↦ T.compactPreserving _ (S.compactPreserving X h)
      centered_left := S.centered_left.comp T.centered_left
      centered_right := S.centered_right.comp T.centered_right }

/-- The 2-morphisms are the bimodule transformations of the underlying bimodule functors. -/
instance homCategory (M N : FiniteSemisimpleBimodule C D) : Category (M ⟶ N) where
  Hom S T := Hom.bimoduleFunctor S ⟶ Hom.bimoduleFunctor T
  id S := 𝟙 (Hom.bimoduleFunctor S)
  comp φ ψ := φ ≫ ψ

@[ext]
theorem hom₂_ext {M N : FiniteSemisimpleBimodule C D} {S T : M ⟶ N} {φ ψ : S ⟶ T}
    (h : ∀ X, φ.toNatTrans.app X = ψ.toNatTrans.app X) : φ = ψ :=
  BimoduleTransformation.ext (NatTrans.ext (funext h))

/-- Finite semisimple centred bimodule categories, compact-preserving centred bimodule functors
and bimodule transformations form a bicategory, the 2-category of morphisms between two central
tensor categories in the Morita 4-category of braided fusion categories.


-/
instance bicategory : Bicategory.{max u v, max u v} (FiniteSemisimpleBimodule C D) where
  homCategory M N := homCategory M N
  whiskerLeft S _ _ φ := BimoduleFunctor.whiskerLeft (Hom.bimoduleFunctor S) φ
  whiskerRight φ T := BimoduleFunctor.whiskerRight φ (Hom.bimoduleFunctor T)
  associator S T U :=
    let e := BimoduleFunctor.associator (Hom.bimoduleFunctor S) (Hom.bimoduleFunctor T)
      (Hom.bimoduleFunctor U)
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  leftUnitor S :=
    let e := BimoduleFunctor.leftUnitor (Hom.bimoduleFunctor S)
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  rightUnitor S :=
    let e := BimoduleFunctor.rightUnitor (Hom.bimoduleFunctor S)
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  whiskerLeft_id _ _ := BimoduleTransformation.ext <| NatTrans.ext <| funext fun _ ↦ rfl
  whiskerLeft_comp _ _ _ _ _ _ := BimoduleTransformation.ext <| NatTrans.ext <| funext fun _ ↦ rfl
  id_whiskerLeft η := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  comp_whiskerLeft _ _ _ _ η := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  id_whiskerRight _ T := BimoduleTransformation.ext <| NatTrans.ext <| funext fun _ ↦
    (Hom.bimoduleFunctor T).toFunctor.map_id _
  comp_whiskerRight _ _ T := BimoduleTransformation.ext <| NatTrans.ext <| funext fun _ ↦
    (Hom.bimoduleFunctor T).toFunctor.map_comp _ _
  whiskerRight_id η := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_comp η T U := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_assoc _ _ _ _ _ := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_exchange η θ := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦
    (θ.toNatTrans.naturality (η.toNatTrans.app X)).symm
  pentagon _ _ _ T := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦ by
    change (Hom.bimoduleFunctor T).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  triangle _ T := BimoduleTransformation.ext <| NatTrans.ext <| funext fun X ↦ by
    change 𝟙 _ ≫ 𝟙 _ = (Hom.bimoduleFunctor T).toFunctor.map (𝟙 _)
    simp

end FiniteSemisimpleBimodule

end Canon
