/-
Realisations transported along equivalences of module categories.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreRealization
import Canon.Lemmas.TensorCat.ModuleEndEquivalence

/-!
# Realisations along equivalences of module categories

An equivalence `E` of module categories `N ≌ M` over `A` carries the action of a central object
on `M` to its action on `N`, compatibly with the half-braidings.

* `TensorCat.ModuleEquivalence.centreActIso`: the comparison of the two actions of the centre;
* `TensorCat.ModuleEquivalence.intertwines_centreActIso`: it respects the half-braidings;
* `TensorCat.KongZheng.Realization.conj`: a realisation on `M` gives one on `N`.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
open Functor.LeftLinear

noncomputable section

namespace TensorCat

/-- A module functor commutes with the exchange by a half-braiding. -/
theorem map_centerAction_inv_comp_δₗ {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C N]
    {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]
    (F : N ⥤ M) [F.LeftLinear C] (Z : Center C) (c : C) (x : N) :
    F.map (centerAction Z c x).inv ≫ δₗ F c (Z.1 ⊙ₗ x) ≫ c ⊴ₗ δₗ F Z.1 x =
      δₗ F Z.1 (c ⊙ₗ x) ≫ Z.1 ⊴ₗ δₗ F c x ≫ (centerAction Z c (F.obj x)).inv := by
  simp only [centerAction_inv, Functor.map_comp, Category.assoc]
  rw [← δₗ_associativity, δₗ_naturality_left_assoc, ← reassoc_of% δₗ_associativity_inv]

namespace ModuleEquivalence

open KongZheng (centreAct centreObj Intertwines exchangeImage)
open DrinfeldCenter (forget halfBraiding)
open ModFunctor (toCenter)

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  [ActionLinear k A N] [∀ a : A, PreservesFiniteColimits (actionLeft N a)]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M] [∀ a : A, PreservesFiniteColimits (actionLeft M a)]
  (E : ModuleEquivalence k A N M)

/-- The component at `x` of the comparison of the two actions of a central object. -/
def centreActHom (Z : Center A) (x : N) :
    Z.1 ⊙ₗ x ⟶ E.equiv.inverse.obj (Z.1 ⊙ₗ E.equiv.functor.obj x) :=
  E.equiv.unit.app (Z.1 ⊙ₗ x) ≫ E.equiv.inverse.map (δₗ E.equiv.functor Z.1 x)

omit [Preadditive A] [Linear k A] [ActionLinear k A N]
  [∀ a : A, PreservesFiniteColimits (actionLeft N a)] [ActionLinear k A M]
  [∀ a : A, PreservesFiniteColimits (actionLeft M a)] in
/-- The functor of the equivalence straightens the comparison. -/
@[reassoc]
theorem map_centreActHom_counit (Z : Center A) (x : N) :
    E.equiv.functor.map (E.centreActHom Z x) ≫ E.equiv.counit.app _ =
      δₗ E.equiv.functor Z.1 x := by
  simp [centreActHom]

/-- The action of a central object, compared with the conjugate of its action. -/
def centreActObjIso (Z : Center A) : centerObj k N Z ≅ E.conjObj (centerObj k M Z) :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun x => E.equiv.unitIso.app (Z.1 ⊙ₗ x) ≪≫
      E.equiv.inverse.mapIso (Functor.LeftLinear.μₗIso E.equiv.functor Z.1 x).symm)
    (fun {x y} g => by
      change Z.1 ⊴ₗ g ≫ E.centreActHom Z y =
        E.centreActHom Z x ≫ E.equiv.inverse.map (Z.1 ⊴ₗ E.equiv.functor.map g)
      simp only [centreActHom, Category.assoc, ← Functor.map_comp]
      rw [← δₗ_naturality_right, Functor.map_comp]
      exact (E.equiv.unit.naturality_assoc (Z.1 ⊴ₗ g) _)))
    (fun c x => by
      change (centerAction Z c x).inv ≫ c ⊴ₗ E.centreActHom Z x =
        E.centreActHom Z (c ⊙ₗ x) ≫ E.equiv.inverse.map (Z.1 ⊴ₗ δₗ E.equiv.functor c x) ≫
          E.equiv.inverse.map (centerAction Z c (E.equiv.functor.obj x)).inv ≫
            δₗ E.equiv.inverse c (Z.1 ⊙ₗ E.equiv.functor.obj x)
      have hu := E.equiv.unit.naturality (centerAction Z c x).inv
      simp only [Functor.id_map, Functor.comp_map] at hu
      rw [centreActHom, centreActHom, actionHomRight_comp, ← E.unit_comm]
      simp only [Category.assoc]
      rw [reassoc_of% hu, ← δₗ_naturality_right]
      simp only [← Functor.map_comp_assoc]
      erw [map_centerAction_inv_comp_δₗ E.equiv.functor Z c x])

/-- **The actions of the centre on equivalent module categories agree.** -/
def centreActIso : centreAct k A N ≅ centreAct k A M ⋙ E.conjMop :=
  NatIso.ofComponents (fun Z => (E.centreActObjIso (toCenter Z)).mop) fun {Z Z'} f =>
    Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun x => by
      change (forget A).map f ⊵ₗ x ≫ E.centreActHom (toCenter Z') x =
        E.centreActHom (toCenter Z) x ≫
          E.equiv.inverse.map ((forget A).map f ⊵ₗ E.equiv.functor.obj x)
      have h := congrArg E.equiv.inverse.map
        (δₗ_naturality_left E.equiv.functor ((forget A).map f) x)
      rw [Functor.map_comp, Functor.map_comp] at h
      simp only [centreActHom, Category.assoc]
      erw [← h]
      exact E.equiv.unit.naturality_assoc ((forget A).map f ⊵ₗ x) _)

/-- The comparison of the actions is monoidal. -/
theorem isMonoidal_centreActIso : NatTrans.IsMonoidal E.centreActIso.hom where
  unit := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun x => by
    simp only [Functor.LaxMonoidal.comp_ε]
    change (ModuleEnd.natTrans (ε (centreAct k A N)).unmop).app x ≫
        E.centreActHom (toCenter (𝟙_ _)) x =
      E.equiv.unit.app x ≫ E.equiv.inverse.map
        ((ModuleEnd.natTrans (ε (centreAct k A M)).unmop).app (E.equiv.functor.obj x))
    erw [DoubleCentralizer.natTrans_ε_toModuleEndMop_app,
      DoubleCentralizer.natTrans_ε_toModuleEndMop_app]
    have hu := E.equiv.unit.naturality (λₗ[A] x).inv
    simp only [Functor.id_map, Functor.comp_map] at hu
    change (λₗ[A] x).inv ≫ E.equiv.unit.app _ ≫
      E.equiv.inverse.map (δₗ E.equiv.functor (𝟙_ A) x) = _
    rw [reassoc_of% hu, ← Functor.map_comp]
    rw [← δₗ_unitality_inv E.equiv.functor x]
    rfl)
  tensor Z Z' := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun x => by
    simp only [Functor.LaxMonoidal.comp_μ]
    let a := (forget A).obj Z'
    let b := (forget A).obj Z
    let F := E.equiv.functor
    let K := E.equiv.inverse
    let β := (halfBraiding Z' b).hom
    change ((αₗ a b x).inv ≫ β ⊵ₗ x) ≫ E.centreActHom (toCenter (Z ⊗ Z')) x =
      (E.centreActHom (toCenter Z') (b ⊙ₗ x) ≫
          K.map (a ⊴ₗ F.map (E.centreActHom (toCenter Z) x))) ≫
        K.map (a ⊴ₗ E.equiv.counit.app (b ⊙ₗ F.obj x)) ≫
          K.map ((αₗ a b (F.obj x)).inv ≫ β ⊵ₗ F.obj x)
    have hc : K.map (a ⊴ₗ F.map (E.centreActHom (toCenter Z) x)) ≫
        K.map (a ⊴ₗ E.equiv.counit.app (b ⊙ₗ F.obj x)) = K.map (a ⊴ₗ δₗ F b x) :=
      (K.map_comp _ _).symm.trans (congrArg K.map ((actionHomRight_comp a _ _).symm.trans
        (congrArg (a ⊴ₗ ·) (E.map_centreActHom_counit (toCenter Z) x))))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc))).trans rfl)).symm
    change ((αₗ a b x).inv ≫ β ⊵ₗ x) ≫ E.equiv.unit.app _ ≫
        K.map (δₗ F ((forget A).obj (Z ⊗ Z')) x) =
      (E.equiv.unit.app _ ≫ K.map (δₗ F a (b ⊙ₗ x))) ≫
        K.map (a ⊴ₗ δₗ F b x) ≫ K.map ((αₗ a b (F.obj x)).inv ≫ β ⊵ₗ F.obj x)
    have h1 := E.equiv.unit.naturality ((αₗ a b x).inv ≫ β ⊵ₗ x)
    simp only [Functor.id_map, Functor.comp_map] at h1
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
    simp only [Category.assoc, ← Functor.map_comp]
    refine congrArg (_ ≫ ·) ((K.map_comp _ _).symm.trans (congrArg K.map ?_))
    refine ((congrArg (· ≫ _) (F.map_comp _ _)).trans (Category.assoc _ _ _)).trans
      ((congrArg (F.map (αₗ a b x).inv ≫ ·) (δₗ_naturality_left F β x)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ β ⊵ₗ F.obj x) (δₗ_associativity_inv F a b x).symm).trans ?_)
    simp only [Category.assoc])

/-- **The comparison respects the half-braidings.** -/
theorem intertwines_centreActIso (Z : DrinfeldCenter A) (G : (ModuleEnd k A M)ᴹᵒᵖ) :
    Intertwines (E.centreActIso.hom.app Z) (𝟙 (E.conjMop.obj G))
      (halfBraiding (centreObj k Z) (E.conjMop.obj G)).hom
      (exchangeImage E.conjMop (halfBraiding (centreObj k Z) G).hom) := by
  refine (KongZheng.intertwines_exchangeImage_right _ _ _).2
    (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun x => ?_))
  let a := (forget A).obj Z
  let F := E.equiv.functor
  let K := E.equiv.inverse
  let y := G.unmop.toFunctor.obj (F.obj x)
  change K.map (G.unmop.toFunctor.map (F.map (E.centreActHom (toCenter Z) x))) ≫
      K.map (G.unmop.toFunctor.map (E.equiv.counit.app (a ⊙ₗ F.obj x))) ≫
        K.map (δₗ G.unmop.toFunctor a (F.obj x)) =
    (K.map (G.unmop.toFunctor.map (δₗ F a x)) ≫ K.map (δₗ G.unmop.toFunctor a (F.obj x)) ≫
        δₗ K a y) ≫ E.centreActHom (toCenter Z) (K.obj y) ≫ K.map (a ⊴ₗ E.equiv.counit.app y)
  have hc : K.map (G.unmop.toFunctor.map (F.map (E.centreActHom (toCenter Z) x))) ≫
      K.map (G.unmop.toFunctor.map (E.equiv.counit.app (a ⊙ₗ F.obj x))) =
        K.map (G.unmop.toFunctor.map (δₗ F a x)) :=
    (K.map_comp _ _).symm.trans (congrArg K.map ((G.unmop.toFunctor.map_comp _ _).symm.trans
      (congrArg G.unmop.toFunctor.map (E.map_centreActHom_counit (toCenter Z) x))))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)).trans ?_
  simp only [Category.assoc]
  have h : δₗ K a y ≫ E.centreActHom (toCenter Z) (K.obj y) ≫
      K.map (a ⊴ₗ E.equiv.counit.app y) = 𝟙 _ := by
    change δₗ K a y ≫ (E.equiv.unit.app (a ⊙ₗ K.obj y) ≫ K.map (δₗ F a (K.obj y))) ≫
      K.map (a ⊴ₗ E.equiv.counit.app y) = _
    have h1 := E.equiv.unit.naturality (δₗ K a y)
    simp only [Functor.id_map, Functor.comp_map] at h1
    rw [Category.assoc, reassoc_of% h1, ← Functor.map_comp, ← Functor.map_comp,
      E.counit_comm]
    exact E.equiv.unit_inverse_comp (a ⊙ₗ y)
  rw [h, Category.comp_id]
  rfl

end ModuleEquivalence

namespace KongZheng.Realization

open DrinfeldCenter (forget halfBraiding)

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D]
  {Ψ : DrinfeldCenter D ⥤ DrinfeldCenter A} [Ψ.Braided]
  {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  [ActionLinear k A N] [∀ a : A, PreservesFiniteColimits (actionLeft N a)]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [ActionLinear k A M] [∀ a : A, PreservesFiniteColimits (actionLeft M a)]
  {F : D ⥤ (ModuleEnd k A M)ᴹᵒᵖ} [F.Monoidal]

/-- A realisation on a module category gives one on an equivalent module category. -/
def conj (θ : Realization k Ψ F) (E : ModuleEquivalence k A N M) :
    Realization k Ψ (F ⋙ E.conjMop) where
  iso := Functor.isoWhiskerLeft Ψ E.centreActIso ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight θ.iso E.conjMop ≪≫ Functor.associator _ _ _
  isMonoidal := by
    have := θ.isMonoidal
    have := E.isMonoidal_centreActIso
    dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  comp_halfBraiding Y d := by
    let a := E.centreActIso.hom.app (Ψ.obj Y)
    let b := E.conjMop.map (θ.iso.hom.app Y)
    refine (intertwines_exchangeImage_right (F := F ⋙ E.conjMop) _ _ _).1 ?_
    have hθ := ((intertwines_exchangeImage_right _ _ _).2 (θ.comp_halfBraiding Y d)).image
      E.conjMop
    rw [E.conjMop.map_id, ← exchangeImage_comp] at hθ
    have h := (E.intertwines_centreActIso (Ψ.obj Y) (F.obj d)).comp hθ
    rw [Category.id_comp] at h
    have he : (Functor.isoWhiskerLeft Ψ E.centreActIso ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight θ.iso E.conjMop ≪≫ Functor.associator _ _ _).hom.app Y = a ≫ b :=
      congrArg (a ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
    rw [he]
    exact h

end KongZheng.Realization

end TensorCat
