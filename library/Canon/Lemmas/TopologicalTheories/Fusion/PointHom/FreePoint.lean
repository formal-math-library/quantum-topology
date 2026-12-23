/-
The point of a free module 2-functor with a right biadjoint.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Transport
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.Biadjoint
import Canon.Lemmas.TopologicalTheories.Fusion.PointHom.UnitTwist
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Adjoints
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModuleAdjunction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The point of a free module 2-functor

Let a module 2-functor `F` out of the regular module have a right biadjoint `G`, with unit `u`,
and let `u` at the unit have a right adjoint `v`.  Then `a := u ≫ v` has a point in the image of
`F` that sees all 2-morphisms, and in a braided monoidal bicategory the 2-morphisms between the
images of `f` and `f'` are as many as those from `f` to `f'` followed by `a` at their target.

* `FarTopology.Fusion.nonempty_app_twist_iso`: the endomorphisms of the regular module.
* `FarTopology.Fusion.exists_free_point`: the point and the count.
-/

universe w₀ w v u w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.ModuleTwoFunctor UnitTransport

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}
  (Br : BraidedMonoidalBicategory MC.toTensorAssociator MC.pentagonator MC.associahedron
    MC.tensorUnit MC.twoUnitors)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)

include Br θ in
/-- An endomorphism of the regular module is at every object the twist by its component at the
unit. -/
theorem nonempty_app_twist_iso
    (Λ : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶
      ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)) (c : M) :
    Nonempty (Λ.trans.app c ≅ twist MC (Λ.trans.app MC.tensorUnit.unit) c) := by
  let I := MC.tensorUnit.unit
  let r := MC.tensorUnit.rApp c
  let κ : 𝟙 (MC.tensorObj c I) ≫ Λ.trans.app (MC.tensorObj c I) ≅
      MC.tensorHom (𝟙 c) (Λ.trans.app I) ≫ 𝟙 (MC.tensorObj c I) := Λ.comparison c I
  let ψ : r ≫ Λ.trans.app c ≅ Λ.trans.app (MC.tensorObj c I) ≫ r := Λ.trans.naturality r
  obtain ⟨i⟩ := nonempty_rApp_twist_iso Br θ (Λ.trans.app I) c
  have e : r ≫ Λ.trans.app c ≅ r ≫ twist MC (Λ.trans.app I) c :=
    ψ ≪≫ whiskerRightIso ((λ_ _).symm ≪≫ κ ≪≫ ρ_ _) r ≪≫ i.symm
  obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_rApp (MC := MC) c
  exact ⟨(whiskerLeftIsoEquiv η ε _ _).symm e⟩

/-- A point followed by an image of a left unitor. -/
theorem map₂_comp_point {N : Type u₁} [Bicategory.{w₁, v₁} N] (F : M ⥤ᵖ N) {y : M}
    {f S : y ⟶ y} (φ : f ⟶ S) (ρ : F.map S ⟶ F.map (𝟙 y)) :
    F.map₂ (φ ≫ (λ_ S).inv) ≫ ((F.mapComp (𝟙 y) S).hom ≫ F.map (𝟙 y) ◁ ρ ≫
      (F.mapComp (𝟙 y) (𝟙 y)).inv) ≫ F.map₂ (ρ_ (𝟙 y)).hom = F.map₂ φ ≫ ρ := by
  rw [F.map₂_comp, ← unitors_equal, F.map₂_left_unitor]
  simp only [Pseudofunctor.mapComp_id_left_hom, Category.assoc]
  rw [← F.map₂_comp_assoc (λ_ S).inv, Iso.inv_hom_id, F.map₂_id, Category.id_comp,
    ← whisker_exchange_assoc]
  have e : (λ_ (F.map (𝟙 y))).inv ≫ ((F.mapId y).inv ▷ F.map (𝟙 y) ≫
      F.map (𝟙 y) ◁ (F.mapId y).hom) ≫ (ρ_ (F.map (𝟙 y))).hom = 𝟙 _ := by
    rw [← whisker_exchange]
    simp [unitors_inv_equal]
  rw [Category.assoc] at e
  simp [e]

variable {N : Type u₁} [Bicategory.{w₁, v₁} N] {B : ModuleTwoCategory MC N}
  {F : ModuleTwoFunctor (ModuleTwoCategory.regular MC) B}
  {G : ModuleTwoFunctor B (ModuleTwoCategory.regular MC)}
  {u : ModuleTwoFunctor.id (ModuleTwoCategory.regular MC) ⟶ F.comp G}
  {ε : G.comp F ⟶ ModuleTwoFunctor.id B} (h : IsBiadjunction (F := F) (G := G) u ε)
  {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)]

include Br θ h in
/-- **The point of a free module 2-functor.** An endomorphism `a` of the unit, with a unit and a
point of its image that sees all 2-morphisms into the image of the identity, such that the
2-morphisms between images are as many as those into extensions by `a`. -/
theorem exists_free_point (hF : F.toPseudofunctor.IsLinear k)
    {v : G.obj (F.obj MC.tensorUnit.unit) ⟶ MC.tensorUnit.unit}
    (adj : Bicategory.Adjunction
      (u.trans.app MC.tensorUnit.unit :
        MC.tensorUnit.unit ⟶ G.obj (F.obj MC.tensorUnit.unit)) v) :
    ∃ (a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (η : 𝟙 _ ⟶ a)
      (r : F.map a ⟶ F.map (𝟙 MC.tensorUnit.unit)),
      F.map₂ η ≫ r = 𝟙 _ ∧
        (∀ f : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit,
          Function.Bijective fun φ : f ⟶ a => F.map₂ φ ≫ r) ∧
        ∀ {x y : M} (f f' : x ⟶ y), Module.finrank k (f ⟶ f' ≫ twist MC a y) =
          Module.finrank k (F.map f ⟶ F.map f') := by
  let I := MC.tensorUnit.unit
  obtain ⟨t, ⟨it⟩⟩ := exists_app_unit_iso (F := F.comp G)
    (G := ModuleTwoFunctor.id (ModuleTwoCategory.regular MC)) v
  obtain ⟨adjT⟩ := nonempty_adjunction_of_app_unit u t (adjOfIsoRight adj it.symm)
  obtain ⟨η, r, hr, hb⟩ := exists_points u.trans ε.trans h.zig h.zag (appAdjunction adjT I)
  refine ⟨_, η, r, hr, fun f => ?_, fun {x y} f f' => ?_⟩
  · have hΦ := (hb f (𝟙 I)).comp (Iso.homCongr (Iso.refl f) (λ_ _).symm).bijective
    refine (iff_of_eq (congrArg Function.Bijective (funext fun φ => ?_))).1 hΦ
    simpa using map₂_comp_point F.toPseudofunctor φ r
  · obtain ⟨S, r', ⟨i⟩, hb'⟩ : ∃ (S : y ⟶ y) (r' : F.map S ⟶ F.map (𝟙 y)),
        Nonempty (S ≅ twist MC ((u ≫ t).trans.app I) y) ∧
          ∀ {z : M} (g g' : z ⟶ y), Function.Bijective fun φ : g ⟶ g' ≫ S =>
            F.map₂ φ ≫ ((F.mapComp g' S).hom ≫ F.map g' ◁ r' ≫ (F.mapComp g' (𝟙 y)).inv) ≫
              F.map₂ (ρ_ g').hom := by
      obtain ⟨-, r', -, hb'⟩ :=
        exists_points u.trans ε.trans h.zig h.zag (appAdjunction adjT y)
      exact ⟨_, r', nonempty_app_twist_iso Br θ (u ≫ t) y, hb'⟩
    have := hF.additive x y
    have := hF.linear x y
    let L := (Linear.rightComp k (F.map f) (((F.mapComp f' S).hom ≫ F.map f' ◁ r' ≫
      (F.mapComp f' (𝟙 y)).inv) ≫ F.map₂ (ρ_ f').hom)).comp
        ((F.toPseudofunctor.mapFunctor x y).mapLinearMap k (X := f))
    have hL : Function.Bijective L := hb' f f'
    exact ((Linear.homCongr k (Iso.refl f) (whiskerLeftIso f' i.symm)).trans
      (LinearEquiv.ofBijective L hL)).finrank_eq

end FarTopology.Fusion

end
