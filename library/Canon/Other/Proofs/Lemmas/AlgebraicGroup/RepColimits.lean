import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.TrivialRepresentations
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Colimits of algebraic representations

Extension of scalars commutes with colimits of modules, so a colimit of representations is the
colimit of their modules with the induced actions. In particular restriction along a map of group
functors preserves colimits.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace Canon.AlgebraicRep

universe u

variable {k : Type u} [CommRing k]

section Extension

variable {J : Type u} [SmallCategory J] {K : J ⥤ ModuleCat.{u} k} {c : Cocone K}
  (hc : IsColimit c) (R : Type u) [AddCommGroup R] [Module k R] {X : Type u} [AddCommGroup X]
  [Module k X]

/-- The map out of the extension of a colimit of modules given by a compatible family of maps out
of the extensions of the terms. -/
def descExtension (α : ∀ j, R ⊗[k] K.obj j →ₗ[k] X)
    (hα : ∀ ⦃i j⦄ (f : i ⟶ j), (α j) ∘ₗ (K.map f).hom.lTensor R = α i) :
    R ⊗[k] c.pt →ₗ[k] X :=
  TensorProduct.lift (LinearMap.flip (hc.desc
    { pt := ModuleCat.of k (R →ₗ[k] X)
      ι :=
        { app := fun j ↦ ModuleCat.ofHom (LinearMap.flip (TensorProduct.curry (α j)))
          naturality := fun i j f ↦ ModuleCat.hom_ext <| LinearMap.ext fun v ↦ LinearMap.ext
            fun r ↦ LinearMap.congr_fun (hα f) (r ⊗ₜ v) } }).hom)

theorem descExtension_comp (α : ∀ j, R ⊗[k] K.obj j →ₗ[k] X)
    (hα : ∀ ⦃i j⦄ (f : i ⟶ j), (α j) ∘ₗ (K.map f).hom.lTensor R = α i) (j : J) :
    descExtension hc R α hα ∘ₗ (c.ι.app j).hom.lTensor R = α j := by
  refine TensorProduct.ext' fun r v ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, descExtension, TensorProduct.lift.tmul,
    LinearMap.flip_apply]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hc.fac]
  rfl

include hc in
/-- Maps out of the extension of a colimit of modules are determined on the terms. -/
theorem extension_hom_ext {f g : R ⊗[k] c.pt →ₗ[k] X}
    (h : ∀ (j : J) (z : R ⊗[k] K.obj j),
      f ((c.ι.app j).hom.lTensor R z) = g ((c.ι.app j).hom.lTensor R z)) : f = g := by
  refine TensorProduct.ext (LinearMap.flip_inj ?_)
  exact congrArg ModuleCat.Hom.hom
    (hc.hom_ext (f := ModuleCat.ofHom (TensorProduct.curry f).flip)
      (f' := ModuleCat.ofHom (TensorProduct.curry g).flip) fun j ↦
        ModuleCat.hom_ext <| LinearMap.ext fun v ↦ LinearMap.ext fun r ↦ h j (r ⊗ₜ v))

end Extension

section Colimit

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {J : Type u} [SmallCategory J]
  {F : J ⥤ AlgebraicRep G} {c : Cocone (F ⋙ forgetAction G)} (hc : IsColimit c)

/-- A leg of the cocone of modules. -/
abbrev leg (c : Cocone (F ⋙ forgetAction G)) (j : J) : (F.obj j).module →ₗ[k] c.pt :=
  (c.ι.app j).hom

omit hc in
theorem leg_comp ⦃i j : J⦄ (f : i ⟶ j) : leg c j ∘ₗ (F.map f).hom = leg c i :=
  congrArg ModuleCat.Hom.hom (c.w f)

/-- The maps of the diagram commute with the extended actions and the legs of the cocone. -/
theorem action_leg_compat (R : CommAlgCat.{u} k) (g : G.obj R) ⦃i j : J⦄ (f : i ⟶ j) :
    ((leg c j).lTensor R ∘ₗ ((F.obj j).action R g).toLinearMap.restrictScalars k) ∘ₗ
        (F.map f).hom.lTensor R =
      (leg c i).lTensor R ∘ₗ ((F.obj i).action R g).toLinearMap.restrictScalars k := by
  refine LinearMap.ext fun x ↦ ?_
  show (leg c j).lTensor R ((F.obj j).action R g ((F.map f).hom.lTensor R x)) = _
  rw [← (F.map f).comm, ← LinearMap.lTensor_comp_apply, leg_comp]
  rfl

include hc in
/-- Maps out of the extension of the colimit are determined on the terms. -/
theorem colimit_hom_ext {R X : Type u} [AddCommGroup R] [Module k R] [AddCommGroup X] [Module k X]
    {f g : R ⊗[k] c.pt →ₗ[k] X}
    (h : ∀ (j : J) (z : R ⊗[k] (F.obj j).module),
      f ((leg c j).lTensor R z) = g ((leg c j).lTensor R z)) : f = g :=
  extension_hom_ext hc R h

include hc in
/-- A map out of the colimit of the modules commutes with the actions if its composites with the
legs do. -/
theorem colimitAct_comm {W : AlgebraicRep G} (φ : c.pt →ₗ[k] W.module) (s : ∀ j, F.obj j ⟶ W)
    (hs : ∀ j, φ ∘ₗ leg c j = (s j).hom) (R : CommAlgCat.{u} k) (g : G.obj R)
    (act : R ⊗[k] c.pt →ₗ[k] R ⊗[k] c.pt)
    (hact : ∀ j z, act ((leg c j).lTensor R z) = (leg c j).lTensor R ((F.obj j).action R g z))
    (x : R ⊗[k] c.pt) :
    φ.lTensor R (act x) = W.action R g (φ.lTensor R x) := by
  refine LinearMap.congr_fun (f := φ.lTensor R ∘ₗ act)
    (g := (W.action R g).toLinearMap.restrictScalars k ∘ₗ φ.lTensor R)
    (colimit_hom_ext hc fun j z ↦ ?_) x
  show φ.lTensor R (act ((leg c j).lTensor R z)) = W.action R g
      (φ.lTensor R ((leg c j).lTensor R z))
  rw [hact, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hs]
  exact (s j).comm R g z

/-- The action of a point on the extension of the colimit, as a map of modules over the ground
ring. -/
def colimitAct (R : CommAlgCat.{u} k) (g : G.obj R) : R ⊗[k] c.pt →ₗ[k] R ⊗[k] c.pt :=
  descExtension hc R _ (action_leg_compat R g)

@[simp]
theorem colimitAct_leg (R : CommAlgCat.{u} k) (g : G.obj R) (j : J)
    (x : R ⊗[k] (F.obj j).module) :
    colimitAct hc R g ((leg c j).lTensor R x) = (leg c j).lTensor R ((F.obj j).action R g x) :=
  LinearMap.congr_fun (descExtension_comp hc R _ (action_leg_compat R g) j) x

theorem colimitAct_smul (R : CommAlgCat.{u} k) (g : G.obj R) (r : R) (x : R ⊗[k] c.pt) :
    colimitAct hc R g (r • x) = r • colimitAct hc R g x := by
  refine LinearMap.congr_fun (f := colimitAct hc R g ∘ₗ Algebra.lsmul k k (R ⊗[k] c.pt) r)
    (g := Algebra.lsmul k k (R ⊗[k] c.pt) r ∘ₗ colimitAct hc R g)
    (colimit_hom_ext hc fun j z ↦ ?_) x
  have h : ∀ w : R ⊗[k] (F.obj j).module,
      r • (leg c j).lTensor R w = (leg c j).lTensor R (r • w) := fun w ↦
    (map_smul ((leg c j).baseChange R) r w).symm
  show colimitAct hc R g (r • (leg c j).lTensor R z) = r • colimitAct hc R g ((leg c j).lTensor R z)
  rw [h, colimitAct_leg, colimitAct_leg, h, map_smul]

/-- A colimit of the underlying modules with the induced actions. -/
def colimitRep : AlgebraicRep G where
  module := c.pt
  action R :=
    let act (g : G.obj R) : R ⊗[k] c.pt →ₗ[R] R ⊗[k] c.pt :=
      { colimitAct hc R g with map_smul' := colimitAct_smul hc R g }
    have act_mul : ∀ g h x, colimitAct hc R (g * h) x = colimitAct hc R g (colimitAct hc R h x) :=
      fun g h x ↦ LinearMap.congr_fun (g := colimitAct hc R g ∘ₗ colimitAct hc R h)
        (colimit_hom_ext hc fun j z ↦ by
          show colimitAct hc R (g * h) ((leg c j).lTensor R z) =
            colimitAct hc R g (colimitAct hc R h ((leg c j).lTensor R z))
          simp) x
    have act_one : ∀ x, colimitAct hc R 1 x = x :=
      fun x ↦ LinearMap.congr_fun (g := LinearMap.id)
        (colimit_hom_ext hc fun j z ↦ by
          show colimitAct hc R 1 ((leg c j).lTensor R z) = (leg c j).lTensor R z
          simp) x
    { toFun := fun g ↦ LinearEquiv.ofLinearMap (act g) (act g⁻¹)
        (LinearMap.ext fun x ↦ by
          show colimitAct hc R g (colimitAct hc R g⁻¹ x) = x
          rw [← act_mul, mul_inv_cancel, act_one])
        (LinearMap.ext fun x ↦ by
          show colimitAct hc R g⁻¹ (colimitAct hc R g x) = x
          rw [← act_mul, inv_mul_cancel, act_one])
      map_one' := LinearEquiv.ext act_one
      map_mul' := fun g h ↦ LinearEquiv.ext (act_mul g h) }
  natural {R S} f g x := by
    refine LinearMap.congr_fun (f := f.hom.toLinearMap.rTensor c.pt ∘ₗ colimitAct hc R g)
      (g := colimitAct hc S (G.map f g) ∘ₗ f.hom.toLinearMap.rTensor c.pt)
      (colimit_hom_ext hc fun j z ↦ ?_) x
    have h : ∀ w : R ⊗[k] (F.obj j).module, f.hom.toLinearMap.rTensor c.pt
        ((leg c j).lTensor R w) =
          (leg c j).lTensor S (f.hom.toLinearMap.rTensor (F.obj j).module w) := fun w ↦ by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
    show f.hom.toLinearMap.rTensor c.pt (colimitAct hc R g ((leg c j).lTensor R z)) =
      colimitAct hc S (G.map f g) (f.hom.toLinearMap.rTensor c.pt ((leg c j).lTensor R z))
    rw [colimitAct_leg, h, h, colimitAct_leg, (F.obj j).natural]

/-- The cocone on the colimit of the modules with the induced actions. -/
def colimitCocone : Cocone F where
  pt := colimitRep hc
  ι :=
    { app := fun j ↦ (⟨(c.ι.app j).hom, fun R g x ↦ (colimitAct_leg hc R g j x).symm⟩ :
        F.obj j ⟶ colimitRep hc)
      naturality := fun i j f ↦ hom_ext
        ((congrArg ModuleCat.Hom.hom (c.w f)).trans (LinearMap.id_comp _).symm) }

/-- It is a colimit of the representations. -/
def isColimitColimitCocone : IsColimit (colimitCocone hc) where
  desc s :=
    (⟨(hc.desc ((forgetAction G).mapCocone s)).hom, fun R g x ↦
      colimitAct_comm hc _ s.ι.app
        (fun j ↦ congrArg ModuleCat.Hom.hom (hc.fac ((forgetAction G).mapCocone s) j)) R g
        (colimitAct hc R g) (colimitAct_leg hc R g) x⟩ : colimitRep hc ⟶ s.pt)
  fac s j := hom_ext (congrArg ModuleCat.Hom.hom (hc.fac ((forgetAction G).mapCocone s) j))
  uniq s m hm := hom_ext (congrArg ModuleCat.Hom.hom
    (hc.uniq ((forgetAction G).mapCocone s) (ModuleCat.ofHom m.hom)
      fun j ↦ ModuleCat.hom_ext (congrArg Hom.hom (hm j))))

end Colimit

variable (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

instance : (forgetAction G).Faithful where
  map_injective h := hom_ext (congrArg ModuleCat.Hom.hom h)

instance : (forgetAction G).Additive where

instance : (forgetAction G).Linear k where

instance : (forgetAction G).ReflectsIsomorphisms where
  reflects {V W} f hf := by
    let e := (asIso ((forgetAction G).map f)).toLinearEquiv
    refine ⟨⟨⟨e.symm.toLinearMap, fun R g x ↦ (e.lTensor R).injective ?_⟩,
      hom_ext (LinearMap.ext fun v ↦ e.symm_apply_apply v),
      hom_ext (LinearMap.ext fun v ↦ e.apply_symm_apply v)⟩⟩
    let e' : V.module ≃ₗ[k] W.module := e
    have he : f.hom = e'.toLinearMap := rfl
    have h := f.comm R g (e'.symm.toLinearMap.lTensor R x)
    show e'.toLinearMap.lTensor R (e'.symm.toLinearMap.lTensor R (W.action R g x)) =
      e'.toLinearMap.lTensor R (V.action R g (e'.symm.toLinearMap.lTensor R x))
    rw [he] at h
    rw [h, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, LinearEquiv.comp_symm,
      LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.id_apply]

/-- The forgetful functor of representations preserves colimits. -/
instance : PreservesColimitsOfSize.{u, u} (forgetAction G) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {F} ↦ preservesColimit_of_preserves_colimit_cocone
        (isColimitColimitCocone (colimit.isColimit (F ⋙ forgetAction G)))
        ((colimit.isColimit (F ⋙ forgetAction G)).ofIsoColimit
          (Cocone.ext (Iso.refl _) fun j ↦ by exact Category.comp_id _)) }

/-- Representations of a group functor have all small colimits. -/
instance : HasColimitsOfSize.{u, u} (AlgebraicRep G) where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun F ↦ HasColimit.mk
        ⟨_, isColimitColimitCocone (colimit.isColimit (F ⋙ forgetAction G))⟩ }

/-- The forgetful functor of representations reflects colimits. -/
instance : ReflectsColimitsOfSize.{u, u} (forgetAction G) :=
  reflectsColimits_of_reflectsIsomorphisms

/-- Restriction along a map of group functors preserves colimits. -/
instance preservesColimits_restrict {H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (α : H ⟶ G) :
    PreservesColimitsOfSize.{u, u} (restrict α) := by
  have : PreservesColimitsOfSize.{u, u} (restrict α ⋙ forgetAction H) :=
    preservesColimits_of_natIso (F := forgetAction G) (Iso.refl _)
  exact preservesColimits_of_reflects_of_preserves (restrict α) (forgetAction H)

end Canon.AlgebraicRep

end
