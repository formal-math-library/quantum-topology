import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepColimits
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepPresentable
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.EquivariantFree
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Colimits of equivariant modules and local presentability

Colimits of equivariant modules are those of the underlying representations, and over a field the
free modules on finite-dimensional representations show that equivariant modules form a locally
presentable category.
-/

noncomputable section

open CategoryTheory Limits TensorProduct WithConv

namespace Canon

universe u

namespace EquivariantModule

open HomAlgebra

section Colimits

variable {k : Type u} [CommRing k] {O : Type u} [CommRing O] [HopfAlgebra k O]
  {Γ : Type u} [Group Γ]

/-- A map intertwining two actions of an algebra intertwines their extensions. -/
theorem lTensor_baseChangeAction {A V W : Type u} [CommRing A] [Algebra k A] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {μ : A →ₐ[k] Module.End k V}
    {μ' : A →ₐ[k] Module.End k W} {f : V →ₗ[k] W} (hf : ∀ a v, f (μ a v) = μ' a (f v))
    (R : CommAlgCat.{u} k) (z : R ⊗[k] A) (y : R ⊗[k] V) :
    f.lTensor R (baseChangeAction μ R z y) = baseChangeAction μ' R z (f.lTensor R y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul r a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul s v => simp [TensorProduct.smul_tmul', hf]

variable {J : Type u} [SmallCategory J] {K : J ⥤ EquivariantModule k O Γ}
  {c : Cocone (K ⋙ forget k O Γ)} (hc : IsColimit c)

/-- A leg of a cocone of the underlying representations, as a linear map. -/
abbrev leg (c : Cocone (K ⋙ forget k O Γ)) (j : J) : (K.obj j).rep.module →ₗ[k] c.pt.module :=
  (c.ι.app j).hom

omit hc in
theorem leg_w {i j : J} (f : i ⟶ j) (v : (K.obj i).rep.module) :
    leg c j ((K.map f).hom.hom v) = leg c i v :=
  LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom (c.w f)) v

include hc in
/-- Linear maps out of the colimit agree when they agree on the legs. -/
theorem leg_hom_ext {X : Type u} [AddCommGroup X] [Module k X] {f g : c.pt.module →ₗ[k] X}
    (h : ∀ j v, f (leg c j v) = g (leg c j v)) : f = g :=
  congrArg ModuleCat.Hom.hom
    ((isColimitOfPreserves (AlgebraicRep.forgetAction _) hc).hom_ext
      (f := ModuleCat.ofHom f) (f' := ModuleCat.ofHom g)
      fun j ↦ ModuleCat.hom_ext (LinearMap.ext (h j)))

/-- An element of the algebra on the colimit. -/
def colimitSMul (a : HomAlgebra k O Γ) : c.pt.module →ₗ[k] c.pt.module :=
  ((isColimitOfPreserves (AlgebraicRep.forgetAction _) hc).desc
    { pt := c.pt.module
      ι :=
        { app := fun j ↦ ModuleCat.ofHom (leg c j ∘ₗ (K.obj j).smul a)
          naturality := fun _ j f ↦ ModuleCat.hom_ext <| LinearMap.ext fun v ↦
            (congrArg (leg c j) ((K.map f).map_smul a v).symm).trans (leg_w f _) } }).hom

theorem colimitSMul_leg (a : HomAlgebra k O Γ) (j : J) (v : (K.obj j).rep.module) :
    colimitSMul hc a (leg c j v) = leg c j ((K.obj j).smul a v) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((isColimitOfPreserves (AlgebraicRep.forgetAction _) hc).fac _ j)) v

/-- The action of the algebra on the colimit. -/
def colimitSMulHom : HomAlgebra k O Γ →ₐ[k] Module.End k c.pt.module where
  toFun := colimitSMul hc
  map_one' := leg_hom_ext hc fun j v ↦ by simp [colimitSMul_leg]
  map_mul' a b := leg_hom_ext hc fun j v ↦ by simp [colimitSMul_leg]
  map_zero' := leg_hom_ext hc fun j v ↦ by simp [colimitSMul_leg]
  map_add' a b := leg_hom_ext hc fun j v ↦ by simp [colimitSMul_leg]
  commutes' r := leg_hom_ext hc fun j v ↦ by simp [colimitSMul_leg]

/-- The colimit of the representations with the induced action of the algebra. -/
def colimitModule : EquivariantModule k O Γ where
  rep := c.pt
  smul := colimitSMulHom hc
  equivariant R g a v := by
    refine LinearMap.congr_fun
      (f := (c.pt.action R g).toLinearMap.restrictScalars k ∘ₗ
        TensorProduct.mk k R c.pt.module 1 ∘ₗ colimitSMul hc a)
      (g := (baseChangeAction (colimitSMulHom hc) R (conjMap g a)).restrictScalars k ∘ₗ
        (c.pt.action R g).toLinearMap.restrictScalars k ∘ₗ TensorProduct.mk k R c.pt.module 1)
      (leg_hom_ext hc fun j w ↦ ?_) v
    show c.pt.action R g (1 ⊗ₜ colimitSMul hc a (leg c j w)) =
      baseChangeAction (colimitSMulHom hc) R (conjMap g a) (c.pt.action R g (1 ⊗ₜ leg c j w))
    have h : ∀ x, (leg c j).lTensor R ((K.obj j).rep.action R g ((1 : R) ⊗ₜ[k] x)) =
        c.pt.action R g ((1 : R) ⊗ₜ[k] leg c j x) := fun x ↦ by
      have e := (c.ι.app j).comm R g ((1 : R) ⊗ₜ x)
      exact e
    rw [colimitSMul_leg, ← h, ← h, (K.obj j).equivariant]
    exact lTensor_baseChangeAction (μ' := colimitSMulHom hc)
      (fun a v ↦ (colimitSMul_leg hc a j v).symm) R _ _

/-- The cocone on the colimit. -/
def colimitCocone : Cocone K where
  pt := colimitModule hc
  ι :=
    { app := fun j ↦ ⟨c.ι.app j, fun a v ↦ (colimitSMul_leg hc a j v).symm⟩
      naturality := fun i j f ↦ Hom.ext ((c.ι.naturality f).trans (by simp)) }

/-- It is a colimit of the equivariant modules. -/
def isColimitColimitCocone : IsColimit (colimitCocone hc) where
  desc s :=
    { hom := hc.desc ((forget k O Γ).mapCocone s)
      map_smul := fun a v ↦ by
        have hfac : ∀ j w, (hc.desc ((forget k O Γ).mapCocone s)).hom (leg c j w) =
            (s.ι.app j).hom.hom w := fun j w ↦
          LinearMap.congr_fun (congrArg AlgebraicRep.Hom.hom
            (hc.fac ((forget k O Γ).mapCocone s) j)) w
        refine LinearMap.congr_fun
          (f := (hc.desc ((forget k O Γ).mapCocone s)).hom ∘ₗ colimitSMul hc a)
          (g := s.pt.smul a ∘ₗ (hc.desc ((forget k O Γ).mapCocone s)).hom)
          (leg_hom_ext hc fun j w ↦ ?_) v
        show (hc.desc ((forget k O Γ).mapCocone s)).hom (colimitSMul hc a (leg c j w)) =
          s.pt.smul a ((hc.desc ((forget k O Γ).mapCocone s)).hom (leg c j w))
        rw [colimitSMul_leg, hfac, hfac]
        exact (s.ι.app j).map_smul a w }
  fac s j := Hom.ext (hc.fac ((forget k O Γ).mapCocone s) j)
  uniq s m hm := Hom.ext
    (hc.uniq ((forget k O Γ).mapCocone s) m.hom fun j ↦ congrArg Hom.hom (hm j))

variable (k O Γ)

/-- Equivariant modules have all small colimits. -/
instance : HasColimitsOfSize.{u, u} (EquivariantModule k O Γ) where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun K ↦ HasColimit.mk
        ⟨_, isColimitColimitCocone (colimit.isColimit (K ⋙ forget k O Γ))⟩ }

/-- Forgetting the action of the algebra preserves colimits. -/
instance : PreservesColimitsOfSize.{u, u} (forget k O Γ) where
  preservesColimitsOfShape :=
    { preservesColimit := fun {K} ↦ preservesColimit_of_preserves_colimit_cocone
        (isColimitColimitCocone (colimit.isColimit (K ⋙ forget k O Γ)))
        ((colimit.isColimit (K ⋙ forget k O Γ)).ofIsoColimit
          (Cocone.ext (Iso.refl _) fun _ ↦ by exact Category.comp_id _)) }

/-- Forgetting the action of the algebra reflects colimits. -/
instance : ReflectsColimitsOfSize.{u, u} (forget k O Γ) :=
  reflectsColimits_of_reflectsIsomorphisms

end Colimits

section Presentable

variable (k : Type u) [Field k] (O : Type u) [CommRing O] [HopfAlgebra k O]
  (Γ : Type u) [Group Γ]

/-- The free equivariant modules on the small set of finite-dimensional representations. -/
def freeGenerators : ObjectProperty (EquivariantModule k O Γ) :=
  ObjectProperty.ofObj fun a : AlgebraicRep.FiniteLabel (G := affineGroupPoints k O)
    (U := CommAlgCat.of k O) (w := toConv (AlgHom.id k O)) ↦ (free k O Γ).obj a.rep

instance : ObjectProperty.Small.{u} (freeGenerators k O Γ) :=
  inferInstanceAs (ObjectProperty.Small.{u} (ObjectProperty.ofObj _))

/-- The free equivariant modules on finite-dimensional representations are a strong generator. -/
theorem isStrongGenerator_freeGenerators : (freeGenerators k O Γ).IsStrongGenerator := by
  obtain ⟨hsep, hiso⟩ := (ObjectProperty.isStrongGenerator_iff).1
    (AlgebraicRep.isStrongGenerator_finiteReps (AlgebraicRep.isUniversalPoint_id k O))
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h ↦ (forget k O Γ).map_injective (hsep _ _ ?_), fun X Y i hi hs ↦ ?_⟩
  · rintro _ ⟨a⟩ φ
    have e := h _ ⟨a⟩ (((freeAdjunction k O Γ).homEquiv _ _).symm φ)
    refine ((freeAdjunction k O Γ).homEquiv _ _).symm.injective ?_
    rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right_symm, e]
  · have : IsIso ((forget k O Γ).map i) := hiso _ fun P hP φ ↦ by
      obtain ⟨a⟩ := hP
      obtain ⟨ψ, hψ⟩ := hs _ ⟨a⟩ (((freeAdjunction k O Γ).homEquiv _ _).symm φ)
      refine ⟨(freeAdjunction k O Γ).homEquiv _ _ ψ, ?_⟩
      refine ((freeAdjunction k O Γ).homEquiv _ _).symm.injective ?_
      rw [Adjunction.homEquiv_naturality_right_symm]
      simpa using hψ
    exact isIso_of_reflects_iso i (forget k O Γ)

/-- Over a field the equivariant modules form a locally presentable category. -/
theorem isLocallyPresentable : IsLocallyPresentable.{u} (EquivariantModule k O Γ) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : (forget k O Γ).IsCardinalAccessible Cardinal.aleph0.{u} := ⟨fun J _ _ ↦ inferInstance⟩
  refine ⟨Cardinal.aleph0, inferInstance, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator
      _ _).2
    ⟨_, inferInstance, isStrongGenerator_freeGenerators k O Γ, ?_⟩⟩
  rintro _ ⟨a⟩
  have : Module.Finite k a.rep.module := Module.Finite.equiv a.2.2.choose_spec.choose.symm
  have := AlgebraicRep.isFinitelyPresentable_of_finite (AlgebraicRep.isUniversalPoint_id k O) a.rep
  exact (freeAdjunction k O Γ).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0 a.rep

end Presentable

end EquivariantModule

end Canon

end
