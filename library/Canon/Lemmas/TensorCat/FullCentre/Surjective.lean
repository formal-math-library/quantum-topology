/-
Every connected étale algebra of the centre acts on an indecomposable module category.
-/
import Canon.Lemmas.TensorCat.CondensableHom
import Canon.Lemmas.TensorCat.FullCentre.Algebra
import Canon.Lemmas.TensorCat.FullCentre.Existence
import Canon.Lemmas.TensorCat.GroupTheoretical.LagrangianRecognition
import Canon.Lemmas.DrinfeldCenter.FusionPivotal

/-!
# Connected étale algebras of the centre act on indecomposable module categories

* `TensorCat.FullCentre.projEnd`: a central algebra map to `B` gives the action of a central
  algebra on the right `B`-modules.
* `TensorCat.FullCentre.exists_isActing`: a connected étale algebra `L` of the centre of a fusion
  category acts, multiplicatively and unitally, on the right modules of a connected summand `B`
  of its underlying algebra, an indecomposable module category.
* `TensorCat.FullCentre.IsCounit.of_acting`: an acting connected étale algebra of the dimension
  of the full centre is itself a full centre.
* `TensorCat.FullCentre.exists_isCounit_of_lagrangian`: every Lagrangian algebra of the centre is
  the full centre of an indecomposable module category.
-/

universe w v u u₃ v₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace TensorCat.FullCentre

open DrinfeldCenter (forget halfBraiding)
open ModFunctor (toCenter)
open KongZheng (pullNat mulNat natApp natApp_ext natApp_pullNat natApp_mulNat)
open GroupTheoretical (RightModuleDual.act RightModuleDual.proj RightModuleDual.act_proj
  RightModuleDual.proj_naturality RightModuleDual.homMk RightModuleDual.one_act
  RightModuleDual.mul_act)
open scoped CategoryTheory.RightMod Obj

attribute [local instance] GroupTheoretical.RightModuleDual.actionLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {B : C} [MonObj B]
  [∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c)]

variable (k) in
/-- A morphism from a central object to `B` that commutes with `B` gives a morphism from the
action of the central object on the right `B`-modules to the identity. -/
def projEnd (L : DrinfeldCenter C) (φ : (toCenter L).1 ⟶ B)
    (hφ : ((toCenter L).2.β B).hom ≫ B ◁ φ ≫ μ[B] = φ ▷ B ≫ μ[B]) :
    centerObj k (CategoryTheory.RightMod C B) (toCenter L) ⟶
      𝟙_ (ModuleEnd k C (CategoryTheory.RightMod C B)) :=
  ⟨{ app := fun N => RightModuleDual.homMk (RightModuleDual.proj (toCenter L) φ N)
      (RightModuleDual.act_proj (toCenter L) hφ N)
     naturality := fun _ _ f => Mod.hom_ext _ _
      (RightModuleDual.proj_naturality (toCenter L) φ f) }, fun c N => by
    apply Mod.hom_ext
    change ((α_ (toCenter L).1 c N.X).inv ≫ ((toCenter L).2.β c).hom ▷ N.X ≫
        (α_ c (toCenter L).1 N.X).hom) ≫ c ◁ RightModuleDual.proj (toCenter L) φ N =
      (((toCenter L).2.β (c ⊗ N.X)).hom ≫ (c ⊗ N.X) ◁ φ ≫ (α_ c N.X B).hom ≫
        c ◁ RightModuleDual.act N) ≫ 𝟙 (c ⊗ N.X)
    rw [(toCenter L).2.monoidal, Category.comp_id, associator_naturality_right_assoc]
    simp [RightModuleDual.proj]⟩

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c)] in
/-- A morphism from the unit of the centre that becomes the unit of `B` acts as the identity. -/
theorem proj_one (X : Center C) (φ : X.1 ⟶ B) (o : 𝟙_ (Center C) ⟶ X) (ho : o.f ≫ φ = η[B])
    (p : CategoryTheory.RightMod C B) :
    o.f ▷ p.X ≫ RightModuleDual.proj X φ p = (λ_ p.X).hom := by
  have key : ∀ g : 𝟙_ C ⟶ X.1,
      g ▷ p.X ≫ (X.2.β p.X).hom = ((λ_ p.X).hom ≫ (ρ_ p.X).inv) ≫ p.X ◁ g → g ≫ φ = η[B] →
        g ▷ p.X ≫ RightModuleDual.proj X φ p = (λ_ p.X).hom := by
    intro g h1 h2
    rw [RightModuleDual.proj, reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc, h2,
      RightModuleDual.one_act, Iso.inv_hom_id, Category.comp_id]
  exact key o.f (o.comm p.X) ho

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c)] in
/-- A morphism of the centre over the product of `φ` with itself acts as acting twice. -/
theorem proj_mul (X : Center C) (φ : X.1 ⟶ B)
    (hφ : (X.2.β B).hom ≫ B ◁ φ ≫ μ[B] = φ ▷ B ≫ μ[B]) (m : X ⊗ X ⟶ X)
    (hm : m.f ≫ φ = (φ ⊗ₘ φ) ≫ μ[B])
    (p : CategoryTheory.RightMod C B) :
    m.f ▷ p.X ≫ RightModuleDual.proj X φ p =
      (α_ X.1 X.1 p.X).hom ≫ X.1 ◁ RightModuleDual.proj X φ p ≫ RightModuleDual.proj X φ p := by
  have key : ∀ g : X.1 ⊗ X.1 ⟶ X.1,
      g ▷ p.X ≫ (X.2.β p.X).hom = ((α_ X.1 X.1 p.X).hom ≫ X.1 ◁ (X.2.β p.X).hom ≫
        (α_ X.1 p.X X.1).inv ≫ (X.2.β p.X).hom ▷ X.1 ≫ (α_ p.X X.1 X.1).hom) ≫ p.X ◁ g →
      g ≫ φ = (φ ⊗ₘ φ) ≫ μ[B] →
        g ▷ p.X ≫ RightModuleDual.proj X φ p =
          (α_ X.1 X.1 p.X).hom ≫ X.1 ◁ RightModuleDual.proj X φ p ≫
            RightModuleDual.proj X φ p := by
    intro g h1 h2
    have h3 : (φ ⊗ₘ φ) ≫ μ[B] = (X.2.β X.1).hom ≫ (φ ⊗ₘ φ) ≫ μ[B] :=
      calc (φ ⊗ₘ φ) ≫ μ[B] = X.1 ◁ φ ≫ φ ▷ B ≫ μ[B] := by
            rw [MonoidalCategory.tensorHom_def', Category.assoc]
        _ = (X.2.β X.1).hom ≫ φ ▷ X.1 ≫ B ◁ φ ≫ μ[B] := by
            rw [← hφ, X.2.naturality_assoc, ← whisker_exchange_assoc]
        _ = _ := by rw [MonoidalCategory.tensorHom_def, Category.assoc]
    have h4 : X.1 ◁ (p.X ◁ φ ≫ RightModuleDual.act p) ≫ (X.2.β p.X).hom =
        (α_ X.1 p.X X.1).inv ≫ (X.2.β p.X).hom ▷ X.1 ≫ (α_ p.X X.1 X.1).hom ≫
          p.X ◁ (X.2.β X.1).hom ≫ (α_ p.X X.1 X.1).inv ≫
            (p.X ◁ φ ≫ RightModuleDual.act p) ▷ X.1 := by
      rw [X.2.naturality, X.2.monoidal]
      simp only [Category.assoc]
    simp only [RightModuleDual.proj]
    rw [reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc, h2, h3]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h4 ⊢
    rw [reassoc_of% h4, RightModuleDual.mul_act]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [← whisker_exchange_assoc]
    monoidal
  exact key m.f (m.comm p.X) hm

variable (k) in
/-- The action by a unital algebra map is unital. -/
theorem projEnd_one {L : DrinfeldCenter C} [MonObj L] (φ : (toCenter L).1 ⟶ B)
    (hφ : ((toCenter L).2.β B).hom ≫ B ◁ φ ≫ μ[B] = φ ▷ B ≫ μ[B])
    (hη : (forget C).map η[L] ≫ φ = η[B]) (p : CategoryTheory.RightMod C B) :
    (forget C).map η[L] ⊵ₗ p ≫ natApp (toNat (projEnd k L φ hφ)) p = (λₗ p).hom :=
  Mod.hom_ext _ _ (proj_one (toCenter L) φ η[L] hη p)

variable (k) in
/-- The action by a multiplicative algebra map is multiplicative. -/
theorem projEnd_mul {L : DrinfeldCenter C} [MonObj L] (φ : (toCenter L).1 ⟶ B)
    (hφ : ((toCenter L).2.β B).hom ≫ B ◁ φ ≫ μ[B] = φ ▷ B ≫ μ[B])
    (hμ : (forget C).map μ[L] ≫ φ =
      ((φ ⊗ₘ φ) ≫ μ[B] : (toCenter L).1 ⊗ (toCenter L).1 ⟶ B)) :
    pullNat ((forget C).map μ[L]) (toNat (projEnd k L φ hφ)) =
      mulNat (toNat (projEnd k L φ hφ)) (toNat (projEnd k L φ hφ)) :=
  natApp_ext fun p => Mod.hom_ext _ _ (proj_mul (toCenter L) φ hφ μ[L] hμ p)

section Fusion

variable (k) [IsAlgClosed k] [CharZero k] [IsFusion k C]

omit [CharZero k] in
/-- **A connected étale algebra of the centre acts on an indecomposable module category.**  It
is the category of right modules of a connected summand `B` of the underlying algebra, and the
action is the half-braiding followed by the action of `B` along the projection. -/
theorem exists_isActing (L : DrinfeldCenter C) [MonObj L] (hL : IsCondensable k L) :
    ∃ (B : C) (_ : MonObj B)
      (_ : ∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c))
      (e : centerObj k (CategoryTheory.RightMod C B) (toCenter L) ⟶
        𝟙_ (ModuleEnd k C (CategoryTheory.RightMod C B))),
      IsSeparableAlgebra B ∧ IsExactModuleCategory k C (CategoryTheory.RightMod C B) ∧
      IsFiniteAbelian k (CategoryTheory.RightMod C B) ∧
      IsSemisimple (CategoryTheory.RightMod C B) ∧
      IsIndecomposableModuleCategory C (CategoryTheory.RightMod C B) ∧
      pullNat ((forget C).map μ[L]) (toNat e) = mulNat (toNat e) (toNat e) ∧
      ∀ p : CategoryTheory.RightMod C B,
        (forget C).map η[L] ⊵ₗ p ≫ natApp (toNat e) p = (λₗ p).hom := by
  let _ : MonObj (toCenter L).1 := Functor.monObjObj (F := forget C) L
  have hmul : μ[(toCenter L).1] = (forget C).map μ[L] :=
    show 𝟙 _ ≫ (forget C).map μ[L] = _ from Category.id_comp _
  have hone : η[(toCenter L).1] = (forget C).map η[L] :=
    show 𝟙 _ ≫ (forget C).map η[L] = _ from Category.id_comp _
  have hsep : IsSeparableAlgebra (toCenter L).1 :=
    GroupTheoretical.isSeparableAlgebra_obj (forget C) L hL.2.1
  have hcomm : ((toCenter L).2.β (toCenter L).1).hom ≫ μ[(toCenter L).1] =
      μ[(toCenter L).1] := by
    rw [hmul]
    exact congrArg Center.Hom.f hL.1.mul_comm
  have hη : η[(toCenter L).1] ≠ 0 := by
    rw [hone]
    intro h0
    have hη0 : η[L] = 0 := (forget C).map_injective (show (η[L] : 𝟙_ (DrinfeldCenter C) ⟶ L).f = (0 : (𝟙_ C) ⟶ _) from h0)
    have : Subsingleton (𝟙_ (DrinfeldCenter C) ⟶ L) := by
      refine ⟨fun f g => ?_⟩
      have h1 : 𝟙 L = 0 := by
        rw [← (ρ_ L).inv_hom_id, ← MonObj.mul_one, hη0, MonoidalPreadditive.whiskerLeft_zero,
          zero_comp, comp_zero]
      rw [← Category.comp_id f, ← Category.comp_id g, h1, comp_zero, comp_zero]
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans hL.2.2)
  obtain ⟨B, hB, φ, hBsep, hconn, hφη, hφμ, hφc⟩ :=
    GroupTheoretical.exists_connected_summand k (toCenter L) hsep hcomm hη
  rw [hone] at hφη
  rw [hmul] at hφμ
  have := IsMultitensor.hasCoequalizers k C
  have := fun X : C => IsMultitensor.preservesColimits_tensorLeft (k := k) X
  have := fun X : C => IsMultitensor.preservesColimits_tensorRight (k := k) X
  have := GroupTheoretical.RightModuleDual.isFiniteAbelian k hBsep
  have hss := GroupTheoretical.RightModuleDual.isSemisimple k hBsep
  have hact : ∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c) :=
    fun c =>
      have : (actionLeft (CategoryTheory.RightMod C B) c).Additive :=
        ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) c f g⟩
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have hex := isExactModuleCategory_of_isSemisimple k C (CategoryTheory.RightMod C B)
  obtain ⟨-, hfus⟩ := GroupTheoretical.RightModuleDual.isFusion_moduleEnd k hBsep hconn
  exact ⟨B, hB, hact, projEnd k L φ hφc, hBsep, hex, inferInstance, hss,
    GroupTheoretical.isIndecomposableModuleCategory_of_isFusion hfus,
    projEnd_mul k φ hφc hφμ, projEnd_one k φ hφc hφη⟩

end Fusion

namespace IsCounit

variable [IsAlgClosed k] [CharZero k] [IsFusion k C] {M : Type u₃} [Category.{v₃} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)] {L L' : DrinfeldCenter C} [MonObj L]
  [MonObj L'] {e : centerObj k M (toCenter L) ⟶ 𝟙_ (ModuleEnd k C M)}

/-- **An acting connected étale algebra of the dimension of the full centre is a full centre**,
with its own action: the morphism into the full centre given by the universal property is an
isomorphism. -/
theorem of_acting (he : IsCounit L e) (hL : IsCondensable k L)
    (hL' : IsCondensable k L') (hdim : FPdim L' = FPdim L)
    (e' : centerObj k M (toCenter L') ⟶ 𝟙_ (ModuleEnd k C M))
    (hmul : pullNat ((forget C).map μ[L']) (toNat e') = mulNat (toNat e') (toNat e'))
    (hone : ∀ p : M, (forget C).map η[L'] ⊵ₗ p ≫ natApp (toNat e') p = (λₗ p).hom) :
    IsCounit L' e' := by
  have : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨g, hg, hg'⟩ := he.exists_isMonHom e' hmul hone
  have := hL'.isIso_of_isMonHom_of_FPdim_eq hL g hdim
  refine ⟨fun Z => ?_, hmul, hone⟩
  have h : (fun f : Z ⟶ L' => centerMap k M (Z := toCenter Z) (Z' := toCenter L') f ≫ e') =
      (fun f : Z ⟶ L => centerMap k M (Z := toCenter Z) (Z' := toCenter L) f ≫ e) ∘
        fun f => f ≫ g := funext fun f => ModuleEnd.hom_ext fun p => by
    change (forget C).map f ⊵ₗ p ≫ natApp (toNat e') p =
      (forget C).map (f ≫ g) ⊵ₗ p ≫ natApp (toNat e) p
    rw [Functor.map_comp, comp_actionHomLeft, Category.assoc, ← hg', natApp_pullNat]
  rw [h]
  exact (he.bijective Z).comp
    ⟨fun f f' hf => (cancel_mono g).1 hf, fun f => ⟨f ≫ inv g, by simp⟩⟩

end IsCounit

section Lagrangian

variable (k) [IsAlgClosed k] [CharZero k] [IsFusion k C]

/-- **Every Lagrangian algebra of the centre is a full centre**: a connected étale algebra `L`
whose squared dimension is that of the centre is the full centre of an indecomposable module
category, the right modules of a connected summand of its underlying algebra. -/
theorem exists_isCounit_of_lagrangian (L : DrinfeldCenter C) [MonObj L]
    (hL : IsCondensable k L) [IsFusion k (DrinfeldCenter C)]
    (hdim : FPdim L ^ 2 = FPdimCat k (DrinfeldCenter C)) :
    ∃ (B : C) (_ : MonObj B)
      (_ : ∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c))
      (e : centerObj k (CategoryTheory.RightMod C B) (toCenter L) ⟶
        𝟙_ (ModuleEnd k C (CategoryTheory.RightMod C B))),
      IsExactModuleCategory k C (CategoryTheory.RightMod C B) ∧
      IsFiniteAbelian k (CategoryTheory.RightMod C B) ∧
      IsSemisimple (CategoryTheory.RightMod C B) ∧
      IsIndecomposableModuleCategory C (CategoryTheory.RightMod C B) ∧ IsCounit L e := by
  obtain ⟨B, hB, hact, e, -, hex, hfin, hss, hind, hmul, hone⟩ := exists_isActing k L hL
  obtain ⟨L₀, _, e₀, he₀, hL₀, hd₀⟩ :=
    exists_isCounit_condensable k C (CategoryTheory.RightMod C B) hind
  refine ⟨B, hB, hact, e, hex, hfin, hss, hind, he₀.of_acting hL₀ hL ?_ e hmul hone⟩
  rw [DrinfeldCenter.FPdimCat_eq_sq k, ← hd₀] at hdim
  exact (sq_eq_sq₀ (FrobeniusPerron.FPdim_nonneg _) (FrobeniusPerron.FPdim_nonneg _)).1 hdim

end Lagrangian

end TensorCat.FullCentre
