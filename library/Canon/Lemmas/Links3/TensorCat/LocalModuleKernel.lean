/-
Kernels and cokernels of morphisms of local modules.
-/
import Canon.Lemmas.TensorCat.LocalModule.Biproducts
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Kernels and cokernels of morphisms of local modules

Let `A` be an algebra of a preadditive braided monoidal category `C`.  The kernel in `C` of a
morphism of local `A`-modules is a local module.  So is the cokernel when the functor `- ⊗ A`
preserves finite colimits.  The forgetful functor to `C` preserves both and reflects isomorphisms,
so that the coimage of a morphism of local modules is its image when `C` is abelian.

## Main results

* `Published3.LocalMod.hasKernel`, `Published3.LocalMod.hasCokernel`
* `Published3.LocalMod.isIso_coimageImageComparison`
-/

universe v u

namespace Published3.LocalMod

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory
open TensorCat TensorCat.LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  [Preadditive C] [MonoidalPreadditive C] {M N : LocalMod A} (f : M ⟶ N)

section Kernel

variable [HasKernel f.1]

/-- The kernel of a morphism of local modules: the kernel of the underlying morphism, on which the
algebra acts as on the source. -/
noncomputable def kernelMod : LocalMod A where
  X := kernel f.1
  act := kernel.lift f.1 (kernel.ι f.1 ▷ A ≫ M.act) (by
    rw [Category.assoc, f.2, ← comp_whiskerRight_assoc, kernel.condition]
    simp)
  act_one := by
    rw [← cancel_mono (kernel.ι f.1), Category.assoc, kernel.lift_ι, whisker_exchange_assoc,
      M.act_one, rightUnitor_naturality]
  act_mul := by
    rw [← cancel_mono (kernel.ι f.1)]
    simp only [Category.assoc, kernel.lift_ι]
    rw [← comp_whiskerRight_assoc, kernel.lift_ι, comp_whiskerRight, Category.assoc,
      whisker_exchange_assoc, M.act_mul, associator_inv_naturality_left_assoc]
  act_local := by
    rw [← cancel_mono (kernel.ι f.1)]
    simp only [Category.assoc, kernel.lift_ι]
    rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc, M.act_local]

/-- The inclusion of the kernel. -/
noncomputable def kernelι : kernelMod f ⟶ M :=
  ⟨kernel.ι f.1, kernel.lift_ι _ _ _⟩

theorem kernelι_comp : kernelι f ≫ f = 0 :=
  hom_ext (kernel.condition f.1)

variable {f} in
/-- A morphism of local modules that is annihilated by `f` factors through the kernel of `f`. -/
noncomputable def kernelLift {L : LocalMod A} (g : L ⟶ M) (hg : g ≫ f = 0) : L ⟶ kernelMod f :=
  have hg' : g.1 ≫ f.1 = 0 := congrArg Subtype.val hg
  ⟨kernel.lift f.1 g.1 hg', (cancel_mono (kernel.ι f.1)).1 <|
    calc
      (L.act ≫ kernel.lift f.1 g.1 hg') ≫ kernel.ι f.1 = L.act ≫ g.1 := by
        rw [Category.assoc, kernel.lift_ι]
      _ = kernel.lift f.1 g.1 hg' ▷ A ≫ kernel.ι f.1 ▷ A ≫ M.act := by
        rw [← comp_whiskerRight_assoc, kernel.lift_ι, g.2]
      _ = kernel.lift f.1 g.1 hg' ▷ A ≫ (kernelMod f).act ≫ kernel.ι f.1 :=
        congrArg (kernel.lift f.1 g.1 hg' ▷ A ≫ ·) (kernelι f).2.symm
      _ = _ := (Category.assoc _ _ _).symm⟩

/-- The kernel of the underlying morphism is the kernel of the morphism of local modules. -/
noncomputable def isLimitKernelFork : IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  KernelFork.IsLimit.ofι _ _ (fun g hg => kernelLift g hg)
    (fun g hg => hom_ext (kernel.lift_ι f.1 g.1 (congrArg Subtype.val hg)))
    (fun g hg _ hm => hom_ext ((cancel_mono (kernel.ι f.1)).1
      ((congrArg Subtype.val hm).trans
        (kernel.lift_ι f.1 g.1 (congrArg Subtype.val hg)).symm)))

/-- A morphism of local modules has a kernel when the underlying morphism has one. -/
theorem hasKernel : HasKernel f :=
  ⟨⟨_, isLimitKernelFork f⟩⟩

end Kernel

section Cokernel

variable [PreservesFiniteColimits (tensorRight A)]

omit [BraidedCategory C] [MonObj A] [Preadditive C] [MonoidalPreadditive C] in
/-- Epimorphisms stay epimorphisms after tensoring with the algebra. -/
theorem epi_whiskerRight_algebra {X Y : C} (g : X ⟶ Y) [Epi g] : Epi (g ▷ A) :=
  (tensorRight A).map_epi g

variable [HasCokernel f.1]

/-- The action of the algebra on the cokernel of a morphism of local modules. -/
noncomputable def cokernelAct : cokernel f.1 ⊗ A ⟶ cokernel f.1 :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorRight A) f.1).desc
    (CokernelCofork.ofπ (N.act ≫ cokernel.π f.1) (by
      change f.1 ▷ A ≫ _ = 0
      rw [← Category.assoc, ← f.2, Category.assoc, cokernel.condition, comp_zero]))

@[reassoc]
theorem whiskerRight_cokernelAct :
    cokernel.π f.1 ▷ A ≫ cokernelAct f = N.act ≫ cokernel.π f.1 :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorRight A) f.1).fac _
    WalkingParallelPair.one

/-- The cokernel of a morphism of local modules: the cokernel of the underlying morphism, with the
action induced by that on the target. -/
noncomputable def cokernelMod : LocalMod A where
  X := cokernel f.1
  act := cokernelAct f
  act_one := by
    have h : Epi (cokernel.π f.1 ▷ 𝟙_ C) := by
      rw [whiskerRight_id]
      infer_instance
    rw [← cancel_epi (cokernel.π f.1 ▷ 𝟙_ C), ← whisker_exchange_assoc, whiskerRight_cokernelAct,
      ← Category.assoc, N.act_one, rightUnitor_naturality]
  act_mul := by
    have h₁ : Epi (cokernel.π f.1 ▷ A) := epi_whiskerRight_algebra _
    have h₂ : Epi (cokernel.π f.1 ▷ A ▷ A) := epi_whiskerRight_algebra _
    have h : Epi (cokernel.π f.1 ▷ (A ⊗ A)) := by
      rw [whiskerRight_tensor]
      infer_instance
    rw [← cancel_epi (cokernel.π f.1 ▷ (A ⊗ A)), ← whisker_exchange_assoc,
      whiskerRight_cokernelAct, ← Category.assoc, N.act_mul, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, whiskerRight_cokernelAct]
    simp only [comp_whiskerRight, Category.assoc, whiskerRight_cokernelAct]
  act_local := by
    have h₁ : Epi (cokernel.π f.1 ▷ A) := epi_whiskerRight_algebra _
    rw [← cancel_epi (cokernel.π f.1 ▷ A), braiding_naturality_left_assoc,
      braiding_naturality_right_assoc, whiskerRight_cokernelAct, ← Category.assoc, ← Category.assoc,
      Category.assoc (β_ N.X A).hom, N.act_local]

/-- The projection to the cokernel. -/
noncomputable def cokernelπ : N ⟶ cokernelMod f :=
  ⟨cokernel.π f.1, (whiskerRight_cokernelAct f).symm⟩

theorem comp_cokernelπ : f ≫ cokernelπ f = 0 :=
  hom_ext (cokernel.condition f.1)

variable {f} in
/-- A morphism of local modules that annihilates `f` factors through the cokernel of `f`. -/
noncomputable def cokernelDesc {L : LocalMod A} (g : N ⟶ L) (hg : f ≫ g = 0) : cokernelMod f ⟶ L :=
  have hg' : f.1 ≫ g.1 = 0 := congrArg Subtype.val hg
  ⟨cokernel.desc f.1 g.1 hg', by
    have h₁ : Epi (cokernel.π f.1 ▷ A) := epi_whiskerRight_algebra _
    refine (cancel_epi (cokernel.π f.1 ▷ A)).1 ?_
    have h₂ : cokernel.π f.1 ▷ A ≫ cokernel.desc f.1 g.1 hg' ▷ A ≫ L.act = N.act ≫ g.1 := by
      rw [← comp_whiskerRight_assoc, cokernel.π_desc, g.2]
    exact (whiskerRight_cokernelAct_assoc f _).trans
      ((congrArg (N.act ≫ ·) (cokernel.π_desc f.1 g.1 hg')).trans h₂.symm)⟩

/-- The cokernel of the underlying morphism is the cokernel of the morphism of local modules. -/
noncomputable def isColimitCokernelCofork :
    IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _ (fun g hg => cokernelDesc g hg)
    (fun g hg => hom_ext (cokernel.π_desc f.1 g.1 (congrArg Subtype.val hg)))
    (fun g hg _ hm => hom_ext ((cancel_epi (cokernel.π f.1)).1
      ((congrArg Subtype.val hm).trans
        (cokernel.π_desc f.1 g.1 (congrArg Subtype.val hg)).symm)))

/-- A morphism of local modules has a cokernel when the underlying morphism has one. -/
theorem hasCokernel : HasCokernel f :=
  ⟨⟨_, isColimitCokernelCofork f⟩⟩

end Cokernel

section Comparison

variable (A) in
instance preservesZeroMorphisms_forget : (forget A).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The forgetful functor preserves kernels. -/
theorem preservesKernel_forget [HasKernel f.1] :
    PreservesLimit (parallelPair f 0) (forget A) := by
  refine preservesLimit_of_preserves_limit_cone (isLimitKernelFork f) ?_
  exact (KernelFork.isLimitMapConeEquiv _ (forget A)).symm (kernelIsKernel f.1)

/-- The forgetful functor preserves cokernels. -/
theorem preservesCokernel_forget [PreservesFiniteColimits (tensorRight A)] [HasCokernel f.1] :
    PreservesColimit (parallelPair f 0) (forget A) := by
  refine preservesColimit_of_preserves_colimit_cocone (isColimitCokernelCofork f) ?_
  exact (CokernelCofork.isColimitMapCoconeEquiv _ (forget A)).symm (cokernelIsCokernel f.1)

end Comparison

section Abelian

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  [Abelian C] [MonoidalPreadditive C] [PreservesFiniteColimits (tensorRight A)]

omit [PreservesFiniteColimits (tensorRight A)] in
variable (A) in
/-- The category of local modules has kernels. -/
theorem hasKernels : HasKernels (LocalMod A) :=
  ⟨fun f => hasKernel f⟩

variable (A) in
/-- The category of local modules has cokernels. -/
theorem hasCokernels : HasCokernels (LocalMod A) :=
  ⟨fun f => hasCokernel f⟩

omit [PreservesFiniteColimits (tensorRight A)] in
variable (A) in
/-- The category of local modules has finite products. -/
theorem hasFiniteProducts : HasFiniteProducts (LocalMod A) :=
  have := Abelian.hasFiniteBiproducts (C := C)
  have := hasFiniteBiproducts A
  inferInstance

/-- The coimage of a morphism of local modules is its image. -/
theorem isIso_coimageImageComparison [HasKernels (LocalMod A)] [HasCokernels (LocalMod A)]
    {M N : LocalMod A} (f : M ⟶ N) : IsIso (Abelian.coimageImageComparison f) := by
  have h (M N : LocalMod A) (g : M ⟶ N) : PreservesLimit (parallelPair g 0) (forget A) :=
    preservesKernel_forget g
  have h' (M N : LocalMod A) (g : M ⟶ N) : PreservesColimit (parallelPair g 0) (forget A) :=
    preservesCokernel_forget g
  have e := Abelian.PreservesCoimageImageComparison.iso (forget A) f
  have h₁ : IsIso ((forget A).map (Abelian.coimageImageComparison f)) :=
    (MorphismProperty.isomorphisms C).arrow_mk_iso_iff e |>.2
      (inferInstanceAs (IsIso (Abelian.coimageImageComparison ((forget A).map f))))
  have h₂ : IsIso (Abelian.coimageImageComparison f).1 := h₁
  exact (isoMk (asIso (Abelian.coimageImageComparison f).1)
    (Abelian.coimageImageComparison f).2).isIso_hom

end Abelian

end Published3.LocalMod
