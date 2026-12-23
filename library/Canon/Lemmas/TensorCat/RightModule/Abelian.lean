/-
The category of right modules over an algebra in an abelian monoidal category.
-/
import Canon.TensorCat.RightModule
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Right modules over an algebra form an abelian category

If `C` is an abelian monoidal category, `A` an algebra in it and `- ⊗ A` preserves cokernels,
the right `A`-modules form an abelian category (EGNO Exercise 7.8.7): kernels and cokernels of
module maps are those of the underlying morphisms.

* `TensorCat.RightMod.nonempty_abelian`: the category of right modules is abelian.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ZeroObject

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
  {A : C} [MonObj A]

/-- The forgetful functor sends a vanishing composite to a vanishing composite. -/
theorem val_comp_eq_zero {M N K : RightMod A} {f : M ⟶ N} {g : N ⟶ K}
    (h : f ≫ g = 0) : f.1 ≫ g.1 = 0 :=
  congrArg Subtype.val h

/-- The kernel of the underlying morphism of a module map, as a module. -/
noncomputable abbrev kernelMod {M N : RightMod A} (f : M ⟶ N) : RightMod A where
  X := kernel f.1
  act := kernel.lift f.1 (kernel.ι f.1 ▷ A ≫ M.act) (by
    rw [Category.assoc, f.2, ← comp_whiskerRight_assoc, kernel.condition,
      MonoidalPreadditive.zero_whiskerRight, zero_comp])
  act_one := by
    rw [← cancel_mono (kernel.ι f.1), Category.assoc, kernel.lift_ι, whisker_exchange_assoc,
      M.act_one, rightUnitor_naturality]
  act_mul := by
    rw [← cancel_mono (kernel.ι f.1)]
    simp only [Category.assoc, kernel.lift_ι]
    rw [whisker_exchange_assoc, M.act_mul, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, kernel.lift_ι]

/-- The inclusion of the kernel module. -/
noncomputable abbrev kernelInto {M N : RightMod A} (f : M ⟶ N) : kernelMod f ⟶ M :=
  ⟨kernel.ι f.1, kernel.lift_ι f.1 _ _⟩

/-- The inclusion of the kernel module is killed by the map. -/
theorem kernelInto_comp {M N : RightMod A} (f : M ⟶ N) : kernelInto f ≫ f = 0 :=
  hom_ext (kernel.condition f.1)

/-- The kernel module is a kernel in the category of modules. -/
noncomputable def kernelModIsLimit {M N : RightMod A} (f : M ⟶ N) :
    IsLimit (KernelFork.ofι (kernelInto f) (kernelInto_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g h => ⟨kernel.lift f.1 g.1 (val_comp_eq_zero h), by
      rw [← cancel_mono (kernel.ι f.1)]
      simp only [Category.assoc, kernel.lift_ι]
      rw [← comp_whiskerRight_assoc, kernel.lift_ι]
      exact g.2⟩)
    (fun g h => hom_ext (kernel.lift_ι f.1 g.1 (val_comp_eq_zero h)))
    fun g h m hm => hom_ext ((cancel_mono (kernel.ι f.1)).1
      ((congrArg Subtype.val hm).trans (kernel.lift_ι f.1 g.1 (val_comp_eq_zero h)).symm))

variable [∀ (X Y : C) (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (tensorRight A)]

omit [MonoidalPreadditive C] [MonObj A] in
/-- Whiskering a cokernel projection with the algebra gives an epimorphism. -/
theorem epi_cokernel_whiskerRight {X Y : C} (f : X ⟶ Y) : Epi (cokernel.π f ▷ A) :=
  inferInstanceAs (Epi ((tensorRight A).map (cokernel.π f)))

/-- Tensoring with the algebra keeps epimorphisms. -/
theorem preservesEpimorphisms_tensorRight (A : C)
    [∀ (X Y : C) (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (tensorRight A)] :
    (tensorRight A).PreservesEpimorphisms := by
  refine ⟨fun {X Y} f _ => ?_⟩
  refine Preadditive.epi_of_cokernel_zero ?_
  have h : cokernel.π f = 0 := cokernel.π_of_epi f
  rw [← PreservesCokernel.π_iso_hom, h, Functor.map_zero, zero_comp]

/-- The action on the cokernel of the underlying morphism of a module map. -/
noncomputable def cokernelAct {M N : RightMod A} (f : M ⟶ N) :
    cokernel f.1 ⊗ A ⟶ cokernel f.1 :=
  (PreservesCokernel.iso (tensorRight A) f.1).hom ≫
    cokernel.desc ((tensorRight A).map f.1) (N.act ≫ cokernel.π f.1) (by
      change f.1 ▷ A ≫ N.act ≫ cokernel.π f.1 = 0
      rw [← Category.assoc, ← f.2, Category.assoc, cokernel.condition, comp_zero])

/-- The projection to the cokernel carries the action to the action. -/
theorem π_cokernelAct {M N : RightMod A} (f : M ⟶ N) :
    cokernel.π f.1 ▷ A ≫ cokernelAct f = N.act ≫ cokernel.π f.1 := by
  rw [cokernelAct]
  change (tensorRight A).map (cokernel.π f.1) ≫ _ = _
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

/-- The cokernel of the underlying morphism of a module map, as a module. -/
noncomputable abbrev cokernelMod {M N : RightMod A} (f : M ⟶ N) : RightMod A where
  X := cokernel f.1
  act := cokernelAct f
  act_one := by
    have h : cokernel.π f.1 ▷ 𝟙_ C ≫ cokernel f.1 ◁ η[A] ≫ cokernelAct f =
        cokernel.π f.1 ▷ 𝟙_ C ≫ (ρ_ (cokernel f.1)).hom := by
      rw [← whisker_exchange_assoc, π_cokernelAct, ← Category.assoc, N.act_one,
        rightUnitor_naturality]
    have : Epi (cokernel.π f.1 ▷ 𝟙_ C) := by
      rw [whiskerRight_id]
      infer_instance
    exact (cancel_epi _).1 h
  act_mul := by
    have := epi_cokernel_whiskerRight (A := A) f.1
    have : Epi (cokernel.π f.1 ▷ (A ⊗ A)) := by
      have := preservesEpimorphisms_tensorRight (C := C) A
      have : Epi (cokernel.π f.1 ▷ A ▷ A) :=
        inferInstanceAs (Epi ((tensorRight A).map ((tensorRight A).map (cokernel.π f.1))))
      rw [whiskerRight_tensor]
      infer_instance
    rw [← cancel_epi (cokernel.π f.1 ▷ (A ⊗ A)), ← whisker_exchange_assoc, π_cokernelAct,
      ← Category.assoc, N.act_mul, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, π_cokernelAct, comp_whiskerRight]
    simp only [Category.assoc, π_cokernelAct]

/-- The projection to the cokernel module. -/
noncomputable abbrev ontoCokernel {M N : RightMod A} (f : M ⟶ N) : N ⟶ cokernelMod f :=
  ⟨cokernel.π f.1, (π_cokernelAct f).symm⟩

/-- The map is killed by the projection to the cokernel module. -/
theorem comp_ontoCokernel {M N : RightMod A} (f : M ⟶ N) : f ≫ ontoCokernel f = 0 :=
  hom_ext (cokernel.condition f.1)

/-- The cokernel module is a cokernel in the category of modules. -/
noncomputable def cokernelModIsColimit {M N : RightMod A} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ (ontoCokernel f) (comp_ontoCokernel f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g h => ⟨cokernel.desc f.1 g.1 (val_comp_eq_zero h), by
      have := epi_cokernel_whiskerRight (A := A) f.1
      rw [← cancel_epi (cokernel.π f.1 ▷ A), ← Category.assoc, π_cokernelAct, Category.assoc,
        cokernel.π_desc, ← comp_whiskerRight_assoc, cokernel.π_desc]
      exact g.2⟩)
    (fun g h => hom_ext (cokernel.π_desc f.1 g.1 (val_comp_eq_zero h)))
    fun g h m hm => hom_ext ((cancel_epi (cokernel.π f.1)).1
      ((congrArg Subtype.val hm).trans (cokernel.π_desc f.1 g.1 (val_comp_eq_zero h)).symm))

omit [∀ (X Y : C) (f : X ⟶ Y), PreservesColimit (parallelPair f 0) (tensorRight A)] in
/-- A monomorphism of modules is one of underlying objects. -/
theorem mono_val {M N : RightMod A} (f : M ⟶ N) [Mono f] : Mono f.1 :=
  Preadditive.mono_of_kernel_zero (congrArg Subtype.val
    (zero_of_comp_mono f (kernelInto_comp f)))

/-- An epimorphism of modules is one of underlying objects. -/
theorem epi_val {M N : RightMod A} (f : M ⟶ N) [Epi f] : Epi f.1 :=
  Preadditive.epi_of_cokernel_zero (congrArg Subtype.val
    (zero_of_epi_comp f (comp_ontoCokernel f)))

/-- Right modules over an algebra of an abelian monoidal category, tensoring with which
preserves cokernels, form an abelian category. -/
theorem nonempty_abelian : Nonempty (Abelian (RightMod A)) := by
  have : HasKernels (RightMod A) := ⟨fun f => HasLimit.mk ⟨_, kernelModIsLimit f⟩⟩
  have : HasCokernels (RightMod A) := ⟨fun f => HasColimit.mk ⟨_, cokernelModIsColimit f⟩⟩
  let Z : RightMod A :=
    { X := 0
      act := 0
      act_one := (isZero_zero C).eq_of_tgt _ _
      act_mul := (isZero_zero C).eq_of_tgt _ _ }
  have hZ : IsZero Z :=
    (IsZero.iff_id_eq_zero Z).2 (hom_ext ((isZero_zero C).eq_of_src _ _))
  have : HasZeroObject (RightMod A) := ⟨⟨Z, hZ⟩⟩
  have hsum : ∀ M N : RightMod A, HasBinaryBiproduct M N := fun M N => by
    let S : RightMod A :=
      { X := M.X ⊞ N.X
        act := biprod.lift (biprod.fst ▷ A ≫ M.act) (biprod.snd ▷ A ≫ N.act)
        act_one := by
          apply biprod.hom_ext <;>
            simp [whisker_exchange_assoc, M.act_one, N.act_one]
        act_mul := by
          apply biprod.hom_ext
          · simp only [Category.assoc, biprod.lift_fst]
            rw [whisker_exchange_assoc, M.act_mul, associator_inv_naturality_left_assoc,
              ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, biprod.lift_fst]
          · simp only [Category.assoc, biprod.lift_snd]
            rw [whisker_exchange_assoc, N.act_mul, associator_inv_naturality_left_assoc,
              ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, biprod.lift_snd] }
    refine HasBinaryBiproduct.mk
      { bicone :=
          { pt := S
            fst := ⟨biprod.fst, by simp [S]⟩
            snd := ⟨biprod.snd, by simp [S]⟩
            inl := ⟨biprod.inl, by
              apply biprod.hom_ext <;> simp [S, ← comp_whiskerRight_assoc]⟩
            inr := ⟨biprod.inr, by
              apply biprod.hom_ext <;> simp [S, ← comp_whiskerRight_assoc]⟩
            inl_fst := hom_ext biprod.inl_fst
            inl_snd := hom_ext biprod.inl_snd
            inr_fst := hom_ext biprod.inr_fst
            inr_snd := hom_ext biprod.inr_snd }
        isBilimit := isBinaryBilimitOfTotal _ (hom_ext biprod.total) }
  have : HasBinaryBiproducts (RightMod A) := ⟨hsum⟩
  have : HasBinaryProducts (RightMod A) := inferInstance
  have : HasTerminal (RightMod A) := HasZeroObject.hasTerminal
  have : HasFiniteProducts (RightMod A) := hasFiniteProducts_of_has_binary_and_terminal
  refine ⟨{ normalMonoOfMono := fun {M N} f _ => ⟨?_⟩, normalEpiOfEpi := fun {M N} f _ => ⟨?_⟩ }⟩
  · have := mono_val f
    exact
      { Z := cokernelMod f
        g := ontoCokernel f
        w := comp_ontoCokernel f
        isLimit := KernelFork.IsLimit.ofι' f (comp_ontoCokernel f) fun {W} g h =>
          ⟨⟨Abelian.monoLift f.1 g.1 (val_comp_eq_zero h), by
              rw [← cancel_mono f.1, Category.assoc, Category.assoc, Abelian.monoLift_comp, f.2,
                ← comp_whiskerRight_assoc, Abelian.monoLift_comp]
              exact g.2⟩,
            hom_ext (Abelian.monoLift_comp f.1 g.1 (val_comp_eq_zero h))⟩ }
  · have := epi_val f
    have := preservesEpimorphisms_tensorRight (C := C) A
    have : Epi (f.1 ▷ A) := inferInstanceAs (Epi ((tensorRight A).map f.1))
    exact
      { W := kernelMod f
        g := kernelInto f
        w := kernelInto_comp f
        isColimit := CokernelCofork.IsColimit.ofπ' f (kernelInto_comp f) fun {W} g h =>
          ⟨⟨Abelian.epiDesc f.1 g.1 (val_comp_eq_zero h), by
              rw [← cancel_epi (f.1 ▷ A), ← Category.assoc, ← f.2, Category.assoc,
                Abelian.comp_epiDesc, ← comp_whiskerRight_assoc, Abelian.comp_epiDesc]
              exact g.2⟩,
            hom_ext (Abelian.comp_epiDesc f.1 g.1 (val_comp_eq_zero h))⟩ }

end TensorCat.RightMod
