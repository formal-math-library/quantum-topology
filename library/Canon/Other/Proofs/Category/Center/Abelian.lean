import Canon.Other.Proofs.Category.Center.Rigid
import Canon.Other.Proofs.Lemmas.Category.TensorExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# The Drinfeld centre of an abelian monoidal category is abelian

If tensoring with every object is exact, kernels, cokernels and finite direct sums of objects of
the centre carry half-braidings. This applies to rigid categories, where tensoring with an object
has adjoints on both sides.
-/

open CategoryTheory MonoidalCategory Limits ZeroObject

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace DrinfeldCenter

section

variable {X A : C} (b : HalfBraiding X) (e : ∀ U, A ⊗ U ≅ U ⊗ A)

/-- A half-braiding on a subobject of an object with a half-braiding. -/
noncomputable def halfBraidingOfMono (m : A ⟶ X) [∀ U : C, Mono (U ◁ m)]
    (he : ∀ U, (e U).hom ≫ U ◁ m = m ▷ U ≫ (b.β U).hom) : HalfBraiding A where
  β := e
  monoidal U V := by
    rw [← cancel_mono ((U ⊗ V) ◁ m), he]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (e U).hom ▷ V ⊗≫ U ◁ ((e V).hom ≫ V ◁ m) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((e U).hom ≫ U ◁ m) ▷ V ⊗≫ U ◁ (b.β V).hom ⊗≫ 𝟙 _ := by rw [he]; monoidal
      _ = _ := by rw [he, b.monoidal]; monoidal
  naturality {U V} f := by
    rw [← cancel_mono (V ◁ m), Category.assoc, he, Category.assoc, ← whisker_exchange,
      whisker_exchange_assoc, b.naturality, ← reassoc_of% (he U)]

theorem comm_of_mono (m : A ⟶ X) [∀ U : C, Mono (U ◁ m)]
    (he : ∀ U, (e U).hom ≫ U ◁ m = m ▷ U ≫ (b.β U).hom) {W : C} (b' : HalfBraiding W) (g : W ⟶ A)
    (g' : W ⟶ X) (hg : g ≫ m = g') (U : C)
    (h : g' ▷ U ≫ (b.β U).hom = (b'.β U).hom ≫ U ◁ g') :
    g ▷ U ≫ (e U).hom = (b'.β U).hom ≫ U ◁ g := by
  rw [← cancel_mono (U ◁ m), Category.assoc, he, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc, hg, h]

/-- A half-braiding on a quotient of an object with a half-braiding. -/
noncomputable def halfBraidingOfEpi (p : X ⟶ A) [∀ U : C, Epi (p ▷ U)]
    (he : ∀ U, p ▷ U ≫ (e U).hom = (b.β U).hom ≫ U ◁ p) : HalfBraiding A where
  β := e
  monoidal U V := by
    rw [← cancel_epi (p ▷ (U ⊗ V)), he]
    symm
    calc
      _ = 𝟙 _ ⊗≫ (p ▷ U ≫ (e U).hom) ▷ V ⊗≫ U ◁ (e V).hom ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (b.β U).hom ▷ V ⊗≫ U ◁ (p ▷ V ≫ (e V).hom) ⊗≫ 𝟙 _ := by rw [he]; monoidal
      _ = _ := by rw [he, b.monoidal]; monoidal
  naturality {U V} f := by
    rw [← cancel_epi (p ▷ U), ← whisker_exchange_assoc, he, reassoc_of% (he U),
      whisker_exchange, b.naturality_assoc]

theorem comm_of_epi (p : X ⟶ A) [∀ U : C, Epi (p ▷ U)]
    (he : ∀ U, p ▷ U ≫ (e U).hom = (b.β U).hom ≫ U ◁ p) {W : C} (b' : HalfBraiding W) (g : A ⟶ W)
    (g' : X ⟶ W) (hg : p ≫ g = g') (U : C)
    (h : g' ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ g') :
    g ▷ U ≫ (b'.β U).hom = (e U).hom ≫ U ◁ g := by
  rw [← cancel_epi (p ▷ U), reassoc_of% (he U), ← comp_whiskerRight_assoc, hg, h, ← hg,
    MonoidalCategory.whiskerLeft_comp]

/-- A morphism intertwining a half-braiding with crossings intertwines it with the composite
crossing past a tensor product. -/
theorem incl_monoidal {A P : C} (a : HalfBraiding A) (c : ∀ U, P ⊗ U ≅ U ⊗ P) (i : A ⟶ P)
    (h : ∀ U, i ▷ U ≫ (c U).hom = (a.β U).hom ≫ U ◁ i) (U V : C) :
    i ▷ (U ⊗ V) ≫ (α_ _ _ _).inv ≫ (c U).hom ▷ V ≫ (α_ _ _ _).hom ≫ U ◁ (c V).hom ≫
      (α_ _ _ _).inv = (a.β (U ⊗ V)).hom ≫ (U ⊗ V) ◁ i := by
  calc
    _ = 𝟙 _ ⊗≫ (i ▷ U ≫ (c U).hom) ▷ V ⊗≫ U ◁ (c V).hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a.β U).hom ▷ V ⊗≫ U ◁ (i ▷ V ≫ (c V).hom) ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [h, a.monoidal]; monoidal

end

variable [Abelian C] [MonoidalPreadditive C]

section Kernels

variable {X Y : DrinfeldCenter C} (f : X ⟶ Y)

/-- The composite that defines the crossing of a kernel or cokernel past an object vanishes. -/
theorem kernel_condition_right (U : C) :
    (kernel.ι f.f ▷ U ≫ (X.2.β U).hom) ≫ U ◁ f.f = 0 := by
  rw [Category.assoc, ← f.comm, ← comp_whiskerRight_assoc, kernel.condition,
    show (0 : kernel f.f ⟶ Y.1) ▷ U = 0 from (tensorRight U).map_zero _ _, zero_comp]

/-- The composite that defines the crossing of a kernel or cokernel past an object vanishes. -/
theorem kernel_condition_left (U : C) :
    (U ◁ kernel.ι f.f ≫ (X.2.β U).inv) ≫ f.f ▷ U = 0 := by
  have h : (X.2.β U).inv ≫ f.f ▷ U = U ◁ f.f ≫ (Y.2.β U).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, f.comm]
  rw [Category.assoc, h, ← MonoidalCategory.whiskerLeft_comp_assoc, kernel.condition,
    show U ◁ (0 : kernel f.f ⟶ Y.1) = 0 from (tensorLeft U).map_zero _ _, zero_comp]

variable [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)]

/-- The half-braiding isomorphisms on the kernel of a morphism of the centre. -/
noncomputable def kernelCrossing (U : C) : kernel f.f ⊗ U ≅ U ⊗ kernel f.f where
  hom := (isLimitOfHasKernelOfPreservesLimit (tensorLeft U) f.f).lift
    (KernelFork.ofι _ (kernel_condition_right f U))
  inv := (isLimitOfHasKernelOfPreservesLimit (tensorRight U) f.f).lift
    (KernelFork.ofι _ (kernel_condition_left f U))
  hom_inv_id := by
    apply Fork.IsLimit.hom_ext (isLimitOfHasKernelOfPreservesLimit (tensorRight U) f.f)
    rw [Category.assoc, Fork.IsLimit.lift_ι]
    simp only [Fork.ι_ofι]
    rw [← Category.assoc]
    erw [Fork.IsLimit.lift_ι]
    simp
  inv_hom_id := by
    apply Fork.IsLimit.hom_ext (isLimitOfHasKernelOfPreservesLimit (tensorLeft U) f.f)
    rw [Category.assoc, Fork.IsLimit.lift_ι]
    simp only [Fork.ι_ofι]
    rw [← Category.assoc]
    erw [Fork.IsLimit.lift_ι]
    simp

theorem kernelCrossing_hom_ι (U : C) :
    (kernelCrossing f U).hom ≫ U ◁ kernel.ι f.f = kernel.ι f.f ▷ U ≫ (X.2.β U).hom :=
  Fork.IsLimit.lift_ι (isLimitOfHasKernelOfPreservesLimit (tensorLeft U) f.f)

/-- The kernel of a morphism of the centre. -/
noncomputable def kernelObj : DrinfeldCenter C :=
  haveI : ∀ U : C, Mono (U ◁ kernel.ι f.f) := fun U =>
    (tensorLeft U).map_mono (kernel.ι f.f)
  ⟨kernel f.f, halfBraidingOfMono X.2 (kernelCrossing f) (kernel.ι f.f)
    (kernelCrossing_hom_ι f)⟩

/-- The inclusion of the kernel of a morphism of the centre. -/
noncomputable def kernelι : kernelObj f ⟶ X :=
  ⟨kernel.ι f.f, fun U => (kernelCrossing_hom_ι f U).symm⟩

theorem kernelι_comp : kernelι f ≫ f = 0 :=
  hom_ext (kernel.condition f.f)

/-- The lift of a morphism of the centre to a kernel. -/
noncomputable def kernelLift {W : DrinfeldCenter C} (g : W ⟶ X) (h : g ≫ f = 0) :
    W ⟶ kernelObj f :=
  ⟨kernel.lift f.f g.f (congrArg (fun t => t.f) h), fun U =>
    haveI : ∀ V : C, Mono (V ◁ kernel.ι f.f) := fun V =>
      (tensorLeft V).map_mono (kernel.ι f.f)
    comm_of_mono X.2 (kernelCrossing f) (kernel.ι f.f) (kernelCrossing_hom_ι f) W.2 _ g.f
      (kernel.lift_ι _ _ _) U (g.comm U)⟩

instance : HasKernel f :=
  HasLimit.mk
    { cone := KernelFork.ofι (kernelι f) (kernelι_comp f)
      isLimit := Fork.IsLimit.mk' _ fun s =>
        ⟨kernelLift f s.ι (KernelFork.condition s), hom_ext (kernel.lift_ι _ _ _),
          fun hm => hom_ext <| equalizer.hom_ext <|
            (congrArg (fun g => g.f) hm).trans (kernel.lift_ι _ _ _).symm⟩ }

instance : HasKernels (DrinfeldCenter C) where

/-- A monomorphism of the centre is a monomorphism in `C`. -/
theorem mono_f [Mono f] : Mono f.f := by
  have h : kernelι f = 0 := zero_of_comp_mono f (kernelι_comp f)
  exact Preadditive.mono_of_kernel_zero (congrArg (fun g => g.f) h)

omit [MonoidalPreadditive C] [∀ U : C, PreservesFiniteLimits (tensorRight U)] in
/-- A lift in `C` of a morphism of the centre along a monomorphism is a morphism of the centre. -/
theorem monoLift_comm [Mono f.f] {W : DrinfeldCenter C} (g : W ⟶ Y)
    (h : g.f ≫ cokernel.π f.f = 0) (U : C) :
    Abelian.monoLift f.f g.f h ▷ U ≫ (X.2.β U).hom =
      (W.2.β U).hom ≫ U ◁ Abelian.monoLift f.f g.f h :=
  haveI : ∀ V : C, Mono (V ◁ f.f) := fun V => (tensorLeft V).map_mono f.f
  comm_of_mono Y.2 X.2.β f.f (fun V => (f.comm V).symm) W.2 _ g.f
    (Abelian.monoLift_comp _ _ _) U (g.comm U)

end Kernels

section Cokernels

variable {X Y : DrinfeldCenter C} (f : X ⟶ Y)

/-- The composite that defines the crossing of a kernel or cokernel past an object vanishes. -/
theorem cokernel_condition_right (U : C) :
    f.f ▷ U ≫ (Y.2.β U).hom ≫ U ◁ cokernel.π f.f = 0 := by
  rw [reassoc_of% (f.comm U), ← MonoidalCategory.whiskerLeft_comp, cokernel.condition,
    show U ◁ (0 : X.1 ⟶ cokernel f.f) = 0 from (tensorLeft U).map_zero _ _, comp_zero]

/-- The composite that defines the crossing of a kernel or cokernel past an object vanishes. -/
theorem cokernel_condition_left (U : C) :
    U ◁ f.f ≫ (Y.2.β U).inv ≫ cokernel.π f.f ▷ U = 0 := by
  have h : U ◁ f.f ≫ (Y.2.β U).inv = (X.2.β U).inv ≫ f.f ▷ U := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, f.comm]
  rw [reassoc_of% h, ← comp_whiskerRight, cokernel.condition,
    show (0 : X.1 ⟶ cokernel f.f) ▷ U = 0 from (tensorRight U).map_zero _ _, comp_zero]

variable [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

/-- The forward half-braiding on the cokernel of a morphism of the centre. -/
noncomputable def cokernelCrossingHom (U : C) : cokernel f.f ⊗ U ⟶ U ⊗ cokernel f.f :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorRight U) f.f).desc
    (CokernelCofork.ofπ _ (cokernel_condition_right f U))

/-- The backward half-braiding on the cokernel of a morphism of the centre. -/
noncomputable def cokernelCrossingInv (U : C) : U ⊗ cokernel f.f ⟶ cokernel f.f ⊗ U :=
  (isColimitOfHasCokernelOfPreservesColimit (tensorLeft U) f.f).desc
    (CokernelCofork.ofπ _ (cokernel_condition_left f U))

omit [∀ U : C, PreservesFiniteColimits (tensorLeft U)] in
/-- The crossing of a cokernel restricts to that of the object it is a quotient of. -/
theorem π_cokernelCrossingHom (U : C) :
    cokernel.π f.f ▷ U ≫ cokernelCrossingHom f U = (Y.2.β U).hom ≫ U ◁ cokernel.π f.f :=
  Cofork.IsColimit.π_desc (isColimitOfHasCokernelOfPreservesColimit (tensorRight U) f.f)

omit [∀ U : C, PreservesFiniteColimits (tensorRight U)] in
/-- The crossing of a cokernel restricts to that of the object it is a quotient of. -/
theorem π_cokernelCrossingInv (U : C) :
    U ◁ cokernel.π f.f ≫ cokernelCrossingInv f U = (Y.2.β U).inv ≫ cokernel.π f.f ▷ U :=
  Cofork.IsColimit.π_desc (isColimitOfHasCokernelOfPreservesColimit (tensorLeft U) f.f)

/-- The half-braiding isomorphisms on the cokernel of a morphism of the centre. -/
noncomputable def cokernelCrossing (U : C) : cokernel f.f ⊗ U ≅ U ⊗ cokernel f.f where
  hom := cokernelCrossingHom f U
  inv := cokernelCrossingInv f U
  hom_inv_id := by
    have : Epi (cokernel.π f.f ▷ U) := (tensorRight U).map_epi (cokernel.π f.f)
    refine (cancel_epi (cokernel.π f.f ▷ U)).1 ?_
    erw [← Category.assoc, π_cokernelCrossingHom f U, Category.assoc,
      π_cokernelCrossingInv f U, Category.comp_id]
    simp
  inv_hom_id := by
    have : Epi (U ◁ cokernel.π f.f) := (tensorLeft U).map_epi (cokernel.π f.f)
    refine (cancel_epi (U ◁ cokernel.π f.f)).1 ?_
    erw [← Category.assoc, π_cokernelCrossingInv f U, Category.assoc,
      π_cokernelCrossingHom f U, Category.comp_id]
    simp

theorem cokernelCrossing_π (U : C) :
    cokernel.π f.f ▷ U ≫ (cokernelCrossing f U).hom =
      (Y.2.β U).hom ≫ U ◁ cokernel.π f.f :=
  Cofork.IsColimit.π_desc (isColimitOfHasCokernelOfPreservesColimit (tensorRight U) f.f)

/-- The cokernel of a morphism of the centre. -/
noncomputable def cokernelObj : DrinfeldCenter C :=
  haveI : ∀ U : C, Epi (cokernel.π f.f ▷ U) := fun U =>
    (tensorRight U).map_epi (cokernel.π f.f)
  ⟨cokernel f.f, halfBraidingOfEpi Y.2 (cokernelCrossing f) (cokernel.π f.f)
    (cokernelCrossing_π f)⟩

/-- The projection to the cokernel of a morphism of the centre. -/
noncomputable def cokernelπ : Y ⟶ cokernelObj f :=
  ⟨cokernel.π f.f, fun U => cokernelCrossing_π f U⟩

theorem comp_cokernelπ : f ≫ cokernelπ f = 0 :=
  hom_ext (cokernel.condition f.f)

/-- The descent of a morphism of the centre to a cokernel. -/
noncomputable def cokernelDesc {W : DrinfeldCenter C} (g : Y ⟶ W) (h : f ≫ g = 0) :
    cokernelObj f ⟶ W :=
  ⟨cokernel.desc f.f g.f (congrArg (fun t => t.f) h), fun U =>
    haveI : ∀ V : C, Epi (cokernel.π f.f ▷ V) := fun V =>
      (tensorRight V).map_epi (cokernel.π f.f)
    comm_of_epi Y.2 (cokernelCrossing f) (cokernel.π f.f) (cokernelCrossing_π f) W.2 _ g.f
      (cokernel.π_desc _ _ _) U (g.comm U)⟩

instance : HasCokernel f :=
  HasColimit.mk
    { cocone := CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)
      isColimit := Cofork.IsColimit.mk' _ fun s =>
        ⟨cokernelDesc f s.π (CokernelCofork.condition s), hom_ext (cokernel.π_desc _ _ _),
          fun hm => hom_ext <| coequalizer.hom_ext <|
            (congrArg (fun g => g.f) hm).trans (cokernel.π_desc _ _ _).symm⟩ }

instance : HasCokernels (DrinfeldCenter C) where

/-- An epimorphism of the centre is an epimorphism in `C`. -/
theorem epi_f [Epi f] : Epi f.f := by
  have h : cokernelπ f = 0 := zero_of_epi_comp f (comp_cokernelπ f)
  exact Preadditive.epi_of_cokernel_zero (congrArg (fun g => g.f) h)

omit [MonoidalPreadditive C] [∀ U : C, PreservesFiniteColimits (tensorLeft U)] in
/-- A descent in `C` of a morphism of the centre along an epimorphism is a morphism of the
centre. -/
theorem epiDesc_comm [Epi f.f] {W : DrinfeldCenter C} (g : X ⟶ W)
    (h : kernel.ι f.f ≫ g.f = 0) (U : C) :
    Abelian.epiDesc f.f g.f h ▷ U ≫ (W.2.β U).hom =
      (Y.2.β U).hom ≫ U ◁ Abelian.epiDesc f.f g.f h :=
  haveI : ∀ V : C, Epi (f.f ▷ V) := fun V => (tensorRight V).map_epi f.f
  comm_of_epi X.2 Y.2.β f.f (fun V => f.comm V) W.2 _ g.f
    (Abelian.comp_epiDesc _ _ _) U (g.comm U)

end Cokernels

section Normality

variable [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

instance : IsNormalMonoCategory (DrinfeldCenter C) where
  normalMonoOfMono {X Y} f _ := by
    have := mono_f f
    refine ⟨⟨cokernelObj f, cokernelπ f, comp_cokernelπ f, Fork.IsLimit.mk' _ fun s => ?_⟩⟩
    refine ⟨⟨Abelian.monoLift f.f s.ι.f (congrArg (fun g => g.f) (KernelFork.condition s)),
      monoLift_comm f s.ι (congrArg (fun g => g.f) (KernelFork.condition s))⟩,
      hom_ext (Abelian.monoLift_comp f.f s.ι.f _), fun hm => hom_ext <| ?_⟩
    exact (cancel_mono f.f).1 <|
      (congrArg (fun g => g.f) hm).trans (Abelian.monoLift_comp f.f s.ι.f _).symm

instance : IsNormalEpiCategory (DrinfeldCenter C) where
  normalEpiOfEpi {X Y} f _ := by
    have := epi_f f
    refine ⟨⟨kernelObj f, kernelι f, kernelι_comp f, Cofork.IsColimit.mk' _ fun s => ?_⟩⟩
    refine ⟨⟨Abelian.epiDesc f.f s.π.f (congrArg (fun g => g.f) (CokernelCofork.condition s)),
      epiDesc_comm f s.π (congrArg (fun g => g.f) (CokernelCofork.condition s))⟩,
      hom_ext (Abelian.comp_epiDesc f.f s.π.f _), fun hm => hom_ext <| ?_⟩
    exact (cancel_epi f.f).1 <|
      (congrArg (fun g => g.f) hm).trans (Abelian.comp_epiDesc f.f s.π.f _).symm

end Normality

section Biproducts

variable {A B : C} (a : HalfBraiding A) (b : HalfBraiding B)

/-- The half-braiding isomorphisms on a direct sum. -/
noncomputable def biprodCrossing (U : C) : (A ⊞ B) ⊗ U ≅ U ⊗ (A ⊞ B) where
  hom := biprod.fst ▷ U ≫ (a.β U).hom ≫ U ◁ biprod.inl +
    biprod.snd ▷ U ≫ (b.β U).hom ≫ U ◁ biprod.inr
  inv := U ◁ biprod.fst ≫ (a.β U).inv ≫ biprod.inl ▷ U +
    U ◁ biprod.snd ≫ (b.β U).inv ≫ biprod.inr ▷ U
  hom_inv_id := by
    simp [← whiskerLeft_comp_assoc, ← comp_whiskerRight]
    rw [← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
  inv_hom_id := by
    simp [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [← MonoidalPreadditive.whiskerLeft_add, biprod.total, MonoidalCategory.whiskerLeft_id]

theorem fst_comm (U : C) :
    biprod.fst ▷ U ≫ (a.β U).hom = (biprodCrossing a b U).hom ≫ U ◁ biprod.fst := by
  simp [biprodCrossing, ← MonoidalCategory.whiskerLeft_comp]

theorem snd_comm (U : C) :
    biprod.snd ▷ U ≫ (b.β U).hom = (biprodCrossing a b U).hom ≫ U ◁ biprod.snd := by
  simp [biprodCrossing, ← MonoidalCategory.whiskerLeft_comp]

theorem inl_comm (U : C) :
    biprod.inl ▷ U ≫ (biprodCrossing a b U).hom = (a.β U).hom ≫ U ◁ biprod.inl := by
  simp [biprodCrossing, ← comp_whiskerRight_assoc]

theorem inr_comm (U : C) :
    biprod.inr ▷ U ≫ (biprodCrossing a b U).hom = (b.β U).hom ≫ U ◁ biprod.inr := by
  simp [biprodCrossing, ← comp_whiskerRight_assoc]

theorem hom_ext_biprod {W Z : C} {g g' : (A ⊞ B) ⊗ W ⟶ Z}
    (h₁ : biprod.inl ▷ W ≫ g = biprod.inl ▷ W ≫ g')
    (h₂ : biprod.inr ▷ W ≫ g = biprod.inr ▷ W ≫ g') : g = g' := by
  have e : biprod.fst ▷ W ≫ biprod.inl ▷ W + biprod.snd ▷ W ≫ biprod.inr ▷ W =
      𝟙 ((A ⊞ B) ⊗ W) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← MonoidalPreadditive.add_whiskerRight,
      biprod.total, id_whiskerRight]
  rw [← Category.id_comp g, ← Category.id_comp g', ← e]
  simp only [Preadditive.add_comp, Category.assoc, h₁, h₂]

/-- The direct sum of two half-braidings. -/
noncomputable def biprodHalfBraiding : HalfBraiding (A ⊞ B) where
  β := biprodCrossing a b
  monoidal U V := by
    refine hom_ext_biprod ?_ ?_
    · rw [inl_comm, incl_monoidal a _ _ (inl_comm a b)]
    · rw [inr_comm, incl_monoidal b _ _ (inr_comm a b)]
  naturality f := by
    refine hom_ext_biprod ?_ ?_
    · rw [← whisker_exchange_assoc, inl_comm, reassoc_of% (inl_comm a b _), whisker_exchange,
        a.naturality_assoc]
    · rw [← whisker_exchange_assoc, inr_comm, reassoc_of% (inr_comm a b _), whisker_exchange,
        b.naturality_assoc]

/-- The direct sum of two objects of the centre. -/
noncomputable def biprodObj (X Y : DrinfeldCenter C) : DrinfeldCenter C :=
  ⟨X.1 ⊞ Y.1, biprodHalfBraiding X.2 Y.2⟩

/-- The direct sum of two objects of the centre, with its inclusions and projections. -/
noncomputable def biprodBicone (X Y : DrinfeldCenter C) : BinaryBicone X Y where
  pt := biprodObj X Y
  fst := ⟨biprod.fst, fun U => fst_comm X.2 Y.2 U⟩
  snd := ⟨biprod.snd, fun U => snd_comm X.2 Y.2 U⟩
  inl := ⟨biprod.inl, fun U => inl_comm X.2 Y.2 U⟩
  inr := ⟨biprod.inr, fun U => inr_comm X.2 Y.2 U⟩
  inl_fst := hom_ext biprod.inl_fst
  inl_snd := hom_ext biprod.inl_snd
  inr_fst := hom_ext biprod.inr_fst
  inr_snd := hom_ext biprod.inr_snd

end Biproducts

instance : HasBinaryBiproducts (DrinfeldCenter C) where
  has_binary_biproduct X Y :=
    hasBinaryBiproduct_of_total (biprodBicone X Y) (hom_ext biprod.total)

/-- The zero object with its unique half-braiding. -/
noncomputable def zeroObj : DrinfeldCenter C :=
  have hr : ∀ U : C, IsZero ((0 : C) ⊗ U) := fun U => (tensorRight U).map_isZero (isZero_zero C)
  have hl : ∀ U : C, IsZero (U ⊗ (0 : C)) := fun U => (tensorLeft U).map_isZero (isZero_zero C)
  ⟨0, { β := fun U => (hr U).iso (hl U)
        monoidal := fun _ _ => (hr _).eq_of_src _ _
        naturality := fun _ => (hr _).eq_of_src _ _ }⟩

instance : HasZeroObject (DrinfeldCenter C) where
  zero := ⟨zeroObj, (IsZero.iff_id_eq_zero _).2 (hom_ext ((isZero_zero C).eq_of_src _ _))⟩

instance : HasFiniteProducts (DrinfeldCenter C) :=
  hasFiniteProducts_of_has_binary_and_terminal

variable [∀ U : C, PreservesFiniteLimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteLimits (tensorRight U)]
  [∀ U : C, PreservesFiniteColimits (tensorLeft U)]
  [∀ U : C, PreservesFiniteColimits (tensorRight U)]

/-- The centre of an abelian monoidal category with exact tensor product, in particular of an
abelian rigid category, is abelian: kernels, cokernels and direct sums are those of `C`, with the
induced half-braidings. -/
noncomputable instance : Abelian (DrinfeldCenter C) where

end DrinfeldCenter

end Canon
