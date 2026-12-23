import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Preadditive categories in which every morphism has a generalised inverse

If every morphism `f` of an idempotent complete preadditive category with finite products has a
generalised inverse `g`, meaning `f ≫ g ≫ f = f`, then the category is abelian. This is the usual
way to see that a semisimple category presented by matrices is abelian.
-/

namespace Canon

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Split

variable [IsIdempotentComplete C] {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)

/-- A morphism with a generalised inverse has a kernel. -/
theorem hasKernel_of_comp_comp_eq_self (h : f ≫ g ≫ f = f) : HasKernel f := by
  have hidem : (𝟙 X - f ≫ g) ≫ (𝟙 X - f ≫ g) = 𝟙 X - f ≫ g :=
    Idempotents.idem_of_id_sub_idem _ (by
      rw [Category.assoc]
      simpa [Category.assoc] using congrArg (· ≫ g) h)
  obtain ⟨K, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X _ hidem
  have hi : i ≫ f = 0 := by
    calc i ≫ f = (i ≫ p) ≫ i ≫ f := by rw [hip, Category.id_comp]
      _ = i ≫ (p ≫ i) ≫ f := by simp [Category.assoc]
      _ = 0 := by simp [hpi, Preadditive.sub_comp, h]
  refine HasLimit.mk ⟨KernelFork.ofι i hi, Fork.IsLimit.mk' _ fun s => ⟨s.ι ≫ p, ?_, ?_⟩⟩
  · have hs : s.ι ≫ f = 0 := KernelFork.condition s
    change (s.ι ≫ p) ≫ i = s.ι
    rw [Category.assoc, hpi, Preadditive.comp_sub, reassoc_of% hs]
    simp
  · intro m hm
    change m ≫ i = s.ι at hm
    rw [← hm, Category.assoc, hip]
    exact (Category.comp_id m).symm

/-- A morphism with a generalised inverse has a cokernel. -/
theorem hasCokernel_of_comp_comp_eq_self (h : f ≫ g ≫ f = f) : HasCokernel f := by
  have hidem : (𝟙 Y - g ≫ f) ≫ (𝟙 Y - g ≫ f) = 𝟙 Y - g ≫ f :=
    Idempotents.idem_of_id_sub_idem _ (by rw [Category.assoc, h])
  obtain ⟨Q, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Y _ hidem
  have hp : f ≫ p = 0 := by
    calc f ≫ p = f ≫ p ≫ i ≫ p := by rw [hip, Category.comp_id]
      _ = (f ≫ p ≫ i) ≫ p := by simp [Category.assoc]
      _ = 0 := by simp [hpi, Preadditive.comp_sub, h]
  refine HasColimit.mk ⟨CokernelCofork.ofπ p hp, Cofork.IsColimit.mk' _ fun s => ⟨i ≫ s.π, ?_, ?_⟩⟩
  · have hs : f ≫ s.π = 0 := CokernelCofork.condition s
    change p ≫ i ≫ s.π = s.π
    rw [← Category.assoc, hpi, Preadditive.sub_comp, Category.assoc, hs]
    simp
  · intro m hm
    change p ≫ m = s.π at hm
    rw [← hm, ← Category.assoc, hip]
    exact (Category.id_comp m).symm

end Split

/-- A monomorphism with a generalised inverse is a kernel. -/
theorem nonempty_normalMono_of_comp_comp_eq_self {X Y : C} (f : X ⟶ Y) [Mono f] (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : Nonempty (NormalMono f) := by
  have hfg : f ≫ g = 𝟙 X := by
    rw [← cancel_mono f, Category.assoc, h, Category.id_comp]
  have w : f ≫ (𝟙 Y - g ≫ f) = 0 := by simp [Preadditive.comp_sub, h]
  refine ⟨{ Z := Y, g := 𝟙 Y - g ≫ f, w := w
            isLimit := Fork.IsLimit.mk' _ fun s => ⟨s.ι ≫ g, ?_, ?_⟩ }⟩
  · have hs : s.ι ≫ (𝟙 Y - g ≫ f) = 0 := KernelFork.condition s
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hs
    simpa [Category.assoc] using hs.symm
  · intro m hm
    change m ≫ f = s.ι at hm
    rw [← hm, Category.assoc, hfg]
    exact (Category.comp_id m).symm

/-- An epimorphism with a generalised inverse is a cokernel. -/
theorem nonempty_normalEpi_of_comp_comp_eq_self {X Y : C} (f : X ⟶ Y) [Epi f] (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : Nonempty (NormalEpi f) := by
  have hgf : g ≫ f = 𝟙 Y := by
    rw [← cancel_epi f, h, Category.comp_id]
  have w : (𝟙 X - f ≫ g) ≫ f = 0 := by simp [Preadditive.sub_comp, h]
  refine ⟨{ W := X, g := 𝟙 X - f ≫ g, w := w
            isColimit := Cofork.IsColimit.mk' _ fun s => ⟨g ≫ s.π, ?_, ?_⟩ }⟩
  · have hs : (𝟙 X - f ≫ g) ≫ s.π = 0 := CokernelCofork.condition s
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hs
    simpa [Category.assoc] using hs.symm
  · intro m hm
    change f ≫ m = s.π at hm
    rw [← hm, ← Category.assoc, hgf]
    exact (Category.id_comp m).symm

variable (C) in
/-- An idempotent complete preadditive category with finite products in which every morphism has a
generalised inverse is abelian. -/
@[instance_reducible]
noncomputable def abelianOfGeneralisedInverse [HasFiniteProducts C] [IsIdempotentComplete C]
    (h : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) : Abelian C where
  has_kernels := ⟨fun f => hasKernel_of_comp_comp_eq_self f _ (h f).choose_spec⟩
  has_cokernels := ⟨fun f => hasCokernel_of_comp_comp_eq_self f _ (h f).choose_spec⟩
  normalMonoOfMono f := nonempty_normalMono_of_comp_comp_eq_self f _ (h f).choose_spec
  normalEpiOfEpi f := nonempty_normalEpi_of_comp_comp_eq_self f _ (h f).choose_spec

end Canon
