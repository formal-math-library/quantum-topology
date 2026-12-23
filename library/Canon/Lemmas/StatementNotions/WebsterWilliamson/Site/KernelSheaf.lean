import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Kernels of morphisms of sheaves of modules

The sections in the kernel of a morphism of sheaves of modules form a sheaf.

## Main definitions

* `StatementNotions.WebsterWilliamson.kernelSheaf`: the sheaf of the sections in the kernel.

## Main results

* `StatementNotions.WebsterWilliamson.shortExact_kernelSheaf`: the kernels of two composable morphisms
  form a short exact sequence, if the sequence of the morphisms is locally exact.
-/

universe w v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {P Q Q' : Sheaf J (ModuleCat.{w} R)} (φ : P ⟶ Q) (ψ : Q ⟶ Q')

variable {φ} in
/-- A morphism that is injective on sections is a monomorphism. -/
theorem mono_of_injective (h : ∀ X, Function.Injective (φ.hom.app X)) : Mono φ := by
  have (X : Cᵒᵖ) : Mono (φ.hom.app X) := (ModuleCat.mono_iff_injective _).2 (h X)
  have : Mono φ.hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf J (ModuleCat.{w} R)).mono_of_mono_map this

variable {φ} in
/-- A morphism is an epimorphism, if all sections come locally from sections. -/
theorem epi_of_locally [HasSheafify J (ModuleCat.{w} R)]
    (h : ∀ (X : C) (x : Q.obj.obj (.op X)), ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f →
      ∃ y, φ.hom.app (.op Y) y = Q.obj.map f.op x) : Epi φ :=
  ((ShortComplex.mk φ (0 : Q ⟶ P) comp_zero).exact_iff_epi rfl).1
    (exact_of_locally _ fun X x _ ↦ h X x)

/-- The presheaf of the sections in the kernel. -/
def kernelPresheaf : Cᵒᵖ ⥤ ModuleCat.{w} R where
  obj X := .of R (LinearMap.ker (φ.hom.app X).hom)
  map f := ModuleCat.ofHom ((P.obj.map f).hom.restrict fun x (hx : φ.hom.app _ x = 0) ↦
    (ConcreteCategory.congr_hom (φ.hom.naturality f) x).trans
      ((congrArg (Q.obj.map f) hx).trans (map_zero (Q.obj.map f).hom)))
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun (x : LinearMap.ker (φ.hom.app X).hom) ↦
    Subtype.ext (ConcreteCategory.congr_hom (P.obj.map_id X) x.1)
  map_comp {X _ _} f g := ModuleCat.hom_ext <| LinearMap.ext
    fun (x : LinearMap.ker (φ.hom.app X).hom) ↦
      Subtype.ext (ConcreteCategory.congr_hom (P.obj.map_comp f g) x.1)

/-- The inclusion of the sections in the kernel. -/
def kernelPresheafι : kernelPresheaf φ ⟶ P.obj where
  app X := ModuleCat.ofHom (LinearMap.ker (φ.hom.app X).hom).subtype

theorem kernelPresheafι_comp (X : Cᵒᵖ) : (kernelPresheafι φ).app X ≫ φ.hom.app X = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun (x : LinearMap.ker (φ.hom.app X).hom) ↦ x.2

theorem isSheaf_kernelPresheaf : Presheaf.IsSheaf J (kernelPresheaf φ) := by
  intro E X T hT x hx
  let ι := kernelPresheafι φ
  have hι (Y : Cᵒᵖ) : Mono (ι.app Y) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  let x' {Y : C} (f : Y ⟶ X) (hf : T f) : E ⟶ (kernelPresheaf φ).obj (.op Y) := x f hf
  obtain ⟨t, ht, htu⟩ : ∃ t : E ⟶ P.obj.obj (.op X),
      (∀ ⦃Y : C⦄ (f : Y ⟶ X) (hf : T f), t ≫ P.obj.map f.op = x' f hf ≫ ι.app _) ∧
        ∀ t' : E ⟶ P.obj.obj (.op X), (∀ ⦃Y : C⦄ (f : Y ⟶ X) (hf : T f),
          t' ≫ P.obj.map f.op = x' f hf ≫ ι.app _) → t' = t :=
    P.property E T hT (fun Y f hf ↦ x' f hf ≫ ι.app _) fun Y Y' Z g g' f f' hf hf' w ↦ by
      have h : x' f hf ≫ (kernelPresheaf φ).map g.op = x' f' hf' ≫ (kernelPresheaf φ).map g'.op :=
        hx g g' hf hf' w
      change (x' f hf ≫ ι.app _) ≫ P.obj.map g.op = (x' f' hf' ≫ ι.app _) ≫ P.obj.map g'.op
      rw [Category.assoc, Category.assoc, ← ι.naturality, ← ι.naturality, reassoc_of% h]
  have ht₀ : t ≫ φ.hom.app _ = 0 := (Q.property E T hT).isSeparatedFor.ext fun Y f hf ↦ by
    change (t ≫ φ.hom.app _) ≫ Q.obj.map f.op = 0 ≫ Q.obj.map f.op
    rw [Category.assoc, ← φ.hom.naturality, ← Category.assoc, ht f hf, Category.assoc,
      kernelPresheafι_comp, comp_zero, zero_comp]
  let s : E ⟶ (kernelPresheaf φ).obj (.op X) :=
    ModuleCat.ofHom (t.hom.codRestrict _ fun e ↦ ConcreteCategory.congr_hom ht₀ e)
  have hs : s ≫ ι.app _ = t := rfl
  refine ⟨s, fun Y f hf ↦ (cancel_mono (ι.app _)).1 ?_, fun s' hs' ↦ (cancel_mono (ι.app _)).1 ?_⟩
  · change (s ≫ (kernelPresheaf φ).map f.op) ≫ ι.app _ = x' f hf ≫ ι.app _
    rw [Category.assoc, ι.naturality, ← Category.assoc, hs, ht f hf]
  · refine (htu _ fun Y f hf ↦ ?_).trans hs.symm
    rw [Category.assoc, ← ι.naturality, ← Category.assoc]
    exact congrArg (· ≫ ι.app _) (hs' f hf)

/-- The sheaf of the sections in the kernel of a morphism. -/
def kernelSheaf : Sheaf J (ModuleCat.{w} R) := ⟨kernelPresheaf φ, isSheaf_kernelPresheaf φ⟩

/-- The inclusion of the sections in the kernel. -/
def kernelSheafι : kernelSheaf φ ⟶ P := ⟨kernelPresheafι φ⟩

instance : Mono (kernelSheafι φ) := mono_of_injective fun _ ↦ Subtype.val_injective

theorem kernelSheafι_comp : kernelSheafι φ ≫ φ = 0 :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦ kernelPresheafι_comp φ X))

/-- The sections in the kernel are a kernel. -/
theorem exact_kernelSheafι [HasSheafify J (ModuleCat.{w} R)] :
    (ShortComplex.mk _ _ (kernelSheafι_comp φ)).Exact :=
  exact_of_locally _ fun X x hx ↦ ⟨⊤, J.top_mem X, fun _ f _ ↦
    ⟨(kernelPresheaf φ).map f.op ⟨x, hx⟩, rfl⟩⟩

variable {φ ψ} (w : φ ≫ ψ = 0)

/-- A morphism whose composite is zero, as a morphism to the sheaf of the sections in the kernel. -/
def kernelSheafLift : P ⟶ kernelSheaf ψ :=
  ⟨{ app X := ModuleCat.ofHom ((φ.hom.app X).hom.codRestrict _ fun x ↦
       ConcreteCategory.congr_hom (congr(($w).hom.app X)) x)
     naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
       Subtype.ext (ConcreteCategory.congr_hom (φ.hom.naturality f) x) }⟩

theorem kernelSheafLift_ι : kernelSheafLift w ≫ kernelSheafι ψ = φ := rfl

theorem kernelSheafι_lift : kernelSheafι φ ≫ kernelSheafLift w = 0 := by
  rw [← cancel_mono (kernelSheafι ψ), Category.assoc, kernelSheafLift_ι, kernelSheafι_comp,
    zero_comp]

/-- If sections in the kernel of `ψ` come locally from `P`, the kernels of `φ` and `ψ` form a short
exact sequence with `P`. -/
theorem shortExact_kernelSheaf [HasSheafify J (ModuleCat.{w} R)]
    (h : ∀ (X : C) (x : Q.obj.obj (.op X)), ψ.hom.app _ x = 0 →
      ∃ T ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), T f → ∃ y, φ.hom.app (.op Y) y = Q.obj.map f.op x) :
    (ShortComplex.mk _ _ (kernelSheafι_lift w)).ShortExact where
  exact := exact_of_locally _ fun X x hx ↦ ⟨⊤, J.top_mem X, fun Y f _ ↦
    ⟨(kernelPresheaf φ).map f.op ⟨x, congrArg Subtype.val hx⟩, rfl⟩⟩
  mono_f := inferInstanceAs (Mono (kernelSheafι φ))
  epi_g := epi_of_locally fun X x ↦ by
    let x' : LinearMap.ker (ψ.hom.app (.op X)).hom := x
    obtain ⟨T, hT, hT'⟩ := h X x'.1 x'.2
    refine ⟨T, hT, fun Y f hf ↦ ?_⟩
    obtain ⟨y, hy⟩ := hT' f hf
    exact ⟨y, Subtype.ext hy⟩

end StatementNotions.WebsterWilliamson
