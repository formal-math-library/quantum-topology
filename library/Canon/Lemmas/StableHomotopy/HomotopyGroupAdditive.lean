import Canon.Lemmas.StableHomotopy.Additive
import Canon.Lemmas.StableHomotopy.Products

/-!
# Additivity of functors on the homotopy category of spectra

A functor from the homotopy category `ho S` of spectra to abelian groups takes the sum of two
morphisms to the product of their images, as soon as it is trivial on the point spectrum and an
element of its value on a product of two spectra is determined by its two components.  The
homotopy groups `π_n` of spectra have both properties.

The proof is the Eckmann–Hilton argument: the concatenation of loops `ΩZ × ΩZ → ΩZ` induces a
homomorphism which restricts to the identity on both factors, so it is the multiplication.
-/

universe v u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}}

/-- The homotopy groups of the point spectrum are trivial. -/
instance (n : ℤ) : Subsingleton (point.{u}.homotopyGroup n) := by
  refine ⟨fun z w => ?_⟩
  have h : ∀ z : point.{u}.homotopyGroup n, z = 1 := fun z => by
    obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
    have hx : x = 1 := by
      induction x using Quotient.inductionOn with
      | _ γ => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
    rw [hx, map_one]
  rw [h z, h w]

/-- An element of a homotopy group of the product of two spectra is determined by its images in
the homotopy groups of the two factors. -/
theorem homotopyGroupMap_prod_injective (n : ℤ) {z w : (prod X Y).homotopyGroup n}
    (h₁ : (prodFst X Y).homotopyGroupMap n z = (prodFst X Y).homotopyGroupMap n w)
    (h₂ : (prodSnd X Y).homotopyGroupMap n z = (prodSnd X Y).homotopyGroupMap n w) : z = w := by
  let P : Bool → SequentialSpectrum.{u} := fun b => cond b X Y
  let e : prod X Y ⟶ pi P := piLift (X := P) fun b =>
    match b with
    | true => prodFst X Y
    | false => prodSnd X Y
  let r : pi P ⟶ prod X Y := prodLift (piProj P true) (piProj P false)
  have her : e ≫ r = 𝟙 (prod X Y) := rfl
  have h : e.homotopyGroupMap n z = e.homotopyGroupMap n w := by
    refine homotopyGroupMap_piProj_injective P n fun b => ?_
    rw [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp]
    cases b
    · exact h₂
    · exact h₁
  have h' := congrArg (r.homotopyGroupMap n) h
  rwa [← Hom.homotopyGroupMap_comp, ← Hom.homotopyGroupMap_comp, her, Hom.homotopyGroupMap_id,
    Hom.homotopyGroupMap_id] at h'

section Functor

variable {F : HomotopyCategory.{u} ⥤ CommGrpCat.{v}} {A B : HomotopyCategory.{u}}

/-- The value of a functor to abelian groups on a composite, on elements. -/
theorem map_comp_hom_apply {C : HomotopyCategory.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : F.obj A) :
    (F.map (f ≫ g)).hom x = (F.map g).hom ((F.map f).hom x) := by
  rw [F.map_comp]
  rfl

variable (h₀ : Subsingleton (F.obj (toHomotopyCategory.obj point.{u})))
  (h₁ : ∀ (X Y : SequentialSpectrum.{u}) (z w : F.obj (toHomotopyCategory.obj (prod X Y))),
    (F.map (toHomotopyCategory.map (prodFst X Y))).hom z =
      (F.map (toHomotopyCategory.map (prodFst X Y))).hom w →
    (F.map (toHomotopyCategory.map (prodSnd X Y))).hom z =
      (F.map (toHomotopyCategory.map (prodSnd X Y))).hom w → z = w)

include h₀ in
/-- A functor to abelian groups that is trivial on the point spectrum takes the zero morphisms
into loop spectra to trivial homomorphisms. -/
theorem map_loopZero_hom_apply (Z : SequentialSpectrum.{u}) (x : F.obj A) :
    (F.map (loopZero A Z)).hom x = 1 := by
  rw [loopZero, map_comp_hom_apply, Subsingleton.elim ((F.map (pointIsTerminalHo.from A)).hom x) 1,
    map_one]

include h₀ h₁ in
/-- A functor to abelian groups that is trivial on the point spectrum, and for which an element
of the value on a product of two spectra is determined by its components, takes the sum of two
morphisms into a loop spectrum, defined by the concatenation of loops, to the product. -/
theorem map_loopAdd_hom_apply (Z : SequentialSpectrum.{u})
    (a b : A ⟶ toHomotopyCategory.obj Z.loop) (x : F.obj A) :
    (F.map (loopAdd Z a b)).hom x = (F.map a).hom x * (F.map b).hom x := by
  have key : (F.map (hoPair a b)).hom x =
      (F.map (hoPair (𝟙 _) (loopZero _ Z))).hom ((F.map a).hom x) *
        (F.map (hoPair (loopZero _ Z) (𝟙 _))).hom ((F.map b).hom x) := by
    apply h₁
    · simp only [map_mul, ← map_comp_hom_apply, Category.assoc, hoPair_fst, Category.comp_id,
        comp_loopZero, map_loopZero_hom_apply h₀, mul_one]
    · simp only [map_mul, ← map_comp_hom_apply, Category.assoc, hoPair_snd, Category.comp_id,
        comp_loopZero, map_loopZero_hom_apply h₀, one_mul]
  have h₂ : hoPair (𝟙 _) (loopZero _ Z) ≫ toHomotopyCategory.map (loopMul Z) = 𝟙 _ :=
    loopAdd_zero Z (𝟙 _)
  have h₃ : hoPair (loopZero _ Z) (𝟙 _) ≫ toHomotopyCategory.map (loopMul Z) = 𝟙 _ :=
    zero_loopAdd Z (𝟙 _)
  rw [loopAdd, map_comp_hom_apply, key, map_mul, ← map_comp_hom_apply, ← map_comp_hom_apply,
    ← map_comp_hom_apply, ← map_comp_hom_apply, h₂, h₃, Category.comp_id, Category.comp_id]

include h₀ h₁ in
/-- A functor to abelian groups that is trivial on the point spectrum, and for which an element
of the value on a product of two spectra is determined by its components, takes the sum of two
morphisms into the image of a spectrum to the product of their images. -/
theorem map_hoAdd_hom_apply (Y : SequentialSpectrum.{u}) (f g : A ⟶ toHomotopyCategory.obj Y)
    (x : F.obj A) : (F.map (hoAdd Y f g)).hom x = (F.map f).hom x * (F.map g).hom x := by
  rw [hoAdd, map_comp_hom_apply, map_loopAdd_hom_apply h₀ h₁, map_mul, ← map_comp_hom_apply,
    ← map_comp_hom_apply, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
    Category.comp_id]

end Functor

end SequentialSpectrum
