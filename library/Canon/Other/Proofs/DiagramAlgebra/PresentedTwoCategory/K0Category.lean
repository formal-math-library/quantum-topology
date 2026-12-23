import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Laws
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The decategorified category of a presented linear 2-category

The objects are those of the 2-category and the morphisms are classes in the split Grothendieck
groups of the completed categories of 1-arrows, composed by horizontal composition.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

/-- Classes of 1-arrows as the morphisms of a category on the objects. -/
@[implicit_reducible] def k0Category (S : TwoPresentation.{w} k L X Γ) : Category X where
  Hom lam mu := K0 S lam mu
  id lam := K0.one S lam
  comp {a b c} f g := K0.mul S a b c g f
  id_comp f := K0.mul_one f
  comp_id f := K0.one_mul f
  assoc f g h := (K0.mul_assoc h g f).symm

/-- Composition of classes is additive in the first class, read in the Grothendieck group. -/
lemma k0Category_comp_add_left {S : TwoPresentation.{w} k L X Γ} {a b c : X} (f f' : K0 S a b)
    (g : K0 S b c) :
    let comp : K0 S a b → K0 S b c → K0 S a c := (k0Category S).comp
    comp (f + f') g = comp f g + comp f' g :=
  (K0.mul S a b c g).map_add f f'

/-- Composition of classes is additive in the second class, read in the Grothendieck group. -/
lemma k0Category_comp_add_right {S : TwoPresentation.{w} k L X Γ} {a b c : X} (f : K0 S a b)
    (g g' : K0 S b c) :
    let comp : K0 S a b → K0 S b c → K0 S a c := (k0Category S).comp
    comp f (g + g') = comp f g + comp f g' :=
  DFunLike.congr_fun ((K0.mul S a b c).map_add g g') f

/-- The classes form a preadditive category. -/
@[implicit_reducible] def k0Preadditive (S : TwoPresentation.{w} k L X Γ) :
    @Preadditive X (k0Category S) :=
  letI : Category X := k0Category S
  { homGroup := fun lam mu => inferInstanceAs (AddCommGroup (K0 S lam mu))
    add_comp := fun _ _ _ f f' g => by exact k0Category_comp_add_left f f' g
    comp_add := fun _ _ _ f g g' => by exact k0Category_comp_add_right f g g' }

/-- Composition of classes is linear over `ℤ[q, q⁻¹]` in the first class. -/
lemma k0Category_smul_comp {S : TwoPresentation.{w} k L X ℤ} {a b c : X} (t : integralLaurent)
    (f : K0 S a b) (g : K0 S b c) :
    let comp : K0 S a b → K0 S b c → K0 S a c := (k0Category S).comp
    comp (t • f) g = t • comp f g :=
  (K0.mulLinear S a b c g).map_smul (K0.laurentIso.symm t) f

/-- Composition of classes is linear over `ℤ[q, q⁻¹]` in the second class. -/
lemma k0Category_comp_smul {S : TwoPresentation.{w} k L X ℤ} {a b c : X} (f : K0 S a b)
    (t : integralLaurent) (g : K0 S b c) :
    let comp : K0 S a b → K0 S b c → K0 S a c := (k0Category S).comp
    comp f (t • g) = t • comp f g :=
  (K0.mulLinear S a b c).map_smul₂ (K0.laurentIso.symm t) g f

/-- The decategorification of a presented linear 2-category as a linear category: the objects are
those of the 2-category, a morphism from `λ` to `μ` is an element of the split Grothendieck group
of the completed category of 1-arrows from `λ` to `μ`, and composition is induced by horizontal
composition.



-/
def K0Category (S : TwoPresentation.{w} k L X Γ) :
    Bundled fun α => Σ' c : Category α, @Preadditive α c :=
  ⟨X, k0Category S, k0Preadditive S⟩

namespace K0Category

variable {S : TwoPresentation.{w} k L X Γ}

instance : Category (K0Category S) := (K0Category S).str.1

instance : Preadditive (K0Category S) := (K0Category S).str.2

/-- For gradings by `ℤ` the decategorification is linear over `ℤ[q, q⁻¹]`, the indeterminate acting
on each group of morphisms by the shift of 1-arrows by one.



-/
instance linear {S : TwoPresentation.{w} k L X ℤ} : Linear integralLaurent (K0Category S) where
  homModule := fun (a b : X) => inferInstanceAs (Module integralLaurent (K0 S a b))
  smul_comp _ _ _ := k0Category_smul_comp
  comp_smul _ _ _ := k0Category_comp_smul

end K0Category

end TwoPresentation

end Canon

end
