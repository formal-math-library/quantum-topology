/-
Commutative Frobenius algebras with a coproduct and with a linear form.
-/
import Canon.Frobenius.Category
import Canon.Lemmas.Frobenius.Basic
import Canon.RingTheory.Frobenius.Basic
import Mathlib.CategoryTheory.Equivalence

/-!
# Two categories of commutative Frobenius algebras

Over a field `K`, the objects of `CommFrobAlgCat K` have a coproduct and a counit that satisfy the
Frobenius law, and its morphisms preserve them. The objects of `CommFrobeniusAlgebra K` are
finite-dimensional algebras with a linear form whose kernel contains no nonzero ideal, and its
morphisms are the isomorphisms of algebras that preserve the forms. The counit makes the first
category isomorphic to the second.

## Main results

* `toForm`: the functor that keeps the algebra and takes the counit as form.
* `bijective_toForm_obj`, `bijective_toForm_map`: it is bijective on objects and on morphisms.
* `isEquivalence_toForm`: it is an equivalence.
-/

namespace SharedLemmasB.CommutativeFrobenius

open CategoryTheory

universe u v

variable {K : Type u} [Field K]

/-- The underlying algebra of a commutative Frobenius algebra, with the counit as linear form. -/
abbrev withCounit (A : CommFrobAlgCat.{u, v} K) : CommFrobeniusAlgebra.{u, v} K where
  carrier := A
  form := Coalgebra.counit
  isFrobeniusForm := ⟨FrobeniusAlgebra.moduleFinite K A,
    fun I h => FrobeniusAlgebra.ideal_eq_bot_of_counit_eq_zero I h⟩

/-- A homomorphism of commutative Frobenius algebras is an isomorphism of algebras that preserves
the counit. -/
noncomputable def homOfBialgHom {A B : CommFrobAlgCat.{u, v} K} (f : A →ₐc[K] B) :
    CommFrobeniusAlgebra.Hom (withCounit A) (withCounit B) where
  toAlgEquiv :=
    AlgEquiv.ofBijective (AlgHomClass.toAlgHom f) (FrobeniusAlgebra.bialgHom_bijective f)
  form_apply a := CoalgHomClass.counit_comp_apply f a

/-- The functor that sends a commutative Frobenius algebra to its underlying algebra with the counit
as linear form. -/
noncomputable def toForm : CommFrobAlgCat.{u, v} K ⥤ CommFrobeniusAlgebra.{u, v} K where
  obj := withCounit
  map f := homOfBialgHom f
  map_id _ := CommFrobeniusAlgebra.Hom.ext (AlgEquiv.ext fun _ => rfl)
  map_comp _ _ := CommFrobeniusAlgebra.Hom.ext (AlgEquiv.ext fun _ => rfl)

/-- Every algebra with a Frobenius form has exactly one coproduct with this form as counit. -/
theorem bijective_toForm_obj :
    Function.Bijective (toForm.obj : CommFrobAlgCat.{u, v} K → CommFrobeniusAlgebra.{u, v} K) := by
  refine ⟨fun A B h => ?_, fun B => ?_⟩
  · change withCounit A = withCounit B at h
    obtain ⟨A⟩ := A
    obtain ⟨B⟩ := B
    injection h with h₀ h₁ h₂ h₃
    subst h₀
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := FrobeniusAlgebra.coalgebra_eq_of_counit_eq _ _ ‹_› ‹_› (eq_of_heq h₃)
    rfl
  · obtain ⟨B, f, hf⟩ := B
    have := hf.finite
    obtain ⟨c, rfl, hF⟩ := FrobeniusAlgebra.exists_coalgebra_of_form f fun a ha => by
      have h := hf.eq_bot_of_le_ker (Ideal.span {a}) fun x hx => by
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        exact ha b
      exact Ideal.span_singleton_eq_bot.1 h
    exact ⟨CommFrobAlgCat.mk B, rfl⟩

/-- The homomorphisms of commutative Frobenius algebras are the isomorphisms of algebras that
preserve the counit. -/
theorem bijective_toForm_map (A B : CommFrobAlgCat.{u, v} K) :
    Function.Bijective (toForm.map : (A ⟶ B) → (toForm.obj A ⟶ toForm.obj B)) := by
  refine ⟨fun f g h => BialgHom.ext fun a => ?_, fun g => ?_⟩
  · change homOfBialgHom f = homOfBialgHom g at h
    exact AlgEquiv.congr_fun (congrArg CommFrobeniusAlgebra.Hom.toAlgEquiv h) a
  · change CommFrobeniusAlgebra.Hom (withCounit A) (withCounit B) at g
    obtain ⟨f, hf⟩ := FrobeniusAlgebra.exists_bialgHom_of_algEquiv (R := K) (A := A) (B := B)
      g.toAlgEquiv g.form_apply
    exact ⟨f, CommFrobeniusAlgebra.Hom.ext (AlgEquiv.ext hf)⟩

/-- The two categories of commutative Frobenius algebras over a field are equivalent. -/
theorem isEquivalence_toForm : (toForm : CommFrobAlgCat.{u, v} K ⥤ _).IsEquivalence where
  faithful := ⟨fun {A B} => @(bijective_toForm_map A B).1⟩
  full := ⟨fun {A B} => (bijective_toForm_map A B).2⟩
  essSurj := ⟨fun B => by
    obtain ⟨A, rfl⟩ := bijective_toForm_obj.2 B
    exact ⟨A, ⟨Iso.refl _⟩⟩⟩

end SharedLemmasB.CommutativeFrobenius
