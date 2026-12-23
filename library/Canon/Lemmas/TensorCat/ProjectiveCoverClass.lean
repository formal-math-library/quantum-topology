/-
Projective covers of simple objects are indecomposable.
-/
import Canon.Lemmas.TensorCat.CoverFPdim

/-!
# Projective covers of simple objects are indecomposable

A projective cover of an object `X` is an epimorphism `p : P ⟶ X` from a projective object
that is essential: a morphism `q` to `P` is an epimorphism as soon as `q ≫ p` is one.
Everything is in terms of Mathlib; no notion is defined here.

* `TensorCat.indecomposable_of_essential_epi_simple`: in an abelian category the source of an
  essential epimorphism onto a simple object is indecomposable.
* `TensorCat.not_essential_of_isZero`: an object that is not zero has no essential morphism
  to a zero object.
* `TensorCat.dite_choose_eq_of_projectiveCover`: a function of the class of an indecomposable
  projective cover picked by choice takes its value at any indecomposable projective cover of
  any isomorphic object.
* `TensorCat.dite_choose_eq_zero_of_isZero`: there is no such choice for a zero object.
* `TensorCat.swapPlane_indecomposable`: in characteristic two the regular representation of
  the group of order two is indecomposable.
* `TensorCat.projective_and_indecomposable_of_isMultifusion`: in a multifusion category
  every simple object is projective and indecomposable.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section Indecomposable

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In an abelian category the source of an essential epimorphism onto a simple object is
indecomposable: the restriction of the epimorphism to one of two summands is not zero, hence
an epimorphism, so that the inclusion of this summand is an epimorphism and the other
summand is zero. -/
theorem indecomposable_of_essential_epi_simple {P X : C} [Simple X] (p : P ⟶ X) [Epi p]
    (hp : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q) : Indecomposable P := by
  have hp0 : p ≠ 0 := fun h => Simple.not_isZero X (IsZero.of_epi_eq_zero p h)
  refine ⟨fun hz => hp0 (hz.eq_of_src _ _), fun Y Z e => ?_⟩
  by_cases hY : (biprod.inl ≫ e.inv) ≫ p = 0
  · by_cases hZ : (biprod.inr ≫ e.inv) ≫ p = 0
    · exfalso
      apply hp0
      have h0 : e.inv ≫ p = 0 := by
        apply biprod.hom_ext'
        · simpa using hY
        · simpa using hZ
      calc p = e.hom ≫ e.inv ≫ p := by simp
        _ = 0 := by rw [h0, comp_zero]
    · left
      have hq : Epi (biprod.inr ≫ e.inv) := hp _ _ (epi_of_nonzero_to_simple hZ)
      have h0 : e.hom ≫ (biprod.fst : Y ⊞ Z ⟶ Y) = 0 := by
        rw [← cancel_epi (biprod.inr ≫ e.inv)]
        simp
      have h1 : (biprod.fst : Y ⊞ Z ⟶ Y) = 0 := by
        rw [← cancel_epi e.hom, h0, comp_zero]
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 Y = biprod.inl ≫ biprod.fst := by simp
        _ = 0 := by rw [h1, comp_zero]
  · right
    have hq : Epi (biprod.inl ≫ e.inv) := hp _ _ (epi_of_nonzero_to_simple hY)
    have h0 : e.hom ≫ (biprod.snd : Y ⊞ Z ⟶ Z) = 0 := by
      rw [← cancel_epi (biprod.inl ≫ e.inv)]
      simp
    have h1 : (biprod.snd : Y ⊞ Z ⟶ Z) = 0 := by
      rw [← cancel_epi e.hom, h0, comp_zero]
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 Z = biprod.inr ≫ biprod.snd := by simp
      _ = 0 := by rw [h1, comp_zero]

end Indecomposable

section Zero

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object that is not zero has no essential morphism to a zero object: the zero morphism
from the target would be an epimorphism. -/
theorem not_essential_of_isZero {P X : C} (hX : IsZero X) (hP : ¬ IsZero P) (p : P ⟶ X) :
    ¬ ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := fun h => by
  have h1 : Epi ((0 : X ⟶ P) ≫ p) := ⟨fun _ _ _ => hX.eq_of_src _ _⟩
  have := h X 0 h1
  exact hP (IsZero.of_epi_eq_zero (0 : X ⟶ P) rfl)

end Zero

section Class

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasBinaryBiproducts C]

open Classical in
/-- A function of the class of an indecomposable projective cover of `X` picked by choice,
with the value `0` if there is none, takes its value at any indecomposable projective cover
of any object isomorphic to `X`. The classes are given by a map `mk` to some type that
identifies isomorphic indecomposable projective objects. -/
theorem dite_choose_eq_of_projectiveCover {ι M : Type*} [Zero M]
    (mk : ∀ P : C, Projective P ∧ Indecomposable P → ι)
    (hmk : ∀ (P P' : C) (h : Projective P ∧ Indecomposable P)
      (h' : Projective P' ∧ Indecomposable P'), Nonempty (P ≅ P') → mk P h = mk P' h')
    (F : ι → M) (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {X Y P : C} (e : X ≅ Y)
    (p : P ⟶ Y) (hP : Projective P ∧ Indecomposable P) [Epi p]
    (hp : ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q) :
    (if h : ∃ (P : C) (p : P ⟶ X), (Projective P ∧ Indecomposable P) ∧ Epi p ∧
        ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q
      then F (mk h.choose h.choose_spec.choose_spec.1) else 0) = F (mk P hP) := by
  have hex : ∃ (P : C) (p : P ⟶ X), (Projective P ∧ Indecomposable P) ∧ Epi p ∧
      ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q := by
    refine ⟨P, p ≫ e.inv, hP, inferInstance, fun Q q hq => hp Q q ?_⟩
    have h : q ≫ p = (q ≫ p ≫ e.inv) ≫ e.hom := by simp
    rw [h]
    infer_instance
  rw [dif_pos hex]
  obtain ⟨p₀, hP₀, hp₀, hess₀⟩ := hex.choose_spec
  have := hP₀.1
  have := hP.1
  exact congrArg F (hmk _ _ _ _
    (nonempty_iso_of_projectiveCover_of_iso k hfin e p₀ p hess₀ hp))

omit [Linear k C] in
open Classical in
/-- No indecomposable projective cover is picked for a zero object: an indecomposable object
is not zero, and has no essential morphism to a zero object. -/
theorem dite_choose_eq_zero_of_isZero {ι M : Type*} [Zero M]
    (mk : ∀ P : C, Projective P ∧ Indecomposable P → ι) (F : ι → M) {X : C} (hX : IsZero X) :
    (if h : ∃ (P : C) (p : P ⟶ X), (Projective P ∧ Indecomposable P) ∧ Epi p ∧
        ∀ (Q : C) (q : Q ⟶ P), Epi (q ≫ p) → Epi q
      then F (mk h.choose h.choose_spec.choose_spec.1) else 0) = 0 :=
  dif_neg fun ⟨_, p, hP, _, hess⟩ => not_essential_of_isZero hX hP.2.1 p hess

end Class

section CyclicTwo

variable (k : Type u) [Field k] [CharP k 2]

/-- In characteristic two the regular representation of the group of order two is
indecomposable: it is the projective cover of the trivial representation, which is simple. -/
theorem swapPlane_indecomposable : Indecomposable (swapPlane k) := by
  have := fdRep_simple_unit k (Multiplicative (ZMod 2))
  have := swapAugmentation_epi k
  exact indecomposable_of_essential_epi_simple (swapAugmentation k)
    (swapAugmentation_essential k)

end CyclicTwo

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultifusion k C] [HasBinaryBiproducts C]

include k in
/-- In a multifusion category every simple object is projective and indecomposable. -/
theorem projective_and_indecomposable_of_isMultifusion (X : C) [Simple X] :
    Projective X ∧ Indecomposable X := by
  have hss : ∀ X : C, IsSemisimpleObject X := IsSemisimple.isSemisimpleObject
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact ⟨CategoryTheory.Semisimple.projective_of_isSemisimple hss X, indecomposable_of_simple X⟩

end Semisimple

section Evaluation

open TensorProduct

variable {ι : Type*}

/-- The additive map from `(ι →₀ ℤ) ⊗ ℂ` to `ℂ` that extends a function `g` on `ι` linearly
takes `single c n ⊗ z` to `n * g c * z`. -/
theorem lift_mul_linearCombination_single_tmul (g : ι → ℂ) (c : ι) (n : ℤ) (z : ℂ) :
    TensorProduct.lift ((LinearMap.mul ℤ ℂ).comp (Finsupp.linearCombination ℤ g))
      (Finsupp.single c n ⊗ₜ[ℤ] z) = n * g c * z := by
  simp [Finsupp.linearCombination_single]

/-- The additive map from `(ι →₀ ℤ) ⊗ ℂ` to `ℂ` that adds the coefficients takes `x ⊗ 1` to
an integer, the sum of the values of `x`. -/
theorem lift_mul_linearCombination_one_tmul_one (x : ι →₀ ℤ) :
    TensorProduct.lift
      ((LinearMap.mul ℤ ℂ).comp (Finsupp.linearCombination ℤ fun _ : ι => (1 : ℂ)))
      (x ⊗ₜ[ℤ] 1) = ((x.sum fun _ n => n : ℤ) : ℂ) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

end Evaluation

end TensorCat
