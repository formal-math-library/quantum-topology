/-
The quadruple dual formula for a finite tensor category.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.ConjugationFourthDual
import Canon.Lemmas.TensorCat.RadfordFourth.Setup
import Canon.Lemmas.TensorCat.RadfordFourth.Socle

/-!
# The quadruple dual formula

In a finite tensor category with simple unit the socle `D` of the projective cover of the unit is
invertible, and conjugation along `D` is monoidally isomorphic to the fourth dual.

* `TensorCat.exists_invertible_socle`: the socle of the cover of the unit exists and is
  invertible.
* `TensorCat.isIso_pairing_of_socle`: every socle of the cover of the unit is invertible, for any
  exact pairing.
* `TensorCat.exists_conjugation_iso_fourthDual`: the monoidal isomorphism.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Functor.OplaxMonoidal

/-- A subobject through which all simple subobjects factor is isomorphic to any other simple
one. -/
theorem nonempty_iso_of_socle {C : Type u} [Category.{v} C] [Abelian C] {P D D' : C} (i : D ⟶ P) (j : D' ⟶ P) [Simple D] [Simple D']
    [Mono j] (h : ∀ (S : C) (s : S ⟶ P), Simple S → Mono s → ∃ f : S ⟶ D, f ≫ i = s) :
    Nonempty (D' ≅ D) := by
  obtain ⟨f, hf⟩ := h D' j inferInstance inferInstance
  have hf0 : f ≠ 0 := fun h0 => by
    have hj : Mono j := inferInstance
    rw [← hf, h0, zero_comp] at hj
    exact Simple.not_isZero D' (IsZero.of_mono_zero D' P)
  have := isIso_of_hom_simple hf0
  exact ⟨asIso f⟩

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]
  [RigidCategory C] [Simple (𝟙_ C)]

include k

/-- The socle of the projective cover of the unit of a finite tensor category with simple unit is
an invertible object. -/
theorem exists_invertible_socle {P : C} {p : P ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p) :
    ∃ (D E : C) (_ : ExactPairing D E) (i : D ⟶ P), IsIso (η_ D E) ∧ IsIso (ε_ D E) ∧
      Simple D ∧ Mono i ∧ ∀ (S : C) (s : S ⟶ P), Simple S → Mono s →
        ∃ f : S ⟶ D, f ≫ i = s := by
  obtain ⟨A, rfl, hA, ι, hι, hess⟩ := exists_presentation k hp
  have : EnoughProjectives C := CategoryTheory.IsFiniteAbelian.enoughProjectives k
  have hS := fun (Q : C) (_ : Projective Q) => exists_isSerreTrace_of_projective k Q
  have hfin := IsFiniteAbelian.finiteDimensional_hom (k := k) (C := C)
  have := A.isIso_coevaluation hS hfin
  have := A.isIso_evaluation hS hfin
  obtain ⟨i, hD, hi, hsoc⟩ := A.exists_socle hA hess
  exact ⟨(ᘁA.obj : C), A.obj, inferInstance, i, inferInstance, inferInstance, hD, hi, hsoc⟩

/-- Every socle of the projective cover of the unit is invertible: the unit and counit of an
exact pairing with it are isomorphisms. -/
theorem isIso_pairing_of_socle {P : C} {p : P ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p)
    (D E : C) [ExactPairing D E] (i : D ⟶ P) [Simple D]
    (hsoc : ∀ (S : C) (s : S ⟶ P), Simple S → Mono s → ∃ f : S ⟶ D, f ≫ i = s) :
    IsIso (η_ D E) ∧ IsIso (ε_ D E) := by
  obtain ⟨D', E', hpair, i', hη, hε, hD', hi', -⟩ := exists_invertible_socle k hp
  obtain ⟨d⟩ := nonempty_iso_of_socle i i' hsoc
  let q : ExactPairing D E := inferInstance
  let j : E ≅ E' := rightDualIso q (exactPairingCongrLeft d.symm)
  have hj := Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation q (exactPairingCongrLeft (Y := E') d.symm)
  have hj' := Pivotal.RigidDuals.coevaluation_comp_whiskerLeft_rightDualIso_inv q (exactPairingCongrLeft (Y := E') d.symm)
  change j.hom ▷ D ≫ (E' ◁ d.symm.hom ≫ ε_ D' E') = ε_ D E at hj
  change (η_ D' E' ≫ d.symm.inv ▷ E') ≫ D ◁ j.inv = η_ D E at hj'
  rw [← hj, ← hj']
  exact ⟨inferInstance, inferInstance⟩

variable [(doubleDualFunctor C).Monoidal]

/-- The quadruple dual formula: for an invertible socle `D` of the projective cover of the unit,
conjugation along `D` is monoidally isomorphic to the fourth dual. -/
theorem exists_conjugation_iso_fourthDual
    (hδ : ∀ X Y : C, δ (doubleDualFunctor C) X Y = doubleDualTensorHom X Y)
    {P : C} {p : P ⟶ 𝟙_ C} (hp : IsUniversalProjectiveCover p)
    (D E : C) [ExactPairing D E] [IsIso (η_ D E)] [IsIso (ε_ D E)] (i : D ⟶ P) [Simple D]
    (hsoc : ∀ (S : C) (s : S ⟶ P), Simple S → Mono s → ∃ f : S ⟶ D, f ≫ i = s) :
    ∃ f : conjugation D E ≅ doubleDualFunctor C ⋙ doubleDualFunctor C,
      NatTrans.IsMonoidal f.hom := by
  obtain ⟨A, rfl, hA, ι, hι, hess⟩ := exists_presentation k hp
  have : EnoughProjectives C := CategoryTheory.IsFiniteAbelian.enoughProjectives k
  obtain ⟨hη, hε, f, hf⟩ := A.exists_conjugation_iso_fourthDual
    (fun Q _ => exists_isSerreTrace_of_projective k Q)
    (IsFiniteAbelian.finiteDimensional_hom (k := k)) hδ
  obtain ⟨i', hD', hi', -⟩ := A.exists_socle hA hess
  obtain ⟨d⟩ := nonempty_iso_of_socle i i' hsoc
  obtain ⟨g, hg⟩ := exists_conjugation_iso_of_iso D E (ᘁA.obj : C) A.obj d.symm
  exact ⟨g ≪≫ f, inferInstanceAs (NatTrans.IsMonoidal (g.hom ≫ f.hom))⟩

end TensorCat
