/-
Radford's isomorphism of a fusion category with the fourth dual is the canonical isomorphism.
-/
import Canon.Lemmas.TensorCat.CanonicalAlgebraRetraction
import Canon.Lemmas.TensorCat.CanonicalFourthDual
import Canon.Lemmas.TensorCat.RadfordEquivalence.BoxTrace
import Canon.Lemmas.TensorCat.RadfordEquivalence.LeftDualTrace

/-!
# Radford's isomorphism and the canonical isomorphism with the fourth dual

In a finite tensor category whose distinguished invertible object is isomorphic to the unit object,
the canonical algebra of the enveloping category gives an isomorphism `V ≅ Vᘁᘁᘁᘁ`, by a theorem of
Etingof, Nikshych and Ostrik (`CategoryTheory.EnvelopingCategory.radfordEquivalence`). For a fusion
category over an algebraically closed field it is the isomorphism `TensorCat.canonicalFourthDual`:
by both, the quantum trace of a morphism `c : Vᘁ ⟶ Vᘁᘁᘁ` is that of its dual.

## Main results

* `CategoryTheory.EnvelopingCategory.quantumTrace_radfordEquivalence`: Radford's isomorphism
  preserves quantum traces.
* `CategoryTheory.EnvelopingCategory.radfordEquivalence_eq_canonicalFourthDual`: it is the canonical
  isomorphism.
-/

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory.EnvelopingCategory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction TensorCat

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T] [IsFusion k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P]
  [MonoidalLeftAction P T] [MonoidalLeftAction.HasInternalHom P T]
  {E : EnvelopingCategory k T P} [RightRigidCategory P] {hE : E.IsNaturalAction}

/-- The form on the canonical algebra by which it is isomorphic to its dual does not vanish on the
unit. -/
theorem exists_one_comp_formOfDualIso (D : E.DualDistinguishedObject hE) (u : 𝟙_ T ≅ D.obj) :
    ∃ a : k, a ≠ 0 ∧ (MonObj.one : 𝟙_ P ⟶ (internalHomFunctor P (𝟙_ T)).obj (𝟙_ T)) ≫
      (internalEndUnitIso D u).hom ≫ formOfDualIso D.iso = a • 𝟙 (𝟙_ P) := by
  refine exists_one_comp_eq_smul hE _ (internalEndUnitIso D u ≪≫ D.iso) ?_
  have h := internalEndUnitIso_mul D u
  rw [Iso.trans_hom, comp_whiskerRight, Category.assoc, dualIso_evaluation D.iso D.iso_hom_act,
    reassoc_of% h]

variable [RigidCategory T]
  {e₁ : ∀ V : T, (((E.tensor.obj V).obj (𝟙_ T))ᘁ : P) ≅ (E.tensor.obj (Vᘁ)).obj (𝟙_ T)}
  {e₂ : ∀ V : T, (((E.tensor.obj (𝟙_ T)).obj V)ᘁ : P) ≅ (E.tensor.obj (𝟙_ T)).obj (ᘁV)}
  (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
    curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
      (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)
  (D : E.DualDistinguishedObject hE) (u : 𝟙_ T ≅ D.obj)

/-- The quantum trace of `c : Vᘁ ⟶ Vᘁᘁᘁ` is that of Radford's isomorphism `V ≅ Vᘁᘁᘁᘁ` followed by
the dual of `c`. -/
theorem quantumTrace_radfordEquivalence (he : E.IsBoxDualIso e₁ e₂) {V : T}
    (c : (Vᘁ : T) ⟶ (((Vᘁ : T)ᘁ : T)ᘁ : T)) :
    quantumTraceB c = quantumTraceB ((radfordEquivalence φ D u e₁ e₂ V).hom ≫ cᘁ) := by
  obtain ⟨a, ha, hD⟩ := exists_one_comp_formOfDualIso D u
  rw [quantumTrace_eq_of_leftDual_trace_eq (fun V => (radfordIso φ D u e₁ e₂ V).inv)
    (trace_radfordIso φ D u he ha hD) c, ← Category.assoc]
  rfl

/-- Radford's isomorphism `V ≅ Vᘁᘁᘁᘁ` of a fusion category over an algebraically closed field is
the canonical isomorphism of the identity functor with the fourth dual. -/
theorem radfordEquivalence_eq_canonicalFourthDual [IsAlgClosed k] (he : E.IsBoxDualIso e₁ e₂)
    (V : T) : radfordEquivalence φ D u e₁ e₂ V = canonicalFourthDual k T V :=
  Iso.ext (eq_canonicalFourthDual_of_quantumTrace_eq k _
    (quantumTrace_radfordEquivalence φ D u he))

end CategoryTheory.EnvelopingCategory
