/-
Quantum traces of the morphisms to the fourth dual, through left duals.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Spherical
import Canon.TensorCat.Pivotal

/-!
# Traces through left duals

In a rigid monoidal category an object `W` is isomorphic to the left dual of the left dual of its
double dual, so that a morphism `r : ᘁᘁV ⟶ Vᘁᘁ` for `V = Wᘁᘁ` gives a morphism `W ⟶ Wᘁᘁᘁᘁ`. An
identity between traces that contain `r`, written with the left duals of `V`, becomes an identity
between quantum traces that contain this morphism.

## Main results

* `TensorCat.trace_eq_of_leftDual_trace_eq`: the identity for exact pairings.
* `TensorCat.quantumTrace_eq_of_leftDual_trace_eq`: the identity for quantum traces.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {T : Type u} [Category.{v} T] [MonoidalCategory T]

/-- The comparison of two left duals of the same object carries one coevaluation to the other. -/
theorem coevaluation_comp_leftDualIso {X₁ X₂ Y : T} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) :
    p₁.coevaluation' ≫ (leftDualIso p₁ p₂).hom ▷ Y = p₂.coevaluation' := by
  have h := @coevaluation_comp_leftAdjointMate T _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
  rw [whiskerLeft_id, Category.comp_id] at h
  exact h

variable [RigidCategory T]

/-- For exact pairings of `W` with `Z` and of `Z` with `V`, let `r : ᘁᘁV ⟶ Vᘁᘁ` be such that the
trace of a morphism `t : V ⟶ ᘁᘁV`, formed with left duals, is the trace of `r` and of the mate
`t' : ᘁV ⟶ Vᘁ` of `t`. Then the trace of a morphism `c : Z ⟶ Vᘁ` is the one of `W ≅ ᘁᘁV ⟶ Vᘁᘁ` and
of `c`. -/
theorem trace_eq_of_leftDual_trace_eq {W Z V : T} (p : ExactPairing W Z) (q : ExactPairing Z V)
    (r : (ᘁᘁV : T) ⟶ ((Vᘁ : T)ᘁ : T))
    (h : ∀ (t : V ⟶ (ᘁᘁV : T)) (t' : (ᘁV : T) ⟶ (Vᘁ : T)),
      t' ▷ V ≫ ε_ V (Vᘁ : T) = (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T) →
      η_ (ᘁV : T) V ≫ (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T) =
        η_ (ᘁᘁV : T) (ᘁV : T) ≫ r ▷ (ᘁV : T) ≫ ((Vᘁ : T)ᘁ : T) ◁ t' ≫
          ε_ (Vᘁ : T) ((Vᘁ : T)ᘁ : T))
    (c : Z ⟶ (Vᘁ : T)) :
    q.coevaluation' ≫ c ▷ V ≫ ε_ V (Vᘁ : T) =
      p.coevaluation' ≫ ((isoLeftDualLeftDual W Z V p q).hom ≫ r) ▷ Z ≫
        ((Vᘁ : T)ᘁ : T) ◁ c ≫ ε_ (Vᘁ : T) ((Vᘁ : T)ᘁ : T) := by
  let i : (ᘁV : T) ≅ Z := leftDualIso HasLeftDual.exact q
  let t : V ⟶ (ᘁᘁV : T) := tensorLeftHomEquiv V (ᘁᘁV : T) (ᘁV : T) (𝟙_ T)
    ((i.hom ≫ c) ▷ V ≫ ε_ V (Vᘁ : T)) ≫ (ρ_ _).hom
  have ht : (i.hom ≫ c) ▷ V ≫ ε_ V (Vᘁ : T) = (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T) :=
    (tensorLeftHomEquiv V (ᘁᘁV : T) (ᘁV : T) (𝟙_ T)).injective (by
      rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])
  have h1 : η_ (ᘁV : T) V ≫ i.hom ▷ V = q.coevaluation' := coevaluation_comp_leftDualIso _ q
  have h2 : p.coevaluation' ≫ (isoLeftDualLeftDual W Z V p q).hom ▷ Z =
      η_ (ᘁᘁV : T) (ᘁV : T) ≫ (ᘁᘁV : T) ◁ i.hom := by
    have h3 : p.coevaluation' ≫ (leftDualIso p HasLeftDual.exact).hom ▷ Z = η_ (ᘁZ : T) Z :=
      coevaluation_comp_leftDualIso p _
    rw [← coevaluation_comp_leftAdjointMate, ← h3, Category.assoc, ← comp_whiskerRight]
    rfl
  have h3 := h t (i.hom ≫ c) ht
  rw [← ht, comp_whiskerRight, Category.assoc, reassoc_of% h1] at h3
  rw [h3, comp_whiskerRight, Category.assoc, reassoc_of% h2, whiskerLeft_comp, Category.assoc,
    whisker_exchange_assoc]

/-- Let `r V : ᘁᘁV ⟶ Vᘁᘁ` be morphisms, for all `V`, such that the trace of a morphism
`t : V ⟶ ᘁᘁV`, formed with left duals, is the trace of `r V` and of the mate `t' : ᘁV ⟶ Vᘁ` of
`t`. Then the quantum trace of `c : Wᘁ ⟶ Wᘁᘁᘁ` is that of `g ≫ cᘁ`, for the morphism
`g : W ≅ ᘁᘁ(Wᘁᘁ) ⟶ Wᘁᘁᘁᘁ` that `r` gives. -/
theorem quantumTrace_eq_of_leftDual_trace_eq (r : ∀ V : T, (ᘁᘁV : T) ⟶ ((Vᘁ : T)ᘁ : T))
    (h : ∀ (V : T) (t : V ⟶ (ᘁᘁV : T)) (t' : (ᘁV : T) ⟶ (Vᘁ : T)),
      t' ▷ V ≫ ε_ V (Vᘁ : T) = (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T) →
      η_ (ᘁV : T) V ≫ (ᘁV : T) ◁ t ≫ ε_ (ᘁᘁV : T) (ᘁV : T) =
        η_ (ᘁᘁV : T) (ᘁV : T) ≫ r V ▷ (ᘁV : T) ≫ ((Vᘁ : T)ᘁ : T) ◁ t' ≫
          ε_ (Vᘁ : T) ((Vᘁ : T)ᘁ : T))
    {W : T} (c : (Wᘁ : T) ⟶ (((Wᘁ : T)ᘁ : T)ᘁ : T)) :
    quantumTraceB c =
      quantumTraceB ((leftDualDoubleDualIso W).hom ≫ r ((Wᘁ : T)ᘁ : T) ≫ cᘁ) := by
  refine (trace_eq_of_leftDual_trace_eq HasRightDual.exact HasRightDual.exact
    (r ((Wᘁ : T)ᘁ : T)) (h _) c).trans ?_
  rw [quantumTraceB, ← Category.assoc (Iso.hom _), comp_whiskerRight _ (cᘁ), Category.assoc,
    rightAdjointMate_comp_evaluation]
  rfl

end TensorCat
